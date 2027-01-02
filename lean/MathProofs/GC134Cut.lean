import MathProofs.GC134Strip
import MathProofs.GC134Asymptotics

/-!
# GC134: cutting a minimizer along a strip

`cut`: a minimizer `U` can be split along the strip `s - 1 ≤ x_i ≤ s + 2` into two `H²` functions whose total excess
energy is at most `(1 + δ) T(U) + P(U) + C/δ · (X + 1)`, where `X` is the local `H²` size of `U` in the strip.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC134
open Sobolev Sobolev.H2 StrictBinding GC47 GC18 GC37

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- `∫_A |v|²`. -/
def SI (A : Set R2) (v : L2 2) : ℝ := ∫ x in A, ‖v x‖ ^ 2

theorem SI_nonneg (A : Set R2) (v : L2 2) : 0 ≤ SI A v := integral_nonneg fun _ => sq_nonneg _

theorem SI_mono {A B : Set R2} (h : A ⊆ B) (v : L2 2) : SI A v ≤ SI B v :=
  setIntegral_mono_set (int_sq v).integrableOn (Eventually.of_forall fun _ => sq_nonneg _) h.eventuallyLE

theorem SI_le (A : Set R2) (v : L2 2) : SI A v ≤ ‖v‖ ^ 2 := by
  rw [normSq_eq_integral]; exact setIntegral_le_integral (int_sq v) (Eventually.of_forall fun _ => sq_nonneg _)

theorem SI_union_le {A B : Set R2} (hB : MeasurableSet B) (hA : MeasurableSet A) (v : L2 2) : SI (A ∪ B) v ≤ SI A v + SI B v := by
  have h : SI (A ∪ B) v = SI A v + SI (B \ A) v := by
    rw [SI, SI, SI, ← setIntegral_union disjoint_sdiff_self_right (hB.diff hA) (int_sq v).integrableOn (int_sq v).integrableOn,
      union_diff_self]
  rw [h]; exact add_le_add_left (SI_mono diff_subset v) _

theorem SI_add_smul_le (A : Set R2) (c : ℂ) (v w : L2 2) : SI A (v + c • w) ≤ 2 * SI A v + 2 * ‖c‖ ^ 2 * SI A w := by
  unfold SI
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((int_sq v).integrableOn.const_mul _) ((int_sq w).integrableOn.const_mul _)]
  refine integral_mono_ae (int_sq _).integrableOn
    (((int_sq v).integrableOn.const_mul _).add ((int_sq w).integrableOn.const_mul _)) ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_add v (c • w)), ae_restrict_of_ae (Lp.coeFn_smul c w)] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  have h3 := norm_add_le (v x) (c * w x)
  rw [norm_mul] at h3
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [sq_nonneg (‖v x‖ - ‖c‖ * ‖w x‖)]

theorem SI_lap_le (k : ℝ) (A : Set R2) (U : H2 2) : SI A U.lap ≤ 2 * SI A (LU k U) + 2 * k ^ 4 * SI A U.val := by
  have h := SI_add_smul_le A (-((k ^ 2 : ℝ) : ℂ)) (LU k U) U.val
  have e : LU k U + (-((k ^ 2 : ℝ) : ℂ)) • U.val = U.lap := by rw [LU, neg_smul, add_neg_cancel_right]
  rw [e, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)] at h
  calc SI A U.lap ≤ _ := h
    _ = _ := by ring

theorem mul_sq_le_set (g : TestFun 2) {A : Set R2} (hA : MeasurableSet A) {C : ℝ} (hC : ∀ x, |g.f x| ≤ C) (h0 : ∀ x, x ∉ A → g.f x = 0)
    (v : L2 2) : ‖g.mul v‖ ^ 2 ≤ C ^ 2 * SI A v := by
  rw [normSq_eq_integral, SI, ← integral_const_mul, ← integral_indicator hA]
  refine integral_mono_ae (int_sq _) (((int_sq v).const_mul _).indicator hA) ?_
  filter_upwards [g.coeFn_mul v] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  by_cases hxA : x ∈ A
  · rw [indicator_of_mem hxA]
    have := hC x
    gcongr
  · rw [indicator_of_notMem hxA, h0 x hxA]; simp

/-- Gradient estimate for a localized function; the constant depends only on the bounds of the cutoff. -/
theorem grad_set (U : H2 2) (g : TestFun 2) {A : Set R2} (hA : IsClosed A) {C : ℝ} (hC : 1 ≤ C) (h0 : ∀ x, |g.f x| ≤ C)
    (h1 : ∀ j x, |(g.pd j).f x| ≤ C) (h2 : ∀ j x, |((g.pd j).pd j).f x| ≤ C) (hz : ∀ x, x ∉ A → g.f x = 0) :
    K (g.mulH U) ≤ 26 * C ^ 2 * (SI A U.lap + SI A U.val) := by
  have hz' : ∀ x, x ∉ A → ∀ j, (g.pd j).f x = 0 ∧ ((g.pd j).pd j).f x = 0 := fun x hx j =>
    pd_zero_of_const (c := 0) (by filter_upwards [hA.isOpen_compl.mem_nhds hx] with y hy using hz y hy) j
  obtain ⟨V, hV⟩ : ∃ V, V = g.mulH U := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = SI A U.lap := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = SI A U.val := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ SI_nonneg _ _
  have hb0 : 0 ≤ b := hb' ▸ SI_nonneg _ _
  have hAm := hA.measurableSet
  have n1 : ‖g.mul U.lap‖ ^ 2 ≤ C ^ 2 * a := ha ▸ mul_sq_le_set g hAm h0 hz U.lap
  have n2 : ‖g.mul U.val‖ ^ 2 ≤ C ^ 2 * b := hb' ▸ mul_sq_le_set g hAm h0 hz U.val
  have n3 : ∀ i, ‖(g.pd i).mul U.val‖ ^ 2 ≤ C ^ 2 * b := fun i => hb' ▸ mul_sq_le_set _ hAm (h1 i) (fun x hx => (hz' x hx i).1) U.val
  have n4 : ∀ i, ‖((g.pd i).pd i).mul U.val‖ ^ 2 ≤ C ^ 2 * b := fun i =>
    hb' ▸ mul_sq_le_set _ hAm (h2 i) (fun x hx => (hz' x hx i).2) U.val
  have hK : K V = -(inner ℂ V.lap V.val).re := by rw [re_inner_lap_val, neg_neg]
  have hsplit := mulH_inner g U
  rw [← hV] at hsplit
  have g0 := grad_term (V.grad 0) _ _ _ (n3 0) (n4 0) n2
  have g1 := grad_term (V.grad 1) _ _ _ (n3 1) (n4 1) n2
  have r0 := abs_le.1 (re_inner_le (g.mul U.lap) (g.mul U.val) 1 one_pos)
  have hKV : K V = ‖V.grad 0‖ ^ 2 + ‖V.grad 1‖ ^ 2 := by rw [K, Fin.sum_univ_two]
  rw [hsplit, Complex.add_re, Fin.sum_univ_two, Complex.add_re] at hK
  norm_num at r0
  rw [← ha, ← hb', ← hV]
  have hCa : 0 ≤ C ^ 2 * a := by positivity
  linarith [r0.1]

/-- The commutator is controlled on the set where the derivatives of the cutoff live. -/
theorem comm_sq_le (U : H2 2) (g : TestFun 2) {B : Set R2} (hB : MeasurableSet B) {C : ℝ}
    (h1 : ∀ j x, |(g.pd j).f x| ≤ C) (h2 : ∀ j x, |((g.pd j).pd j).f x| ≤ C)
    (hz : ∀ x, x ∉ B → ∀ j, (g.pd j).f x = 0 ∧ ((g.pd j).pd j).f x = 0) :
    ‖comm g U‖ ^ 2 ≤ 20 * C ^ 2 * (SI B (U.grad 0) + SI B (U.grad 1) + SI B U.val) := by
  have n3 : ∀ i, ‖(g.pd i).mul (U.grad i)‖ ^ 2 ≤ C ^ 2 * SI B (U.grad i) := fun i =>
    mul_sq_le_set _ hB (h1 i) (fun x hx => (hz x hx i).1) _
  have n4 : ∀ i, ‖((g.pd i).pd i).mul U.val‖ ^ 2 ≤ C ^ 2 * SI B U.val := fun i =>
    mul_sq_le_set _ hB (h2 i) (fun x hx => (hz x hx i).2) _
  have t1 := norm_expand (0 : L2 2) (fun i => (g.pd i).mul (U.grad i)) (fun i => ((g.pd i).pd i).mul U.val)
  rw [zero_add, norm_zero] at t1
  beta_reduce at t1
  have t2 := (pow_le_pow_left₀ (norm_nonneg _) t1 2).trans (five_sq _ _ _ _ _)
  refine t2.trans ?_
  have m0 := n3 0
  have m1 := n3 1
  have q0 := n4 0
  have q1 := n4 1
  rw [mul_pow, mul_pow]
  have : 0 ≤ C ^ 2 * SI B U.val := mul_nonneg (sq_nonneg _) (SI_nonneg _ _)
  linarith

theorem T_cut_le (U : H2 2) (g : TestFun 2) (k : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    T k (g.mulH U) ≤ (1 + δ) * ‖g.mul (LU k U)‖ ^ 2 + (1 + 1 / δ) * ‖comm g U‖ ^ 2 := by
  have h : T k (g.mulH U) = ‖g.mul (LU k U) + comm g U‖ ^ 2 := by rw [← Asp_mulH]; rfl
  rw [h]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (g.mul (LU k U)) (comm g U)) 2
  refine h1.trans ?_
  obtain ⟨a, ha⟩ : ∃ a, a = ‖g.mul (LU k U)‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖comm g U‖ := ⟨_, rfl⟩
  rw [← ha, ← hb]
  have h2 : 0 ≤ (δ * a - b) ^ 2 / δ := by positivity
  have h3 : (δ * a - b) ^ 2 / δ = δ * a ^ 2 - 2 * a * b + 1 / δ * b ^ 2 := by field_simp; ring
  nlinarith

/-- The mass outside a large ball is small. -/
theorem tendsto_tail (v : L2 2) : Tendsto (fun n : ℕ => SI {x | (n : ℝ) + 1 ≤ ‖x‖} v) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := (volume : Measure R2)) (f := fun x => ‖v x‖ ^ 2) (s := fun n : ℕ => {x : R2 | (n : ℝ) + 1 ≤ ‖x‖})
    (fun n => (isClosed_le continuous_const continuous_norm).measurableSet)
    (fun m n hmn x hx => by
      have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have h2 : (n : ℝ) + 1 ≤ ‖x‖ := hx
      show (m : ℝ) + 1 ≤ ‖x‖
      linarith) ⟨0, (int_sq v).integrableOn⟩
  have e : ⋂ n : ℕ, {x : R2 | (n : ℝ) + 1 ≤ ‖x‖} = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    have h3 : (n : ℝ) + 1 ≤ ‖x‖ := mem_iInter.1 hx n
    linarith
  rw [e, setIntegral_empty] at h
  exact h

end ReyesMath.GC134
