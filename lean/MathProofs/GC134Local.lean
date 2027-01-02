import MathProofs.GC47Cutoff
import MathProofs.GC18RadialEnergy

/-!
# Local elliptic estimates for the cubic–quintic shell energy

With `χₙ` the cutoff at scale `n + 1` and `B = B(0, 4)`:

* `grad_cut`: `‖∇(χₙU)‖² ≤ C ∫_{|x| ≤ 2(n+1)} (|ΔU|² + |U|²)`, `C` independent of `n`;
* `local_H2`: `‖Δ(χ₀U)‖² + ‖χ₀U‖² ≤ C (1 + ∫_B (|ΔU + k²U|² + pot U))`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC134
open Sobolev Sobolev.H2 StrictBinding GC47 GC18

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- The mass of an `L²` function in the closed ball of radius `R`. -/
def BI (R : ℝ) (v : L2 2) : ℝ := ∫ x in Metric.closedBall (0 : R2) R, ‖v x‖ ^ 2

theorem int_sq (v : L2 2) : Integrable fun x => ‖v x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)

theorem BI_nonneg (R : ℝ) (v : L2 2) : 0 ≤ BI R v := integral_nonneg fun _ => sq_nonneg _

theorem BI_mono {R R' : ℝ} (h : R ≤ R') (v : L2 2) : BI R v ≤ BI R' v :=
  setIntegral_mono_set (int_sq v).integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
    (Metric.closedBall_subset_closedBall h).eventuallyLE

theorem norm_mul_sq_le (g : TestFun 2) {C R : ℝ} (hC : ∀ x, |g.f x| ≤ C) (hR : ∀ x, R < ‖x‖ → g.f x = 0) (v : L2 2) :
    ‖g.mul v‖ ^ 2 ≤ C ^ 2 * BI R v := by
  rw [normSq_eq_integral, BI, ← integral_const_mul, ← integral_indicator Metric.isClosed_closedBall.measurableSet]
  refine integral_mono_ae (int_sq _) (((int_sq v).const_mul _).indicator Metric.isClosed_closedBall.measurableSet) ?_
  filter_upwards [g.coeFn_mul v] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  by_cases hxR : x ∈ Metric.closedBall (0 : R2) R
  · rw [indicator_of_mem hxR]
    have := hC x
    gcongr
  · rw [indicator_of_notMem hxR]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxR
    rw [hR x hxR]; simp

/-- Multiplications can be exchanged between the two factors of an inner product. -/
theorem inner_mul_swap (g h : TestFun 2) (v w : L2 2) :
    (inner ℂ (g.mul v) (h.mul w) : ℂ) = inner ℂ (h.mul v) (g.mul w) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [g.coeFn_mul v, h.coeFn_mul w, h.coeFn_mul v, g.coeFn_mul w] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

/-- Bounds for the cutoffs. -/
theorem chi_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (i : Fin 2),
    (∀ x : R2, |((chi n).pd i).f x| ≤ C / (n + 1)) ∧ (∀ x : R2, |(((chi n).pd i).pd i).f x| ≤ C / (n + 1)) := by
  obtain ⟨g, hg⟩ : ∃ g : TestFun 2, g = ⟨bumpχ 2, (bumpχ 2).contDiff, (bumpχ 2).hasCompactSupport⟩ := ⟨_, rfl⟩
  have hb : ∀ i : Fin 2, ∃ C, 0 ≤ C ∧ (∀ x, |(g.pd i).f x| ≤ C) ∧ ∀ x, |((g.pd i).pd i).f x| ≤ C := fun i => by
    obtain ⟨C1, h1, h1'⟩ := (g.pd i).bounded
    obtain ⟨C2, h2, h2'⟩ := ((g.pd i).pd i).bounded
    exact ⟨C1 + C2, by positivity, fun x => (h1' x).trans (by linarith), fun x => (h2' x).trans (by linarith)⟩
  choose C hC0 hC1 hC2 using hb
  refine ⟨1 + C 0 + C 1, by linarith [hC0 0, hC0 1], fun n i => ?_⟩
  have hp : (0 : ℝ) < n + 1 := by positivity
  have hCi : C i ≤ 1 + C 0 + C 1 := by fin_cases i <;> simp <;> linarith [hC0 0, hC0 1]
  have hchi : (chi n : TestFun 2) = g.dilate ((n : ℝ) + 1)⁻¹ (inv_ne_zero (by positivity)) := by rw [hg]; rfl
  constructor
  · intro x
    rw [hchi, TestFun.pd_dilate, abs_mul, abs_of_pos (inv_pos.2 hp), div_eq_inv_mul]
    gcongr; exact (hC1 i _).trans hCi
  · intro x
    rw [hchi, TestFun.pd_pd_dilate, abs_mul, abs_of_pos (by positivity), div_eq_inv_mul]
    have h1 : ((n : ℝ) + 1)⁻¹ ^ 2 ≤ ((n : ℝ) + 1)⁻¹ := by
      refine pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])) two_ne_zero
    exact mul_le_mul h1 ((hC2 i _).trans hCi) (abs_nonneg _) (by positivity)

theorem pd_eq_zero {g : TestFun 2} {R : ℝ} (hR : ∀ x, R < ‖x‖ → g.f x = 0) (i : Fin 2) :
    ∀ x, R < ‖x‖ → (g.pd i).f x = 0 := fun x hx => by
  have h : g.f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy using hR y hy
  show fderiv ℝ g.f x (ev i) = 0
  rw [h.fderiv_eq]; simp

theorem chi_zero (n : ℕ) : ∀ x : R2, 2 * ((n : ℝ) + 1) < ‖x‖ → (chi n).f x = 0 := fun _ hx => chi_eq_zero hx.le

theorem abs_chi_le (n : ℕ) (x : R2) : |(chi n).f x| ≤ 1 := by
  rw [abs_of_nonneg (chi_nonneg n x)]; exact chi_le_one n x

section abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem re_inner_le (x y : E) (t : ℝ) (ht : 0 < t) : |(inner ℂ x y : ℂ).re| ≤ t / 2 * ‖x‖ ^ 2 + 1 / (2 * t) * ‖y‖ ^ 2 := by
  refine ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x y)).trans ?_
  have h : 0 ≤ (t * ‖x‖ - ‖y‖) ^ 2 / (2 * t) := by positivity
  have h2 : (t * ‖x‖ - ‖y‖) ^ 2 / (2 * t) = t / 2 * ‖x‖ ^ 2 + 1 / (2 * t) * ‖y‖ ^ 2 - ‖x‖ * ‖y‖ := by field_simp; ring
  linarith

/-- The term of one direction in `grad_cut`. -/
theorem grad_term (G P Q u : E) {B b : ℝ} (hP : ‖P‖ ^ 2 ≤ B) (hQ : ‖Q‖ ^ 2 ≤ B) (hu : ‖u‖ ^ 2 ≤ b) :
    -((2 : ℂ) * inner ℂ (G - P) P + inner ℂ Q u).re ≤ 1 / 2 * ‖G‖ ^ 2 + 5 * B + b := by
  have e1 : ((2 : ℂ) * inner ℂ (G - P) P + inner ℂ Q u).re =
      2 * (inner ℂ G P : ℂ).re - 2 * ‖P‖ ^ 2 + (inner ℂ Q u : ℂ).re := by
    rw [inner_sub_left, inner_self_eq_norm_sq_to_K]
    have : (((‖P‖ : ℝ) : ℂ) ^ 2).re = ‖P‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.add_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.sub_re]
    erw [this]; ring
  have r1 := abs_le.1 (re_inner_le G P (1 / 2) (by norm_num))
  have r2 := abs_le.1 (re_inner_le Q u 1 one_pos)
  rw [e1]
  have h0 := sq_nonneg ‖P‖
  have h1 := sq_nonneg ‖Q‖
  have h2 := sq_nonneg ‖u‖
  norm_num at r1 r2
  linarith [r1.1, r2.1]

theorem inner_expand (A u : E) (G Q : Fin 2 → E) : (inner ℂ (A + ∑ i, ((2 : ℂ) • G i + Q i)) u : ℂ) =
    inner ℂ A u + ∑ i, ((2 : ℂ) * inner ℂ (G i) u + inner ℂ (Q i) u) := by
  rw [inner_add_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_add_left, inner_smul_left, map_ofNat (starRingEnd ℂ) 2]
end abstract

theorem mulH_val (g : TestFun 2) (U : H2 2) : (g.mulH U).val = g.mul U.val := rfl
theorem mulH_grad (g : TestFun 2) (U : H2 2) (i : Fin 2) :
    (g.mulH U).grad i = g.mul (U.grad i) + (g.pd i).mul U.val := rfl
theorem mulH_lap (g : TestFun 2) (U : H2 2) : (g.mulH U).lap = g.mul U.lap +
    ∑ i, ((2 : ℂ) • (g.pd i).mul (U.grad i) + ((g.pd i).pd i).mul U.val) := rfl

attribute [local irreducible] TestFun.mul TestFun.mulH

theorem mulH_cross (g : TestFun 2) (U : H2 2) (i : Fin 2) :
    (inner ℂ ((g.pd i).mul (U.grad i)) (g.mul U.val) : ℂ) =
      inner ℂ ((g.mulH U).grad i - (g.pd i).mul U.val) ((g.pd i).mul U.val) := by
  rw [inner_mul_swap, mulH_grad, add_sub_cancel_right]

theorem mulH_inner (g : TestFun 2) (U : H2 2) : (inner ℂ (g.mulH U).lap (g.mulH U).val : ℂ) =
    inner ℂ (g.mul U.lap) (g.mul U.val) +
      ∑ i, ((2 : ℂ) * inner ℂ ((g.mulH U).grad i - (g.pd i).mul U.val) ((g.pd i).mul U.val) +
        inner ℂ (((g.pd i).pd i).mul U.val) (g.mul U.val)) := by
  rw [mulH_lap, mulH_val]
  refine (inner_expand _ _ _ _).trans ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [mulH_cross]

/-- **Local gradient estimate.** -/
theorem grad_cut : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : H2 2),
    K ((chi n).mulH U) ≤ C * (BI (2 * (n + 1)) U.lap + BI (2 * (n + 1)) U.val) := by
  obtain ⟨C, hC, hb⟩ := chi_bounds
  refine ⟨20 * C ^ 2 + 5, by positivity, fun n U => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : TestFun 2, g = chi n := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = g.mulH U := ⟨_, rfl⟩
  have hp : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hCn : C / ((n : ℝ) + 1) ≤ C := div_le_self (by linarith) hp
  have hz : ∀ x : R2, 2 * ((n : ℝ) + 1) < ‖x‖ → g.f x = 0 := by rw [hg]; exact chi_zero n
  obtain ⟨a, ha⟩ : ∃ a, a = BI (2 * (n + 1)) U.lap := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = BI (2 * (n + 1)) U.val := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ BI_nonneg _ _
  have hb0 : 0 ≤ b := hb' ▸ BI_nonneg _ _
  have n1 : ‖g.mul U.lap‖ ^ 2 ≤ a := by
    have := norm_mul_sq_le g (C := 1) (by rw [hg]; exact abs_chi_le n) hz U.lap
    rw [ha]; linarith
  have n2 : ‖g.mul U.val‖ ^ 2 ≤ b := by
    have := norm_mul_sq_le g (C := 1) (by rw [hg]; exact abs_chi_le n) hz U.val
    rw [hb']; linarith
  have n3 : ∀ i, ‖(g.pd i).mul U.val‖ ^ 2 ≤ C ^ 2 * b := fun i => by
    rw [hb']; exact norm_mul_sq_le _ (fun x => by rw [hg]; exact ((hb n i).1 x).trans hCn) (pd_eq_zero hz i) _
  have n4 : ∀ i, ‖((g.pd i).pd i).mul U.val‖ ^ 2 ≤ C ^ 2 * b := fun i => by
    rw [hb']
    exact norm_mul_sq_le _ (fun x => by rw [hg]; exact ((hb n i).2 x).trans hCn) (pd_eq_zero (pd_eq_zero hz i) i) _
  have hK : K V = -(inner ℂ V.lap V.val).re := by rw [re_inner_lap_val, neg_neg]
  have hsplit := mulH_inner g U
  rw [← hV] at hsplit
  have h0 := grad_term (V.grad 0) _ _ _ (n3 0) (n4 0) n2
  have h1 := grad_term (V.grad 1) _ _ _ (n3 1) (n4 1) n2
  have r0 := abs_le.1 (re_inner_le (g.mul U.lap) (g.mul U.val) 1 one_pos)
  have hKV : K V = ‖V.grad 0‖ ^ 2 + ‖V.grad 1‖ ^ 2 := by rw [K, Fin.sum_univ_two]
  rw [hsplit, Complex.add_re, Fin.sum_univ_two, Complex.add_re] at hK
  norm_num at r0
  rw [← hg, ← ha, ← hb', ← hV]
  have hCa : 0 ≤ C ^ 2 * a := by positivity
  linarith [r0.1]

theorem norm_expand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : E) (G Q : Fin 2 → E) :
    ‖A + ∑ i, ((2 : ℂ) • G i + Q i)‖ ≤ ‖A‖ + 2 * ‖G 0‖ + ‖Q 0‖ + 2 * ‖G 1‖ + ‖Q 1‖ := by
  rw [Fin.sum_univ_two]
  have s0 : ‖(2 : ℂ) • G 0‖ = 2 * ‖G 0‖ := by rw [norm_smul, Complex.norm_ofNat]
  have s1 : ‖(2 : ℂ) • G 1‖ = 2 * ‖G 1‖ := by rw [norm_smul, Complex.norm_ofNat]
  rw [← s0, ← s1]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_add_le ((2 : ℂ) • G 0 + Q 0) ((2 : ℂ) • G 1 + Q 1)
  have h2 := norm_add_le ((2 : ℂ) • G 0) (Q 0)
  have h3 := norm_add_le ((2 : ℂ) • G 1) (Q 1)
  linarith

theorem five_sq (x y z u v : ℝ) : (x + y + z + u + v) ^ 2 ≤ 5 * (x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2 + v ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (x - u), sq_nonneg (x - v), sq_nonneg (y - z),
    sq_nonneg (y - u), sq_nonneg (y - v), sq_nonneg (z - u), sq_nonneg (z - v), sq_nonneg (u - v)]

/-- On the support of `∂χ₀` the field and `χ₂` times the field have the same gradient. -/
theorem nested (U : H2 2) (i : Fin 2) :
    ((chi 0).pd i).mul (U.grad i) = ((chi 0).pd i).mul (((chi 2).mulH U).grad i) := by
  apply Lp.ext
  have e := mulH_grad (chi 2) U i
  filter_upwards [((chi 0).pd i).coeFn_mul (U.grad i), ((chi 0).pd i).coeFn_mul (((chi 2).mulH U).grad i),
    (chi 2).coeFn_mul (U.grad i), ((chi 2).pd i).coeFn_mul U.val,
    Lp.coeFn_add ((chi 2).mul (U.grad i)) (((chi 2).pd i).mul U.val)] with x h1 h2 h3 h4 h5
  rw [h1, h2, e, h5, Pi.add_apply, h3, h4]
  by_cases hx : 2 < ‖x‖
  · rw [pd_eq_zero (R := 2) (fun y hy => chi_zero 0 y (by simpa using hy)) i x hx]; simp
  · push_neg at hx
    have g1 : (chi 2).f x = 1 := chi_eq_one (by norm_num; linarith)
    have g2 : ((chi 2).pd i).f x = 0 := by
      have h : (chi 2 : TestFun 2).f =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (by linarith : ‖x‖ < 3)] with y hy
        exact chi_eq_one (by norm_num; exact (le_of_lt hy))
      show fderiv ℝ (chi 2 : TestFun 2).f x (ev i) = 0
      rw [h.fderiv_eq]; simp
    rw [g1, g2]; simp

/-- **Local second-order estimate.** -/
theorem hess_cut : ∃ C : ℝ, 0 < C ∧ ∀ U : H2 2,
    D ((chi 0).mulH U) + M ((chi 0).mulH U) ≤ C * (BI 6 U.lap + BI 6 U.val) := by
  obtain ⟨C, hC, hb⟩ := chi_bounds
  obtain ⟨C', hC', hg⟩ := grad_cut
  refine ⟨6 + 40 * C ^ 2 * C' + 10 * C ^ 2, by positivity, fun U => ?_⟩
  have hK := hg 2 U
  norm_num at hK
  obtain ⟨V, hV⟩ : ∃ V, V = (chi 2).mulH U := ⟨_, rfl⟩
  obtain ⟨g, hg'⟩ : ∃ g : TestFun 2, g = chi 0 := ⟨_, rfl⟩
  have b1 : ∀ i x, |(g.pd i).f x| ≤ C := fun i x => by rw [hg']; simpa using (hb 0 i).1 x
  have b2 : ∀ i x, |((g.pd i).pd i).f x| ≤ C := fun i x => by rw [hg']; simpa using (hb 0 i).2 x
  have z0 : ∀ x : R2, 6 < ‖x‖ → g.f x = 0 := fun x hx => by
    rw [hg']; exact chi_zero 0 x (by norm_num; linarith)
  obtain ⟨a, ha⟩ : ∃ a, a = BI 6 U.lap := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = BI 6 U.val := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ BI_nonneg _ _
  have hb0 : 0 ≤ b := hb' ▸ BI_nonneg _ _
  rw [← ha, ← hb'] at hK ⊢
  rw [← hV] at hK
  rw [← hg']
  have n1 : ‖g.mul U.lap‖ ^ 2 ≤ a := by
    have := norm_mul_sq_le g (C := 1) (by rw [hg']; exact abs_chi_le 0) z0 U.lap
    rw [ha]; linarith
  have n2 : ‖g.mul U.val‖ ^ 2 ≤ b := by
    have := norm_mul_sq_le g (C := 1) (by rw [hg']; exact abs_chi_le 0) z0 U.val
    rw [hb']; linarith
  have n4 : ∀ i, ‖((g.pd i).pd i).mul U.val‖ ^ 2 ≤ C ^ 2 * b := fun i => by
    rw [hb']; exact norm_mul_sq_le _ (b2 i) (pd_eq_zero (pd_eq_zero z0 i) i) _
  have n3 : ∀ i, ‖(g.pd i).mul (U.grad i)‖ ^ 2 ≤ C ^ 2 * ‖V.grad i‖ ^ 2 := fun i => by
    have h1 : (g.pd i).mul (U.grad i) = (g.pd i).mul (V.grad i) := by rw [hg', hV]; exact nested U i
    rw [h1, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (TestFun.norm_mul_le _ (b1 i) _) 2
  have hKV : K V = ‖V.grad 0‖ ^ 2 + ‖V.grad 1‖ ^ 2 := by rw [K, Fin.sum_univ_two]
  have hM : M (g.mulH U) ≤ b := by rw [M, mulH_val]; exact n2
  have hD : D (g.mulH U) ≤ 5 * (a + 4 * (C ^ 2 * ‖V.grad 0‖ ^ 2) + C ^ 2 * b + 4 * (C ^ 2 * ‖V.grad 1‖ ^ 2) + C ^ 2 * b) := by
    rw [D, mulH_lap]
    have t1 := norm_expand (g.mul U.lap) (fun i => (g.pd i).mul (U.grad i)) (fun i => ((g.pd i).pd i).mul U.val)
    beta_reduce at t1
    have t2 := (pow_le_pow_left₀ (norm_nonneg _) t1 2).trans (five_sq _ _ _ _ _)
    refine t2.trans ?_
    have m0 := n3 0
    have m1 := n3 1
    have q0 := n4 0
    have q1 := n4 1
    rw [mul_pow, mul_pow]
    linarith
  have hCK : C ^ 2 * K V ≤ C ^ 2 * (C' * (a + b)) := by gcongr
  rw [hKV] at hCK
  have h1 : 0 ≤ C ^ 2 * C' * b := by positivity
  have h2 : 0 ≤ C ^ 2 * C' * a := by positivity
  have h3 : 0 ≤ C ^ 2 * a := by positivity
  have h4 : 0 ≤ C ^ 2 * b := by positivity
  linarith

end ReyesMath.GC134
