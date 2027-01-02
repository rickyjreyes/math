import MathProofs.GC22Symbol

/-!
# GC22, part 3: uniqueness and existence of weak solutions

* `IsSol.eq_zero`, `IsSol.unique`: weak solutions are unique, for every operator whose top coefficient
  `P_{n+1}` is a nonzero polynomial (its symbol may have real zeros).
* `solU`, `isSol_solU`: the solution given by the companion flow at each frequency, whenever it is
  dominated by an `L²` function.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC22
open Sobolev SpectralConc FMult

variable {d n : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

theorem eq_of_inner_schwartz {x y : L2 d}
    (h : ∀ φ : SchwartzMap Rd ℂ, ⟪toL2 φ, x⟫_ℂ = ⟪toL2 φ, y⟫_ℂ) : x = y := by
  have h1 : (fun f : L2 d => ⟪f, x⟫_ℂ) = fun f => ⟪f, y⟫_ℂ :=
    DenseRange.equalizer denseRange_toL2 (by fun_prop) (by fun_prop) (funext h)
  have h2 := congrFun h1 (x - y)
  simp only at h2
  rw [← sub_eq_zero, ← inner_sub_right, inner_self_eq_zero, sub_eq_zero] at h2
  exact h2

theorem locallyIntegrable_sym_mul (Q : MvPolynomial (Fin d) ℂ) (u : L2 d) :
    LocallyIntegrable (fun ξ => sym Q ξ * FU u ξ) volume := by
  have h1 : LocallyIntegrable (FU u : Rd → ℂ) volume :=
    (Lp.memLp (FU u)).locallyIntegrable (by norm_num)
  rw [← locallyIntegrableOn_univ] at h1 ⊢
  exact h1.continuousOn_mul (continuous_sym Q).continuousOn
    isClosed_univ.isLocallyClosed

/-- The region where the top symbol is bounded below. -/
def good (Q : MvPolynomial (Fin d) ℂ) (N : ℕ) : Set Rd := {ξ | ‖ξ‖ ≤ N ∧ 1 ≤ N * ‖sym Q ξ‖}

theorem measurableSet_good (Q : MvPolynomial (Fin d) ℂ) (N : ℕ) : MeasurableSet (good Q N) :=
  ((isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul (continuous_sym Q).norm))).measurableSet

theorem exists_good {Q : MvPolynomial (Fin d) ℂ} {ξ : Rd} (h : sym Q ξ ≠ 0) : ∃ N, ξ ∈ good Q N := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max ‖ξ‖ (1 / ‖sym Q ξ‖))
  have h0 : 0 < ‖sym Q ξ‖ := norm_pos_iff.2 h
  refine ⟨N, (le_max_left _ _).trans hN, ?_⟩
  have := (le_max_right _ _).trans hN
  rwa [div_le_iff₀ h0] at this

/-- `1_K(ξ) R(ξ)/Q(ξ)`. -/
def quo (Q R : MvPolynomial (Fin d) ℂ) (N : ℕ) : Rd → ℂ :=
  (good Q N).indicator fun ξ => sym R ξ / sym Q ξ

theorem quo_meas (Q R : MvPolynomial (Fin d) ℂ) (N : ℕ) :
    AEStronglyMeasurable (quo Q R N) volume :=
  (((continuous_sym R).measurable.div (continuous_sym Q).measurable).indicator
    (measurableSet_good Q N)).aestronglyMeasurable

theorem quo_bound (Q R : MvPolynomial (Fin d) ℂ) (N : ℕ) : ∃ C, 0 ≤ C ∧ ∀ ξ, ‖quo Q R N ξ‖ ≤ C := by
  obtain ⟨C, hC, k, h⟩ := sym_growth R
  refine ⟨C * (1 + (N : ℝ) ^ 2) ^ k * N, by positivity, fun ξ => ?_⟩
  by_cases hξ : ξ ∈ good Q N
  · rw [quo, indicator_of_mem hξ, norm_div]
    have h0 : 0 < ‖sym Q ξ‖ := by
      by_contra hcon
      have h1 : ‖sym Q ξ‖ = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg _)
      have h2 := hξ.2
      rw [h1, mul_zero] at h2; linarith
    rw [div_le_iff₀ h0]
    have h3 : bw ξ ^ k ≤ (1 + (N : ℝ) ^ 2) ^ k := by
      refine pow_le_pow_left₀ (bw_pos ξ).le ?_ _
      rw [bw]; have := hξ.1; gcongr
    have h4 : C * bw ξ ^ k ≤ C * (1 + (N : ℝ) ^ 2) ^ k := by gcongr
    have h5 : 0 ≤ C * (1 + (N : ℝ) ^ 2) ^ k := by positivity
    calc ‖sym R ξ‖ ≤ C * (1 + (N : ℝ) ^ 2) ^ k := (h ξ).trans h4
      _ ≤ C * (1 + (N : ℝ) ^ 2) ^ k * (N * ‖sym Q ξ‖) := le_mul_of_one_le_right h5 hξ.2
      _ = _ := by ring
  · rw [quo, indicator_of_notMem hξ, norm_zero]; positivity

theorem IsSol.sub {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} {T : ℝ} {g : Fin (n + 1) → L2 d}
    {U V : Fin (n + 1) → ℝ → L2 d} (hU : IsSol P T g U) (hV : IsSol P T g V) :
    IsSol P T 0 fun j t => U j t - V j t where
  init j := by rw [hU.init, hV.init, sub_self]; rfl
  cont j := (hU.cont j).sub (hV.cont j)
  step j φ t ht := by
    simp only [inner_sub_right]; exact (hU.step j φ t ht).sub (hV.step j φ t ht)
  eqn φ t ht := by
    simp only [inner_sub_right]
    refine ((hU.eqn φ t ht).sub (hV.eqn φ t ht)).congr_deriv ?_
    rw [Finset.sum_sub_distrib]; ring

/-- A weak equation between `L²` functions, tested against Schwartz functions, holds a.e. on the
Fourier side. -/
theorem ae_of_weak (Q : MvPolynomial (Fin d) ℂ) (R : Fin (n + 1) → MvPolynomial (Fin d) ℂ)
    (z : L2 d) (w : Fin (n + 1) → L2 d)
    (h : ∀ φ : SchwartzMap Rd ℂ, ⟪toL2 (adj Q φ), z⟫_ℂ + ∑ j, ⟪toL2 (adj (R j) φ), w j⟫_ℂ = 0) :
    ∀ᵐ ξ ∂(volume : Measure Rd), sym Q ξ * FU z ξ + ∑ j, sym (R j) ξ * FU (w j) ξ = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ((locallyIntegrable_sym_mul _ _).add
    (locallyIntegrable_finset_sum _ fun j _ => locallyIntegrable_sym_mul _ _)) fun g hg hgs => ?_
  obtain ⟨φ, hφ⟩ := exists_schwartz_FU (d := d) (fun ξ => (g ξ : ℂ))
    (Complex.ofRealCLM.contDiff.comp hg) (hgs.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp))
  have hint : ∀ (Q : MvPolynomial (Fin d) ℂ) (u : L2 d),
      Integrable (fun ξ => conj (FU (toL2 φ) ξ) * (sym Q ξ * FU u ξ)) volume := fun Q u => by
    refine (L2.integrable_inner (𝕜 := ℂ) (FU (toL2 (adj Q φ))) (FU u)).congr ?_
    filter_upwards [FU_adj Q φ] with ξ h4
    rw [h4, RCLike.inner_apply, map_mul, Complex.conj_conj]; ring
  rw [← h φ]
  simp only [inner_adj]
  rw [← integral_finset_sum _ fun j _ => hint _ _,
    ← integral_add (hint _ _) (integrable_finset_sum _ fun j _ => hint _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hφ] with ξ h6
  rw [h6, Complex.conj_ofReal, Complex.real_smul, mul_add, Finset.mul_sum]

theorem scalar_ftc {F : ℝ → ℂ} {f : Fin (n + 1) → ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hF : ContinuousOn F (Icc 0 t)) (hf : ∀ j, Continuous (f j))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt F (-∑ j, f j s) s) (h0 : F 0 = 0) :
    F t + ∑ j, ∫ s in (0:ℝ)..t, f j s = 0 := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF hd
    ((continuous_finset_sum _ fun j _ => hf j).neg.intervalIntegrable 0 t)
  rw [h0, sub_zero, intervalIntegral.integral_neg,
    intervalIntegral.integral_finset_sum fun j _ => (hf j).intervalIntegrable 0 t] at h1
  rw [← h1]; exact neg_add_cancel _

/-- Integrated form of the equations for zero data. -/
theorem IsSol.integrated {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} {T : ℝ}
    {Z : Fin (n + 1) → ℝ → L2 d} (hZ : IsSol P T 0 Z) {Y : Fin (n + 1) → ℝ → L2 d}
    (hYc : ∀ j, Continuous (Y j)) (hYZ : ∀ j, ∀ t ∈ Icc 0 T, Y j t = Z j t) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    (∀ j : Fin n, Z j.castSucc t = ∫ s in (0:ℝ)..t, Y j.succ s) ∧
    ∀ᵐ ξ ∂(volume : Measure Rd), sym (P (Fin.last (n + 1))) ξ * FU (Z (Fin.last n) t) ξ +
      ∑ j : Fin (n + 1), sym (P j.castSucc) ξ * FU (∫ s in (0:ℝ)..t, Y j s) ξ = 0 := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hin : ∀ (f : L2 d) j, Continuous fun s => ⟪f, Y j s⟫_ℂ := fun f j =>
    (innerSL ℂ f).continuous.comp (hYc j)
  have hco : ∀ (f : L2 d) j, ContinuousOn (fun s => ⟪f, Z j s⟫_ℂ) (Icc 0 t) := fun f j =>
    ((innerSL ℂ f).continuous.comp_continuousOn (hZ.cont j)).mono hsub
  have hII : ∀ (f : L2 d) j, ∫ s in (0:ℝ)..t, ⟪f, Y j s⟫_ℂ = ⟪f, ∫ s in (0:ℝ)..t, Y j s⟫_ℂ := fun f j =>
    (innerSL ℂ f).intervalIntegral_comp_comm ((hYc j).intervalIntegrable 0 t)
  have hIo : ∀ s ∈ Ioo 0 t, s ∈ Ioo 0 T := fun s hs => ⟨hs.1, hs.2.trans_le ht.2⟩
  have hYs : ∀ s ∈ Ioo 0 t, ∀ j, Z j s = Y j s := fun s hs j =>
    (hYZ j s ⟨hs.1.le, (hIo s hs).2.le⟩).symm
  have h00 : ∀ (f : L2 d) j, ⟪f, Z j 0⟫_ℂ = 0 := fun f j => by
    rw [hZ.init]; exact inner_zero_right _
  constructor
  · intro j
    refine eq_of_inner_schwartz fun φ => ?_
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hco (toL2 φ) j.castSucc)
      (fun s hs => (hZ.step j φ s (hIo s hs)).congr_deriv (by rw [hYs s hs]))
      ((hin (toL2 φ) j.succ).intervalIntegrable 0 t)
    rw [h00, sub_zero, hII] at h1
    exact h1.symm
  · refine ae_of_weak _ (fun j : Fin (n + 1) => P j.castSucc) _ _ fun φ => ?_
    have h1 := scalar_ftc (F := fun s => ⟪toL2 (adj (P (Fin.last (n + 1))) φ), Z (Fin.last n) s⟫_ℂ)
      (f := fun (j : Fin (n + 1)) s => ⟪toL2 (adj (P j.castSucc) φ), Y j s⟫_ℂ) ht.1 (hco _ _)
      (fun j => hin _ j) (fun s hs => (hZ.eqn φ s (hIo s hs)).congr_deriv
        (congrArg Neg.neg (Finset.sum_congr rfl fun j _ => by rw [hYs s hs j]))) (h00 _ _)
    refine Eq.trans ?_ h1
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => (hII _ j).symm)

theorem ind_bound (Q : MvPolynomial (Fin d) ℂ) (N : ℕ) (ξ : Rd) :
    ‖(good Q N).indicator (fun _ => (1 : ℂ)) ξ‖ ≤ 1 := by
  by_cases h : ξ ∈ good Q N <;> simp [h]

theorem ind_meas (Q : MvPolynomial (Fin d) ℂ) (N : ℕ) :
    AEStronglyMeasurable ((good Q N).indicator fun _ => (1 : ℂ)) (volume : Measure Rd) :=
  (measurable_const.indicator (measurableSet_good Q N)).aestronglyMeasurable

/-- Restriction to the good region. -/
def cut (Q : MvPolynomial (Fin d) ℂ) (N : ℕ) : L2 d →L[ℂ] L2 d :=
  mulL2 _ (ind_meas Q N) (ind_bound Q N)

theorem coeFn_cut (Q : MvPolynomial (Fin d) ℂ) (N : ℕ) (u : L2 d) :
    (cut Q N u : Rd → ℂ) =ᵐ[volume] fun ξ => (good Q N).indicator (fun _ => (1 : ℂ)) ξ * u ξ :=
  coeFn_mulL2 _ _ _

theorem sum_ae {ι : Type*} (s : Finset ι) (f : ι → L2 d) :
    ((∑ i ∈ s, f i : L2 d) : Rd → ℂ) =ᵐ[volume] fun ξ => ∑ i ∈ s, f i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero ℂ 2 (volume : Measure Rd)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ξ h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- On the good region the equation can be solved for the top derivative. -/
theorem cut_last (Q : MvPolynomial (Fin d) ℂ) (R : Fin (n + 1) → MvPolynomial (Fin d) ℂ) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : L2 d) (w : Fin (n + 1) → L2 d),
      (∀ᵐ ξ ∂(volume : Measure Rd), sym Q ξ * z ξ + ∑ j, sym (R j) ξ * w j ξ = 0) →
      ∀ M, (∀ j, ‖cut Q N (w j)‖ ≤ M) → ‖cut Q N z‖ ≤ C * M := by
  obtain ⟨C, hC⟩ : ∃ C : Fin (n + 1) → ℝ, ∀ j, 0 ≤ C j ∧ ∀ ξ, ‖quo Q (R j) N ξ‖ ≤ C j :=
    ⟨fun j => (quo_bound Q (R j) N).choose, fun j => (quo_bound Q (R j) N).choose_spec⟩
  refine ⟨∑ j, C j, Finset.sum_nonneg fun i _ => (hC i).1, fun z w h M hM => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin (n + 1) → L2 d →L[ℂ] L2 d,
      B = fun j => mulL2 _ (quo_meas Q (R j) N) (hC j).2 := ⟨_, rfl⟩
  have hB1 : ∀ j u, (B j u : Rd → ℂ) =ᵐ[volume] fun ξ => quo Q (R j) N ξ * u ξ := fun j u => by
    rw [hB]; exact coeFn_mulL2 _ _ _
  have hB2 : ∀ j u, ‖B j u‖ ≤ C j * ‖u‖ := fun j u => by
    rw [hB]; exact ContinuousLinearMap.le_of_opNorm_le _ (opNorm_mulL2_le _ _ _) _
  have h3 : cut Q N z = -∑ j, B j (cut Q N (w j)) := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_cut Q N z, h, ae_all_iff.2 fun j => coeFn_cut Q N (w j),
      ae_all_iff.2 fun j => hB1 j (cut Q N (w j)), Lp.coeFn_neg (∑ j, B j (cut Q N (w j))),
      sum_ae Finset.univ fun j => B j (cut Q N (w j))] with ξ e1 e2 e3 e4 e5 e6
    rw [e1, e5, Pi.neg_apply, e6]
    simp only [e4, e3]
    by_cases hξ : ξ ∈ good Q N
    · have h0 : sym Q ξ ≠ 0 := fun h0 => by
        have := hξ.2; rw [h0, norm_zero, mul_zero] at this; linarith
      have h6 : ∀ j, quo Q (R j) N ξ * ((good Q N).indicator (fun _ => (1 : ℂ)) ξ * w j ξ) =
          sym (R j) ξ * w j ξ / sym Q ξ := fun j => by
        rw [quo, indicator_of_mem hξ, indicator_of_mem hξ]; ring
      simp only [h6]
      rw [indicator_of_mem hξ, one_mul, ← Finset.sum_div, ← neg_div, eq_div_iff h0]
      linear_combination e2
    · rw [indicator_of_notMem hξ]
      simp
  rw [h3, norm_neg, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    (hB2 j _).trans (mul_le_mul_of_nonneg_left (hM j) (hC j).1))

/-- Weak solutions with zero data vanish on each good region. -/
theorem IsSol.eq_zero_good {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ}
    {T : ℝ} {Z : Fin (n + 1) → ℝ → L2 d} (hZ : IsSol P T 0 Z) (hT : 0 ≤ T) (N : ℕ) :
    ∀ j, ∀ t ∈ Icc 0 T, cut (P (Fin.last (n + 1))) N (FU (Z j t)) = 0 := by
  obtain ⟨Y, hY⟩ : ∃ Y : Fin (n + 1) → ℝ → L2 d, Y = fun j t => Z j (max 0 (min t T)) := ⟨_, rfl⟩
  have hYc : ∀ j, Continuous (Y j) := fun j => by
    rw [hY]
    exact (hZ.cont j).comp_continuous (by fun_prop)
      fun t => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hYZ : ∀ j, ∀ t ∈ Icc 0 T, Y j t = Z j t := fun j t ht => by
    rw [hY]; simp only [min_eq_left ht.2, max_eq_right ht.1]
  have hint := fun t ht => hZ.integrated hYc hYZ (t := t) ht
  obtain ⟨W, hW⟩ : ∃ W : Fin (n + 1) → ℝ → L2 d, W = fun j t => ∫ s in (0:ℝ)..t, Y j s := ⟨_, rfl⟩
  have hWd : ∀ j t, HasDerivAt (W j) (Y j t) t := fun j t => by
    rw [hW]; exact ((hYc j).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hWa : ∀ j t, ∫ s in (0:ℝ)..t, Y j s = W j t := fun j t => by rw [hW]
  have hW0 : ∀ j, W j 0 = 0 := fun j => by rw [hW]; exact intervalIntegral.integral_same
  simp only [hWa] at hint
  clear hW hY hWa
  obtain ⟨C, hC, hcut⟩ := cut_last (P (Fin.last (n + 1))) (fun j : Fin (n + 1) => P j.castSucc) N
  obtain ⟨A, hA⟩ : ∃ A : L2 d →L[ℂ] L2 d, A = (cut (P (Fin.last (n + 1))) N).comp
    (FU (d := d)).toContinuousLinearEquiv.toContinuousLinearMap := ⟨_, rfl⟩
  have hAu : ∀ u, A u = cut (P (Fin.last (n + 1))) N (FU u) := fun u => by rw [hA]; rfl
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Fin (n + 1) → L2 d, G = fun t j => A (W j t) := ⟨_, rfl⟩
  have hGd : ∀ t, HasDerivAt G (fun j => A (Y j t)) t := fun t => by
    rw [hG, hasDerivAt_pi]
    intro j
    exact (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hWd j t)
  have hbd : ∀ t ∈ Icc 0 T, ∀ j, ‖A (Z j t)‖ ≤ (1 + C) * ‖G t‖ := by
    intro t ht j
    obtain ⟨h1, h2⟩ := hint t ht
    have hGn : 0 ≤ ‖G t‖ := norm_nonneg _
    have hGj : ∀ j, ‖A (W j t)‖ ≤ ‖G t‖ := fun j => by rw [hG]; exact norm_le_pi_norm (fun j => A (W j t)) j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have h3 := hcut _ _ h2 ‖G t‖ fun j => by rw [← hAu]; exact hGj j
      rw [hAu]; nlinarith
    · rw [h1 j]
      have := hGj j.succ
      nlinarith
  have hG0 : ∀ t ∈ Icc 0 T, G t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 1 + C)
      (fun t _ => (hGd t).continuousAt.continuousWithinAt) (fun t _ => (hGd t).hasDerivWithinAt)
      (by rw [hG]; funext j; show A (W j 0) = 0; rw [hW0, map_zero])
      (fun t ht => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
        rw [hYZ _ t ⟨ht.1, ht.2.le⟩]; exact hbd t ⟨ht.1, ht.2.le⟩ j)
  intro j t ht
  have h := hbd t ht j
  rw [hG0 t ht, norm_zero, mul_zero] at h
  rw [← hAu]; exact norm_le_zero_iff.1 h

/-- Weak solutions with zero data vanish. -/
theorem IsSol.eq_zero {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} (hP : P (Fin.last (n + 1)) ≠ 0)
    {T : ℝ} {Z : Fin (n + 1) → ℝ → L2 d} (hZ : IsSol P T 0 Z) :
    ∀ j, ∀ t ∈ Icc 0 T, Z j t = 0 := by
  intro j t ht
  have h12 : FU (Z j t) = 0 := by
    rw [Lp.ext_iff]
    filter_upwards [ae_all_iff.2 fun N => coeFn_cut (P (Fin.last (n + 1))) N (FU (Z j t)),
      ae_sym_ne_zero hP, Lp.coeFn_zero ℂ 2 (volume : Measure Rd)] with ξ e1 e2 e3
    obtain ⟨N, hN⟩ := exists_good e2
    have h := e1 N
    rw [hZ.eq_zero_good (ht.1.trans ht.2) N j t ht, e3, indicator_of_mem hN, one_mul] at h
    rw [e3, ← h]
  exact (map_eq_zero_iff _ (FU (d := d)).injective).1 h12

/-- **Uniqueness.** -/
theorem IsSol.unique {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} (hP : P (Fin.last (n + 1)) ≠ 0)
    {T : ℝ} {g : Fin (n + 1) → L2 d} {U V : Fin (n + 1) → ℝ → L2 d} (hU : IsSol P T g U)
    (hV : IsSol P T g V) : ∀ j, ∀ t ∈ Icc 0 T, U j t = V j t := fun j t ht =>
  sub_eq_zero.1 ((hU.sub hV).eq_zero hP j t ht)

end ReyesMath.GC22
