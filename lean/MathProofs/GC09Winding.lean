import MathProofs.FreeEvolution

/-!
# GC09, part 1: nontrivial winding forces a zero, and a zero costs second-order energy

* `exists_log_on_ball`: a continuous nowhere vanishing function on `ℝⁿ` has a continuous logarithm on
  every ball.  Hence a loop along which the phase winds forces a zero (`Winds.exists_zero`).
* `sup_bound`: `|U|² ≤ J (∫|ΔU|² + ∫|U|²)` on `H²(ℝ³)`.
* `energy_lower_bound`: if `u = A + U` with `U ∈ H²(ℝ³)` winds along some loop, then
  `|A|² ≤ J (∫|ΔU|² + ∫|U|²)`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform unitInterval
noncomputable section
namespace ReyesMath.GC09
open Sobolev Sobolev.H2

/-! ### Logarithms -/

section Log
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

theorem prod_telescope (f : ℕ → ℂ) (hf : ∀ i, f i ≠ 0) (n : ℕ) :
    ∏ i ∈ Finset.range n, f (i + 1) / f i = f n / f 0 := by
  induction n with
  | zero => simp [hf 0]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 := hf n
    have h2 := hf 0
    field_simp

theorem exists_log_on_ball {u : V → ℂ} (hu : Continuous u) (hne : ∀ x, u x ≠ 0) (R : ℝ) :
    ∃ L : V → ℂ, ContinuousOn L (Metric.closedBall 0 R) ∧
      ∀ x ∈ Metric.closedBall (0 : V) R, Complex.exp (L x) = u x := by
  have hK : IsCompact (Metric.closedBall (0 : V) R) := isCompact_closedBall 0 R
  rcases lt_or_ge R 0 with hR | hR
  · refine ⟨0, continuousOn_const, fun x hx => ?_⟩
    rw [Metric.closedBall_eq_empty.2 hR] at hx
    exact absurd hx (notMem_empty x)
  obtain ⟨x₀, _, hmin⟩ := hK.exists_isMinOn ⟨0, Metric.mem_closedBall_self hR⟩ hu.norm.continuousOn
  have hδ : 0 < ‖u x₀‖ := norm_pos_iff.2 (hne x₀)
  have huc := hK.uniformContinuousOn_of_continuous hu.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hη2⟩ := huc _ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (R / η)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hR hη.le) hN
  have hN1 : N ≠ 0 := by rintro rfl; simp at hN0
  obtain ⟨p, hp⟩ : ∃ p : ℕ → V → V, p = fun (i : ℕ) (x : V) => ((i : ℝ) / N) • x := ⟨_, rfl⟩
  have hpc : ∀ i, Continuous (p i) := fun i => by rw [hp]; exact continuous_const_smul _
  have hpm : ∀ i ≤ N, ∀ x ∈ Metric.closedBall (0 : V) R, p i x ∈ Metric.closedBall (0 : V) R := by
    intro i hi x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [hp]
    show ‖((i : ℝ) / N) • x‖ ≤ R
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : (i : ℝ) / N ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast hi)
    nlinarith [norm_nonneg x]
  have hslit : ∀ i < N, ∀ x ∈ Metric.closedBall (0 : V) R,
      u (p (i + 1) x) / u (p i x) ∈ Complex.slitPlane := by
    intro i hi x hx
    have h1 : dist (p (i + 1) x) (p i x) < η := by
      rw [hp, dist_eq_norm]
      show ‖(((i + 1 : ℕ) : ℝ) / N) • x - ((i : ℝ) / N) • x‖ < η
      have h2 : (((i + 1 : ℕ) : ℝ) / N) • x - ((i : ℝ) / N) • x = (1 / (N : ℝ)) • x := by
        rw [← sub_smul]; congr 1; push_cast; ring
      rw [h2, norm_smul, Real.norm_of_nonneg (by positivity), one_div, ← div_eq_inv_mul,
        div_lt_iff₀ hN0]
      rw [mem_closedBall_zero_iff] at hx
      rw [div_lt_iff₀ hη] at hN
      linarith
    have h3 := hη2 _ (hpm (i + 1) hi x hx) _ (hpm i hi.le x hx) h1
    have h4 : ‖u x₀‖ ≤ ‖u (p i x)‖ := hmin (hpm i hi.le x hx)
    have h5 : 0 < ‖u (p i x)‖ := hδ.trans_le h4
    have h6 : u (p (i + 1) x) / u (p i x) =
        1 + (u (p (i + 1) x) - u (p i x)) / u (p i x) := by
      have := hne (p i x)
      field_simp; ring
    rw [h6]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one h5, ← dist_eq_norm]
    exact h3.trans_le h4
  refine ⟨fun x => Complex.log (u 0) +
    ∑ i ∈ Finset.range N, Complex.log (u (p (i + 1) x) / u (p i x)), ?_, fun x hx => ?_⟩
  · refine continuousOn_const.add (continuousOn_finset_sum _ fun i hi => ?_)
    refine ContinuousOn.clog ?_ fun x hx => hslit i (Finset.mem_range.1 hi) x hx
    exact ((hu.comp (hpc (i + 1))).div (hu.comp (hpc i)) fun x => hne _).continuousOn
  · rw [Complex.exp_add, Complex.exp_log (hne 0), Complex.exp_sum]
    have h1 : ∏ i ∈ Finset.range N, Complex.exp (Complex.log (u (p (i + 1) x) / u (p i x))) =
        ∏ i ∈ Finset.range N, u (p (i + 1) x) / u (p i x) :=
      Finset.prod_congr rfl fun i _ => Complex.exp_log (div_ne_zero (hne _) (hne _))
    have h2 : p 0 x = 0 := by rw [hp]; simp
    have h3 : p N x = x := by
      rw [hp]
      show ((N : ℝ) / N) • x = x
      rw [div_self hN0.ne', one_smul]
    rw [h1, prod_telescope (fun i => u (p i x)) (fun i => hne _), h2, h3]
    exact mul_div_cancel₀ _ (hne 0)

/-- The phase of `u` winds along the loop `γ`: `u` does not vanish on `γ` and has no continuous
single-valued logarithm along it. -/
def Winds (u : V → ℂ) (γ : C(I, V)) : Prop :=
  γ 0 = γ 1 ∧ (∀ t, u (γ t) ≠ 0) ∧ ¬ ∃ L : C(I, ℂ), L 0 = L 1 ∧ ∀ t, Complex.exp (L t) = u (γ t)

/-- **Winding forces a zero.** -/
theorem Winds.exists_zero {u : V → ℂ} (hu : Continuous u) {γ : C(I, V)} (h : Winds u γ) :
    ∃ x, u x = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hγ, _, hL⟩ := h
  obtain ⟨R, hR⟩ := (isCompact_range γ.continuous).isBounded.subset_closedBall (0 : V)
  obtain ⟨L, hLc, hLe⟩ := exists_log_on_ball hu hcon R
  have hm : ∀ t, γ t ∈ Metric.closedBall (0 : V) R := fun t => hR (mem_range_self t)
  exact hL ⟨⟨fun t => L (γ t), hLc.comp_continuous γ.continuous hm⟩, congrArg L hγ,
    fun t => hLe _ (hm t)⟩

end Log

/-! ### The embedding `H²(ℝ³) ⊂ L^∞` -/

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem integrable_weight : Integrable fun ξ : R3 => 1 / (1 + qS ξ ^ 2) := by
  have hint := (integrable_one_add_norm (E := R3) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul 8
  refine hint.mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact (Continuous.aestronglyMeasurable (by
      unfold qS
      refine continuous_const.div (by fun_prop) fun ξ => ?_
      positivity))
  · obtain ⟨r, hr⟩ : ∃ r, r = ‖ξ‖ := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg _
    have hq : r ^ 2 ≤ qS ξ := by
      rw [qS, ← hr]
      have : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [sq_nonneg r]
    have hq2 : r ^ 4 ≤ qS ξ ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg r) hq 2
      nlinarith
    rw [Real.norm_of_nonneg (by positivity), ← hr, Real.rpow_neg (by positivity),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (r ^ 2 - 1), sq_nonneg (r - 1), sq_nonneg (r ^ 2 - r), sq_nonneg r,
      mul_nonneg hr0 (sq_nonneg (r - 1))]

/-- `J = ∫ dξ / (1 + |2πξ|⁴)`. -/
def J : ℝ := ∫ ξ : R3, 1 / (1 + qS ξ ^ 2)

theorem J_pos : 0 < J := by
  refine (integral_pos_iff_support_of_nonneg (fun ξ => by
    show (0 : ℝ) ≤ 1 / (1 + qS ξ ^ 2)
    positivity) integrable_weight).2 ?_
  have : Function.support (fun ξ : R3 => 1 / (1 + qS ξ ^ 2)) = univ := by
    ext ξ
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (show (0 : ℝ) < 1 / (1 + qS ξ ^ 2) by positivity).ne'
  rw [this]
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

theorem norm_le_integral_fourier {d : ℕ} (φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖φ x‖ ≤ ∫ ξ, ‖𝓕 (⇑φ) ξ‖ := by
  have hFφ : Integrable (𝓕 (⇑φ)) := by rw [← coe_fS]; exact (fS φ).integrable
  have hinv : 𝓕⁻ (𝓕 (⇑φ)) = ⇑φ := Continuous.fourier_inversion φ.continuous φ.integrable hFφ
  conv_lhs => rw [← hinv, Real.fourierIntegralInv_eq]
  refine le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)
  congr 1
  funext ξ
  simp [Circle.smul_def]

theorem sup_bound_schwartz3 (φ : SchwartzMap R3 ℂ) (x : R3) :
    ‖φ x‖ ^ 2 ≤ J * (‖toL2 (lapS φ)‖ ^ 2 + ‖toL2 φ‖ ^ 2) := by
  have hJ := J_pos
  rcases (norm_nonneg (φ x)).eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero]; positivity
  obtain ⟨t, ht⟩ : ∃ t, t = ‖φ x‖ / J := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have h1' : Integrable fun ξ : R3 => qS ξ ^ 2 * ‖𝓕 (⇑φ) ξ‖ ^ 2 := by
    refine (integrable_normSq (fS (lapS φ))).congr (Eventually.of_forall fun ξ => ?_)
    simp only
    rw [coe_fS, fourier_lapS, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (qS_nonneg ξ)]
    ring
  have h2' : Integrable fun ξ : R3 => ‖𝓕 (⇑φ) ξ‖ ^ 2 := by
    rw [← coe_fS]
    exact integrable_normSq (fS φ)
  have h12 : Integrable fun ξ : R3 => qS ξ ^ 2 * ‖𝓕 (⇑φ) ξ‖ ^ 2 + ‖𝓕 (⇑φ) ξ‖ ^ 2 := h1'.add h2'
  have hint : Integrable fun ξ : R3 => (t * (1 / (1 + qS ξ ^ 2)) +
      (qS ξ ^ 2 * ‖𝓕 (⇑φ) ξ‖ ^ 2 + ‖𝓕 (⇑φ) ξ‖ ^ 2) / t) / 2 :=
    ((integrable_weight.const_mul t).add (h12.div_const t)).div_const 2
  have hmono : ∀ ξ : R3, ‖𝓕 (⇑φ) ξ‖ ≤ (t * (1 / (1 + qS ξ ^ 2)) +
      (qS ξ ^ 2 * ‖𝓕 (⇑φ) ξ‖ ^ 2 + ‖𝓕 (⇑φ) ξ‖ ^ 2) / t) / 2 := by
    intro ξ
    obtain ⟨y, hy⟩ : ∃ y, y = ‖𝓕 (⇑φ) ξ‖ := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = 1 + qS ξ ^ 2 := ⟨_, rfl⟩
    have hw0 : 0 < w := by rw [hw]; positivity
    have h3 : qS ξ ^ 2 * y ^ 2 + y ^ 2 = w * y ^ 2 := by rw [hw]; ring
    rw [← hy, ← hw, h3, le_div_iff₀ two_pos]
    have hid : t * (1 / w) + w * y ^ 2 / t - y * 2 = (t - w * y) ^ 2 / (w * t) := by
      field_simp; ring
    have : 0 ≤ (t - w * y) ^ 2 / (w * t) := by positivity
    linarith
  have h4 : ∫ ξ : R3, ‖𝓕 (⇑φ) ξ‖ ≤
      (t * J + (‖toL2 (lapS φ)‖ ^ 2 + ‖toL2 φ‖ ^ 2) / t) / 2 := by
    have h5 : Integrable fun ξ : R3 => ‖𝓕 (⇑φ) ξ‖ := by rw [← coe_fS]; exact (fS φ).integrable.norm
    refine (integral_mono h5 hint hmono).trans (le_of_eq ?_)
    rw [integral_div, integral_add (integrable_weight.const_mul t) (h12.div_const t),
      integral_const_mul, integral_div, normSq_lapS, norm_toL2_sq_fourier, integral_add h1' h2', J]
  have h6 := (norm_le_integral_fourier φ x).trans h4
  obtain ⟨E, hE⟩ : ∃ E, E = ‖toL2 (lapS φ)‖ ^ 2 + ‖toL2 φ‖ ^ 2 := ⟨_, rfl⟩
  rw [← hE] at h6 ⊢
  have h7 : t * J = ‖φ x‖ := by rw [ht]; field_simp
  have h8 : E / t = E * J / ‖φ x‖ := by rw [ht]; field_simp
  rw [h7, h8] at h6
  have h9 : ‖φ x‖ ≤ E * J / ‖φ x‖ := by linarith
  rw [le_div_iff₀ h0] at h9
  nlinarith

/-- **`H²(ℝ³) ⊂ L^∞`.** -/
theorem sup_bound (U : H2 3) : ∀ᵐ x ∂(volume : Measure R3), ‖U.val x‖ ^ 2 ≤ J * (D U + M U) := by
  obtain ⟨φ, h0, -, h2⟩ := U.approx
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp h0).exists_seq_tendsto_ae
  have hcoe : ∀ᵐ x ∂(volume : Measure R3), ∀ n, (toL2 (φ n) : R3 → ℂ) x = φ n x :=
    ae_all_iff.2 fun n => coeFn_toL2 (φ n)
  have hs : Tendsto ns atTop atTop := hmono.tendsto_atTop
  filter_upwards [hns, hcoe] with x hx hc
  have hlim1 : Tendsto (fun i => ‖φ (ns i) x‖ ^ 2) atTop (𝓝 (‖U.val x‖ ^ 2)) := by
    have := (hx.norm).pow 2
    simpa only [hc] using this
  have hlim2 : Tendsto (fun i => J * (‖toL2 (lapS (φ (ns i)))‖ ^ 2 + ‖toL2 (φ (ns i))‖ ^ 2))
      atTop (𝓝 (J * (D U + M U))) :=
    ((((h2.comp hs).norm).pow 2).add (((h0.comp hs).norm).pow 2)).const_mul J
  exact le_of_tendsto_of_tendsto' hlim1 hlim2 fun i => sup_bound_schwartz3 (φ (ns i)) x

/-- `u` has second-order energy `e` relative to the far-field modulus `a`: `u = A + U` with `|A| = a`,
`U ∈ H²(ℝ³)` and `e = ∫|ΔU|² + ∫|U|²`. -/
def HasEnergy (a : ℝ) (u : R3 → ℂ) (e : ℝ) : Prop :=
  ∃ (A : ℂ) (U : H2 3), ‖A‖ = a ∧ (∀ᵐ x ∂(volume : Measure R3), u x = A + U.val x) ∧ D U + M U = e

/-- **The lower bound.**  If a continuous `u` winds along some loop, its second-order energy is at
least `a² / J`. -/
theorem energy_lower_bound {a : ℝ} {u : R3 → ℂ} (hu : Continuous u) {γ : C(I, R3)} (h : Winds u γ)
    {e : ℝ} (he : HasEnergy a u e) : a ^ 2 / J ≤ e := by
  obtain ⟨A, U, hA, hU, rfl⟩ := he
  obtain ⟨x₀, hx₀⟩ := h.exists_zero hu
  have hJ := J_pos
  have h1 : ∀ᵐ x ∂(volume : Measure R3), ‖u x - A‖ ^ 2 ≤ J * (D U + M U) := by
    filter_upwards [sup_bound U, hU] with x h2 h3
    rw [h3, add_sub_cancel_left]; exact h2
  have h2 : ∀ x, ‖u x - A‖ ^ 2 ≤ J * (D U + M U) := by
    have hcl : IsClosed {x : R3 | ‖u x - A‖ ^ 2 ≤ J * (D U + M U)} :=
      isClosed_le ((hu.sub continuous_const).norm.pow 2) continuous_const
    have hd : Dense {x : R3 | ‖u x - A‖ ^ 2 ≤ J * (D U + M U)} := Measure.dense_of_ae h1
    intro x
    have := hcl.closure_eq ▸ hd x
    exact this
  have h3 := h2 x₀
  rw [hx₀, zero_sub, norm_neg, hA] at h3
  rw [div_le_iff₀ hJ]; linarith

end ReyesMath.GC09
