import MathProofs.GC16TubeKernel

/-!
# GC16: horizontal contour shift through removable zeros of the symbol

If `A` is holomorphic and bounded in a strip and vanishes at every zero of the complexified
symbol there, the integral of `A / PP` over the real line equals its integral over a shifted
horizontal line. The zeros of `PP` are simple, so the quotient extends continuously.
-/

open MeasureTheory Set Filter Topology Complex
open scoped Interval
namespace ReyesMath.GC16Tube

variable {K ν : ℝ}

theorem hasDerivAt_PP (K ν : ℝ) (s z : ℂ) :
    HasDerivAt (fun z => PP K ν z s)
      (2 * ((K : ℂ) - (2 * Real.pi) ^ 2 * (z ^ 2 + s ^ 2)) * (-((2 * Real.pi) ^ 2 * (2 * z)))) z := by
  unfold PP
  have h1 : HasDerivAt (fun z : ℂ => z ^ 2 + s ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const (s ^ 2)
  have h2 := ((h1.const_mul ((2 * Real.pi : ℂ) ^ 2)).const_sub (K : ℂ)).pow 2
  simpa using h2.add_const ((ν : ℂ) ^ 2)

/-- Zeros of the symbol on lines with real transverse frequency are simple. -/
theorem deriv_PP_ne (hν : 0 < ν) {s : ℝ} {z : ℂ} (hz : PP K ν z s = 0) :
    2 * ((K : ℂ) - (2 * Real.pi) ^ 2 * (z ^ 2 + (s : ℂ) ^ 2)) *
      (-((2 * Real.pi) ^ 2 * (2 * z))) ≠ 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hW : (K : ℂ) - (2 * Real.pi) ^ 2 * (z ^ 2 + (s : ℂ) ^ 2) ≠ 0 := by
    intro h
    unfold PP at hz
    rw [h] at hz
    simp at hz
    exact hν.ne' hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    unfold PP at hz
    have h2 : (((K - (2 * Real.pi) ^ 2 * s ^ 2) ^ 2 + ν ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← hz]; push_cast; ring
    have h3 := Complex.ofReal_eq_zero.1 h2
    nlinarith [sq_nonneg (K - (2 * Real.pi) ^ 2 * s ^ 2), pow_pos hν 2]
  simp [hW, hz0, hπ]

theorem countable_sq_eq (c : ℂ) : {z : ℂ | z ^ 2 = c}.Countable := by
  by_cases h : ∃ w : ℂ, w ^ 2 = c
  · obtain ⟨w, hw⟩ := h
    refine ((Set.toFinite {w, -w}).countable).mono fun z hz => ?_
    have : z ^ 2 = w ^ 2 := by rw [hw]; exact hz
    simpa using sq_eq_sq_iff_eq_or_eq_neg.1 this
  · have : {z : ℂ | z ^ 2 = c} = ∅ := by
      ext z; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact fun hz => h ⟨z, hz⟩
    rw [this]; exact countable_empty

theorem countable_roots (K ν : ℝ) (s : ℂ) : {z : ℂ | PP K ν z s = 0}.Countable := by
  have hπ : ((2 * Real.pi : ℂ)) ^ 2 ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact pow_ne_zero 2 (mul_ne_zero two_ne_zero this)
  refine ((countable_sq_eq (((K : ℂ) - ν * I) / (2 * Real.pi) ^ 2 - s ^ 2)).union
    (countable_sq_eq (((K : ℂ) + ν * I) / (2 * Real.pi) ^ 2 - s ^ 2))).mono fun z hz => ?_
  have h : ((K : ℂ) - (2 * Real.pi) ^ 2 * (z ^ 2 + s ^ 2) - ν * I) *
      ((K : ℂ) - (2 * Real.pi) ^ 2 * (z ^ 2 + s ^ 2) + ν * I) = 0 := by
    have : PP K ν z s = 0 := hz
    unfold PP at this
    linear_combination this - (ν : ℂ) ^ 2 * I_sq
  rcases mul_eq_zero.1 h with h | h
  · left
    change z ^ 2 = _
    rw [eq_sub_iff_add_eq, eq_div_iff hπ]
    linear_combination -h
  · right
    change z ^ 2 = _
    rw [eq_sub_iff_add_eq, eq_div_iff hπ]
    linear_combination -h

/-- The continuous extension of `A / PP`. -/
noncomputable def quo (K ν : ℝ) (A : ℂ → ℂ) (s z : ℂ) : ℂ :=
  if PP K ν z s = 0 then deriv A z / deriv (fun z => PP K ν z s) z else A z / PP K ν z s

theorem quo_of_ne {A : ℂ → ℂ} {s z : ℂ} (h : PP K ν z s ≠ 0) :
    quo K ν A s z = A z / PP K ν z s := if_neg h

theorem quo_eventuallyEq {A : ℂ → ℂ} {s z : ℂ} (h : PP K ν z s ≠ 0) :
    quo K ν A s =ᶠ[𝓝 z] fun z => A z / PP K ν z s := by
  have hc : ContinuousAt (fun z => PP K ν z s) z := (hasDerivAt_PP K ν s z).continuousAt
  filter_upwards [hc.eventually_ne h] with w hw using quo_of_ne hw

theorem quo_differentiableAt {A : ℂ → ℂ} {s z : ℂ} (hA : DifferentiableAt ℂ A z)
    (h : PP K ν z s ≠ 0) : DifferentiableAt ℂ (quo K ν A s) z :=
  (hA.div (hasDerivAt_PP K ν s z).differentiableAt h).congr_of_eventuallyEq (quo_eventuallyEq h)

theorem quo_continuousAt (hν : 0 < ν) {A : ℂ → ℂ} {s : ℝ} {z : ℂ}
    (hA : DifferentiableAt ℂ A z) (hr : PP K ν z s = 0 → A z = 0) :
    ContinuousAt (quo K ν A s) z := by
  by_cases h : PP K ν z s = 0
  · have hP := hasDerivAt_PP K ν s z
    have hne := deriv_PP_ne hν h
    rw [← continuousWithinAt_compl_self]
    have hP' := hasDerivAt_iff_tendsto_slope.1 hP
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hA.hasDerivAt).div hP' hne
    have hval : quo K ν A s z = deriv A z /
        (2 * ((K : ℂ) - (2 * Real.pi) ^ 2 * (z ^ 2 + (s : ℂ) ^ 2)) *
          (-((2 * Real.pi) ^ 2 * (2 * z)))) := by
      rw [quo, if_pos h, hP.deriv]
    unfold ContinuousWithinAt
    rw [hval]
    refine h1.congr' ?_
    have hs : ∀ᶠ w in 𝓝[≠] z, slope (fun z => PP K ν z s) z w ≠ 0 :=
      hP'.eventually_ne hne
    filter_upwards [hs, self_mem_nhdsWithin] with w hw hwz
    have hwz' : w - z ≠ 0 := sub_ne_zero.2 hwz
    simp only [slope_def_field, h, hr h, sub_zero] at hw ⊢
    have hPw : PP K ν w s ≠ 0 := fun h0 => hw (by rw [h0, zero_div])
    rw [Pi.div_apply, slope_def_field, slope_def_field, h, hr h, sub_zero, sub_zero,
      quo_of_ne hPw]
    field_simp
  · exact (quo_differentiableAt hA h).continuousAt

/-- Quantitative growth of the symbol uniformly in the strip. -/
theorem norm_PP_lower (K ν s : ℝ) (η : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t y : ℝ, T ≤ |t| → |y| ≤ η → 1 + t ^ 2 ≤ ‖PP K ν (t + y * I) s‖ := by
  refine ⟨|K| + 2 * η ^ 2 + 1, by positivity, fun t y ht hy => ?_⟩
  set c := (2 * Real.pi) ^ 2 with hc
  have hc1 : 36 ≤ c := by rw [hc]; nlinarith [Real.pi_gt_three]
  set X := K + c * (y ^ 2 - t ^ 2) - (2 * Real.pi * s) ^ 2 with hX
  have hy2 : y ^ 2 ≤ η ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have ht2 : |K| + 2 * η ^ 2 + 1 ≤ t ^ 2 := by
    have h1 : 1 ≤ |t| := by nlinarith [abs_nonneg K, sq_nonneg η]
    rw [← sq_abs t]; nlinarith
  have hXle : 1 + t ^ 2 ≤ -X := by
    have h3 : c * y ^ 2 ≤ c * η ^ 2 := mul_le_mul_of_nonneg_left hy2 (by linarith)
    have h4 := le_abs_self K
    have h5 := abs_nonneg K
    have h6 : (c - 1) * (|K| + 2 * η ^ 2 + 1) ≤ (c - 1) * t ^ 2 :=
      mul_le_mul_of_nonneg_left ht2 (by linarith)
    have h7 : 35 * |K| ≤ (c - 1) * |K| := mul_le_mul_of_nonneg_right (by linarith) h5
    have h9 : 0 ≤ (c - 2) * η ^ 2 := mul_nonneg (by linarith) (sq_nonneg η)
    have h10 := sq_nonneg (2 * Real.pi * s)
    rw [hX]
    nlinarith only [h3, h4, h6, h7, h9, h10, hc1, h5]
  have hsq : (X ^ 2) ^ 2 ≤ ‖PP K ν (t + y * I) s‖ ^ 2 := by
    rw [norm_PP_sq]
    have := mul_le_mul (le_add_of_nonneg_right (sq_nonneg (2 * c * y * t - ν)) : X ^ 2 ≤ _)
      (le_add_of_nonneg_right (sq_nonneg (2 * c * y * t + ν)) : X ^ 2 ≤ _) (sq_nonneg X)
      (by positivity)
    calc (X ^ 2) ^ 2 = X ^ 2 * X ^ 2 := by ring
      _ ≤ _ := this
  have h8 := (pow_le_pow_iff_left₀ (sq_nonneg X) (norm_nonneg _) two_ne_zero).1 hsq
  nlinarith [sq_nonneg t]

/-- **Contour shift.** -/
theorem line_shift (hν : 0 < ν) {A : ℂ → ℂ} {σ η C s : ℝ} (hη : 0 < η) (hησ : η < σ)
    (hA : DifferentiableOn ℂ A {z | |z.im| < σ})
    (hC : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ η → ‖A z‖ ≤ C)
    (hroot : ∀ z : ℂ, |z.im| < σ → PP K ν z s = 0 → A z = 0) :
    ∫ t : ℝ, A t / PP K ν t s = ∫ t : ℝ, A (t + η * I) / PP K ν (t + η * I) s := by
  have hopen : IsOpen {z : ℂ | |z.im| < σ} := isOpen_lt (by fun_prop) continuous_const
  have hAd : ∀ z : ℂ, |z.im| < σ → DifferentiableAt ℂ A z := fun z hz =>
    hA.differentiableAt (hopen.mem_nhds hz)
  have hqc : ∀ z : ℂ, |z.im| < σ → ContinuousAt (quo K ν A s) z := fun z hz =>
    quo_continuousAt hν (hAd z hz) (hroot z hz)
  obtain ⟨T₀, hT₀, hlow⟩ := norm_PP_lower K ν s η
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp) (by simpa using hη.le))
  have hqb : ∀ t y : ℝ, T₀ ≤ |t| → 0 ≤ y → y ≤ η → ‖quo K ν A s (t + y * I)‖ ≤ C / (1 + t ^ 2) := by
    intro t y ht hy0 hy
    have h1 := hlow t y ht (by rwa [abs_of_nonneg hy0])
    have hpos : 0 < ‖PP K ν (t + y * I) s‖ := by nlinarith [sq_nonneg t]
    rw [quo_of_ne (norm_pos_iff.1 hpos), norm_div]
    exact div_le_div₀ hC0 (hC _ (by simpa using hy0) (by simpa using hy)) (by positivity) h1
  -- integrability on a horizontal line
  have hint : ∀ y : ℝ, 0 ≤ y → y ≤ η → Integrable fun t : ℝ => quo K ν A s (t + y * I) := by
    intro y hy0 hy
    have hyσ : |y| < σ := by rw [abs_of_nonneg hy0]; linarith
    have hcont : Continuous fun t : ℝ => quo K ν A s (t + y * I) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + y * I)
        (hqc _ (by simpa using hyσ)) (by fun_prop)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-T₀) T₀)
      hcont.continuousOn
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by linarith, hT₀.le⟩)
    refine ((integrable_inv_one_add_sq).const_mul (C + B * (1 + T₀ ^ 2))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    rcases le_total T₀ |t| with ht | ht
    · refine (hqb t y ht hy0 hy).trans ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hB0 (sq_nonneg T₀)])
        (by positivity)
    · refine (hB t (abs_le.1 ht)).trans ?_
      rw [← div_eq_mul_inv, le_div_iff₀ h1]
      have : t ^ 2 ≤ T₀ ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
      nlinarith
  -- the rectangle identity
  have hrect : ∀ T : ℝ, 0 < T →
      (∫ x : ℝ in -T..T, quo K ν A s (x + (0 : ℝ) * I)) -
        (∫ x : ℝ in -T..T, quo K ν A s (x + η * I)) +
        I • (∫ y : ℝ in (0 : ℝ)..η, quo K ν A s (T + y * I)) -
        I • (∫ y : ℝ in (0 : ℝ)..η, quo K ν A s ((-T : ℝ) + y * I)) = 0 := by
    intro T hT
    have him : ∀ x : ℂ, x ∈ [[((-T : ℝ) : ℂ).re, ((T : ℂ) + η * I).re]] ×ℂ
        [[((-T : ℝ) : ℂ).im, ((T : ℂ) + η * I).im]] → |x.im| < σ := by
      intro x hx
      have h2 := hx.2
      simp only [mem_preimage, ofReal_im, add_im, mul_im, ofReal_re, I_im, mul_one, I_re,
        mul_zero, add_zero, zero_add, uIcc_of_le hη.le, mem_Icc] at h2
      rw [abs_of_nonneg h2.1]; linarith [h2.2]
    have h := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      (quo K ν A s) ((-T : ℝ) : ℂ) ((T : ℂ) + η * I) _ (countable_roots K ν s)
      (fun x hx => (hqc x (him x hx)).continuousWithinAt)
      (fun x hx => by
        refine quo_differentiableAt (hAd x (him x ?_)) hx.2
        have h1 := hx.1
        exact ⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h1.2⟩)
    simpa using h
  -- vertical sides vanish
  have hvert : ∀ S : ℝ → ℝ, (∀ T, |S T| = |T|) →
      Tendsto (fun T : ℝ => I • ∫ y : ℝ in (0 : ℝ)..η, quo K ν A s (S T + y * I)) atTop (𝓝 0) := by
    intro S hS
    have hlim : Tendsto (fun T : ℝ => C / (1 + T ^ 2) * |η - 0|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => 1 + T ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
      simpa using (h1.const_div_atTop C).mul_const |η - 0|
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop T₀] with T hT
    rw [norm_smul, norm_I, one_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le hη.le] at hy
    have h1 := hqb (S T) y (by rw [hS]; exact hT.trans (le_abs_self T)) hy.1.le hy.2
    rwa [← sq_abs (S T), hS, sq_abs] at h1
  have l0 := intervalIntegral_tendsto_integral (hint 0 le_rfl hη.le) tendsto_neg_atTop_atBot
    tendsto_id
  have l1 := intervalIntegral_tendsto_integral (hint η hη.le le_rfl) tendsto_neg_atTop_atBot
    tendsto_id
  have hlim := ((l0.sub l1).add (hvert (fun T => T) fun _ => rfl)).sub
    (hvert (fun T => -T) fun T => abs_neg T)
  have hz : Tendsto (fun T : ℝ =>
      (∫ x : ℝ in -T..id T, quo K ν A s (x + (0 : ℝ) * I)) -
        (∫ x : ℝ in -T..id T, quo K ν A s (x + η * I)) +
        I • (∫ y : ℝ in (0 : ℝ)..η, quo K ν A s (((fun T : ℝ => T) T : ℝ) + y * I)) -
        I • (∫ y : ℝ in (0 : ℝ)..η, quo K ν A s (((fun T : ℝ => -T) T : ℝ) + y * I)))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (hrect T hT).symm
  have heq := tendsto_nhds_unique hlim hz
  have hae : ∀ y : ℝ, (fun t : ℝ => quo K ν A s (t + y * I)) =ᵐ[volume]
      fun t => A (t + y * I) / PP K ν (t + y * I) s := by
    intro y
    have hcount : {t : ℝ | PP K ν (t + y * I) s = 0}.Countable := by
      refine (countable_roots K ν s).preimage_of_injOn (f := fun t : ℝ => (t : ℂ) + y * I) ?_
      intro a _ b _ hab
      simpa using hab
    filter_upwards [hcount.ae_notMem volume] with t ht
    exact quo_of_ne ht
  rw [← integral_congr_ae (hae η)]
  have h0 := integral_congr_ae (hae 0)
  simp only [ofReal_zero, zero_mul, add_zero] at h0 heq
  rw [← h0]
  simpa [sub_eq_zero] using heq

end ReyesMath.GC16Tube
