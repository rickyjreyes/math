import Mathlib

/-!
# GC16: the complexified symbol of `(Δ + K)² + ν²` on horizontal lines

For real `K`, `ν > 0` and `η > 0` the function
`(t, s) ↦ 1 / ((K - (2π)²((t + iη)² + s²))² + ν²)` is singular at isolated points of the plane,
but it is absolutely integrable, and its integral is `O(1/η)` with a constant that does not
depend on `η`. This is the `L¹ → L^∞` weighted estimate used for the exponential decay,
the bootstrap and the exclusion of super-exponential decay.
-/

open MeasureTheory Set Filter Topology Complex
namespace ReyesMath.GC16Tube

/-- `H a b c u = |u|^(-a) (|u| + c)^(-b)`. -/
noncomputable def H (a b c u : ℝ) : ℝ := |u| ^ (-a) * (|u| + c) ^ (-b)

theorem H_nonneg (a b : ℝ) {c : ℝ} (hc : 0 < c) (u : ℝ) : 0 ≤ H a b c u := by
  unfold H; positivity

theorem H_measurable (a b c : ℝ) : Measurable (H a b c) := by
  unfold H; fun_prop

theorem H_neg (a b c u : ℝ) : H a b c (-u) = H a b c u := by simp [H]

theorem integrable_H {a b c : ℝ} (hc : 0 < c) (ha1 : a < 1) (hb : 0 ≤ b) (hab : 1 < a + b) :
    Integrable (H a b c) := by
  have h1 : IntegrableOn (H a b c) (Ioc 0 1) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (show -1 < -a by linarith)).const_mul (c ^ (-b))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    refine h.mono' (H_measurable a b c).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (H_nonneg a b hc u), H, abs_of_pos hu.1, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hc (by linarith [hu.1]) (by linarith))
      (Real.rpow_nonneg hu.1.le _)
  have h2 : IntegrableOn (H a b c) (Ioi 1) := by
    have h := integrableOn_Ioi_rpow_of_lt (show -(a + b) < -1 by linarith) zero_lt_one
    refine h.mono' (H_measurable a b c).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (H_nonneg a b hc u), H, abs_of_pos hu0, neg_add, Real.rpow_add hu0]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hu0 (by linarith) (by linarith))
      (Real.rpow_nonneg hu0.le _)
  have h3 : IntegrableOn (H a b c) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1.union h2
  have h4 : IntegrableOn (H a b c) (Iio 0) := by
    have := h3.comp_neg
    simpa [H_neg] using this
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
  exact h4.union ((integrableOn_Ici_iff_integrableOn_Ioi).2 h3)

/-- The complexified symbol `(K - (2π)²(ζ² + s²))² + ν²`. -/
noncomputable def PP (K ν : ℝ) (ζ s : ℂ) : ℂ :=
  ((K : ℂ) - (2 * Real.pi) ^ 2 * (ζ ^ 2 + s ^ 2)) ^ 2 + (ν : ℂ) ^ 2

theorem continuous_PP (K ν : ℝ) : Continuous fun z : ℂ × ℂ => PP K ν z.1 z.2 := by
  unfold PP; fun_prop

/-- Exact modulus on a horizontal line. -/
theorem norm_PP_sq (K ν t s η : ℝ) :
    ‖PP K ν (t + η * I) s‖ ^ 2 =
      ((K + (2 * Real.pi) ^ 2 * (η ^ 2 - t ^ 2) - (2 * Real.pi * s) ^ 2) ^ 2 +
        (2 * (2 * Real.pi) ^ 2 * η * t - ν) ^ 2) *
      ((K + (2 * Real.pi) ^ 2 * (η ^ 2 - t ^ 2) - (2 * Real.pi * s) ^ 2) ^ 2 +
        (2 * (2 * Real.pi) ^ 2 * η * t + ν) ^ 2) := by
  have h : PP K ν (t + η * I) s =
      (((K + (2 * Real.pi) ^ 2 * (η ^ 2 - t ^ 2) - (2 * Real.pi * s) ^ 2 : ℝ) : ℂ) +
        ((-(2 * (2 * Real.pi) ^ 2 * η * t - ν) : ℝ) : ℂ) * I) *
      (((K + (2 * Real.pi) ^ 2 * (η ^ 2 - t ^ 2) - (2 * Real.pi * s) ^ 2 : ℝ) : ℂ) +
        ((-(2 * (2 * Real.pi) ^ 2 * η * t + ν) : ℝ) : ℂ) * I) := by
    unfold PP
    push_cast
    linear_combination ((ν : ℂ) ^ 2 + (2 * Real.pi : ℂ) ^ 4 * (η : ℂ) ^ 4 * (I ^ 2 - 1)
      + 2 * ((2 * Real.pi : ℂ) ^ 2) * (η : ℂ) ^ 2 *
        (-(K : ℂ) + (2 * Real.pi : ℂ) ^ 2 * t ^ 2 + (2 * Real.pi : ℂ) ^ 2 * s ^ 2)
      + 4 * (2 * Real.pi : ℂ) ^ 4 * (t : ℂ) * (η : ℂ) ^ 3 * I) * I_sq
  rw [h, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]
  ring

/-- The scalar interpolation inequality behind the kernel bound. -/
theorem scalar_lower {X r m M ν : ℝ} (hν : 0 < ν) (hr : 0 < r) (hm : 0 < m)
    (hX : r ^ 2 ≤ |X|) (hmM : m ≤ M) (hνM : ν ≤ M) :
    r ^ (1 / 2 : ℝ) * (r + Real.sqrt ν) * (m ^ (3 / 4 : ℝ) * (m + ν) ^ (1 / 2 : ℝ)) ≤
      4 * Real.sqrt ((X ^ 2 + m ^ 2) * (X ^ 2 + M ^ 2)) := by
  have hM : 0 < M := hν.trans_le hνM
  have hX0 : 0 < |X| := (by positivity : 0 < r ^ 2).trans_le hX
  have h1 : r ^ (1 / 2 : ℝ) * m ^ (3 / 4 : ℝ) ≤ Real.sqrt (X ^ 2 + m ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have e1 : (r ^ (1 / 2 : ℝ) * m ^ (3 / 4 : ℝ)) ^ 2 =
        ((r ^ 2) ^ 2) ^ (1 / 4 : ℝ) * (m ^ 2) ^ (3 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
        ← Real.rpow_mul hm.le, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hr.le, ← Real.rpow_mul hm.le]
      norm_num
    have hg := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by positivity : 0 ≤ (r ^ 2) ^ 2) (sq_nonneg m)
      (by norm_num)
    have hX2 : (r ^ 2) ^ 2 ≤ X ^ 2 := by
      rw [← sq_abs X]; exact pow_le_pow_left₀ (by positivity) hX 2
    rw [e1]
    nlinarith [sq_nonneg m, sq_nonneg (r ^ 2)]
  have h2 : (r + Real.sqrt ν) * (m + ν) ^ (1 / 2 : ℝ) ≤ 4 * Real.sqrt (X ^ 2 + M ^ 2) := by
    rw [← Real.sqrt_eq_rpow]
    have hsM : Real.sqrt (m + ν) ≤ 2 * Real.sqrt M := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have a1 : r * Real.sqrt M ≤ Real.sqrt (X ^ 2 + M ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt hM.le]
      have := mul_le_mul_of_nonneg_right hX hM.le
      nlinarith [sq_nonneg (|X| - M), sq_abs X]
    have a2 : Real.sqrt ν * Real.sqrt M ≤ Real.sqrt (X ^ 2 + M ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt hM.le, Real.sq_sqrt hν.le]
      nlinarith [sq_nonneg X]
    have h0 : 0 ≤ r + Real.sqrt ν := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsM h0]
  rw [Real.sqrt_mul (by positivity)]
  calc _ = (r ^ (1 / 2 : ℝ) * m ^ (3 / 4 : ℝ)) *
        ((r + Real.sqrt ν) * (m + ν) ^ (1 / 2 : ℝ)) := by ring
    _ ≤ Real.sqrt (X ^ 2 + m ^ 2) * (4 * Real.sqrt (X ^ 2 + M ^ 2)) :=
        mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)
    _ = _ := by ring

noncomputable def h1 (ν r : ℝ) : ℝ := H (1 / 2) 1 (Real.sqrt ν) r
noncomputable def h2 (ν u : ℝ) : ℝ := H (3 / 4) (1 / 2) ν u

/-- `β(t)`: the (scaled) radius of the near-singular circle on the line `Im = η`. -/
noncomputable def rad (K η t : ℝ) : ℝ :=
  Real.sqrt (max (K + (2 * Real.pi) ^ 2 * (η ^ 2 - t ^ 2)) 0)

theorem rad_dist (b σ : ℝ) : (|σ| - Real.sqrt (max b 0)) ^ 2 ≤ |b - σ ^ 2| := by
  rcases le_total b 0 with hb | hb
  · rw [max_eq_right hb, Real.sqrt_zero, sub_zero, sq_abs, abs_of_nonpos (by nlinarith [sq_nonneg σ])]
    linarith
  · rw [max_eq_left hb]
    set q := Real.sqrt b with hq
    have hqb : q ^ 2 = b := Real.sq_sqrt hb
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hs0 := abs_nonneg σ
    rw [← hqb, ← sq_abs σ]
    rw [show q ^ 2 - |σ| ^ 2 = -((|σ| - q) * (|σ| + q)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ |σ| + q), ← sq_abs, sq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The dominating function: a product of two integrable one-dimensional profiles, after
translations in `s`. -/
noncomputable def dom (K ν η : ℝ) (z : ℝ × ℝ) : ℝ :=
  4 * ((h1 ν (2 * Real.pi * z.2 - rad K η z.1) + h1 ν (2 * Real.pi * z.2 + rad K η z.1)) *
    (h2 ν (2 * (2 * Real.pi) ^ 2 * η * z.1 - ν) + h2 ν (2 * (2 * Real.pi) ^ 2 * η * z.1 + ν)))

theorem inv_norm_PP_le {K ν η t s : ℝ} (hν : 0 < ν)
    (h1' : 2 * Real.pi * s - rad K η t ≠ 0) (h2' : 2 * Real.pi * s + rad K η t ≠ 0)
    (h3' : 2 * (2 * Real.pi) ^ 2 * η * t - ν ≠ 0) (h4' : 2 * (2 * Real.pi) ^ 2 * η * t + ν ≠ 0) :
    ‖PP K ν (t + η * I) s‖⁻¹ ≤ dom K ν η (t, s) := by
  set σ := 2 * Real.pi * s with hσ
  set ρ := rad K η t with hρ
  set Y := 2 * (2 * Real.pi) ^ 2 * η * t with hY
  set b := K + (2 * Real.pi) ^ 2 * (η ^ 2 - t ^ 2) with hb
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  -- the radial variable
  obtain ⟨r, hr, hrX, hrh⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 ≤ |b - σ ^ 2| ∧
      (r ^ (1 / 2 : ℝ) * (r + Real.sqrt ν))⁻¹ ≤ h1 ν (σ - ρ) + h1 ν (σ + ρ) := by
    have hd := rad_dist b σ
    have hH : ∀ u : ℝ, u ≠ 0 → (|u| ^ (1 / 2 : ℝ) * (|u| + Real.sqrt ν))⁻¹ = h1 ν u := by
      intro u hu
      rw [h1, H, Real.rpow_neg (abs_nonneg _), Real.rpow_neg (by positivity), Real.rpow_one,
        mul_inv]
    rcases le_total 0 σ with h0 | h0
    · refine ⟨|σ - ρ|, abs_pos.2 h1', ?_, ?_⟩
      · rw [sq_abs]; rw [abs_of_nonneg h0] at hd; exact hd
      · rw [hH _ h1']
        have := H_nonneg (1 / 2) 1 hsν (σ + ρ)
        simp only [h1] at this ⊢; linarith
    · refine ⟨|σ + ρ|, abs_pos.2 h2', ?_, ?_⟩
      · rw [sq_abs]; rw [abs_of_nonpos h0] at hd
        calc (σ + ρ) ^ 2 = (-σ - ρ) ^ 2 := by ring
          _ ≤ _ := hd
      · rw [hH _ h2']
        have := H_nonneg (1 / 2) 1 hsν (σ - ρ)
        simp only [h1] at this ⊢; linarith
  -- the normal variable
  obtain ⟨m, M, hm, hmM, hνM, hprod, hmh⟩ : ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ν ≤ M ∧
      ((b - σ ^ 2) ^ 2 + (Y - ν) ^ 2) * ((b - σ ^ 2) ^ 2 + (Y + ν) ^ 2) =
        ((b - σ ^ 2) ^ 2 + m ^ 2) * ((b - σ ^ 2) ^ 2 + M ^ 2) ∧
      (m ^ (3 / 4 : ℝ) * (m + ν) ^ (1 / 2 : ℝ))⁻¹ ≤ h2 ν (Y - ν) + h2 ν (Y + ν) := by
    have hH : ∀ u : ℝ, u ≠ 0 → (|u| ^ (3 / 4 : ℝ) * (|u| + ν) ^ (1 / 2 : ℝ))⁻¹ = h2 ν u := by
      intro u hu
      rw [h2, H, Real.rpow_neg (abs_nonneg _), Real.rpow_neg (by positivity), mul_inv]
    rcases le_total 0 Y with h0 | h0
    · refine ⟨|Y - ν|, |Y + ν|, abs_pos.2 h3', ?_, ?_, by rw [sq_abs, sq_abs], ?_⟩
      · rw [abs_of_nonneg (by linarith : 0 ≤ Y + ν)]; exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [abs_of_nonneg (by linarith : 0 ≤ Y + ν)]; linarith
      · rw [hH _ h3']
        have := H_nonneg (3 / 4) (1 / 2) hν (Y + ν)
        simp only [h2] at this ⊢; linarith
    · refine ⟨|Y + ν|, |Y - ν|, abs_pos.2 h4', ?_, ?_, by rw [sq_abs, sq_abs]; ring, ?_⟩
      · rw [abs_of_nonpos (by linarith : Y - ν ≤ 0)]; exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [abs_of_nonpos (by linarith : Y - ν ≤ 0)]; linarith
      · rw [hH _ h4']
        have := H_nonneg (3 / 4) (1 / 2) hν (Y - ν)
        simp only [h2] at this ⊢; linarith
  have hlow := scalar_lower hν hr hm hrX hmM hνM
  have hnorm : ‖PP K ν (t + η * I) s‖ =
      Real.sqrt (((b - σ ^ 2) ^ 2 + m ^ 2) * ((b - σ ^ 2) ^ 2 + M ^ 2)) := by
    rw [← hprod, ← Real.sqrt_sq (norm_nonneg _), norm_PP_sq]
  rw [← hnorm] at hlow
  set A := r ^ (1 / 2 : ℝ) * (r + Real.sqrt ν) with hA
  set B := m ^ (3 / 4 : ℝ) * (m + ν) ^ (1 / 2 : ℝ) with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hN : 0 < ‖PP K ν (t + η * I) s‖ := by nlinarith [mul_pos hA0 hB0]
  calc ‖PP K ν (t + η * I) s‖⁻¹ ≤ 4 * (A⁻¹ * B⁻¹) := by
        rw [← mul_inv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hN (by positivity)]
        linarith
    _ ≤ dom K ν η (t, s) := by
        unfold dom
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul hrh hmh (by positivity) ((by positivity : (0 : ℝ) ≤ A⁻¹).trans hrh)

theorem h1_integrable {ν : ℝ} (hν : 0 < ν) : Integrable (h1 ν) :=
  integrable_H (Real.sqrt_pos.2 hν) (by norm_num) (by norm_num) (by norm_num)

theorem h2_integrable {ν : ℝ} (hν : 0 < ν) : Integrable (h2 ν) :=
  integrable_H hν (by norm_num) (by norm_num) (by norm_num)

theorem h1_nonneg {ν : ℝ} (hν : 0 < ν) (u : ℝ) : 0 ≤ h1 ν u :=
  H_nonneg _ _ (Real.sqrt_pos.2 hν) u

theorem h2_nonneg {ν : ℝ} (hν : 0 < ν) (u : ℝ) : 0 ≤ h2 ν u := H_nonneg _ _ hν u

theorem h1_measurable (ν : ℝ) : Measurable (h1 ν) := H_measurable _ _ _
theorem h2_measurable (ν : ℝ) : Measurable (h2 ν) := H_measurable _ _ _

theorem rad_measurable (K η : ℝ) : Measurable (rad K η) := by unfold rad; fun_prop

theorem integral_affine (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    ∫ s, f (c * s + d) = c⁻¹ * ∫ s, f s := by
  rw [Measure.integral_comp_mul_left (fun s => f (s + d)) c, integral_add_right_eq_self f d,
    abs_of_pos (inv_pos.2 hc), smul_eq_mul]

theorem integrable_affine {f : ℝ → ℝ} (hf : Integrable f) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Integrable fun s => f (c * s + d) :=
  (hf.comp_add_right d).comp_mul_left' hc.ne'

theorem dom_nonneg {K ν η : ℝ} (hν : 0 < ν) (z : ℝ × ℝ) : 0 ≤ dom K ν η z := by
  unfold dom
  exact mul_nonneg (by norm_num) (mul_nonneg (add_nonneg (h1_nonneg hν _) (h1_nonneg hν _))
    (add_nonneg (h2_nonneg hν _) (h2_nonneg hν _)))

theorem dom_measurable (K ν η : ℝ) : Measurable (dom K ν η) := by
  unfold dom
  have h1m := h1_measurable ν
  have h2m := h2_measurable ν
  have hr := rad_measurable K η
  fun_prop

theorem dom_inner {K ν η : ℝ} (hν : 0 < ν) (t : ℝ) :
    Integrable (fun s => dom K ν η (t, s)) ∧
    ∫ s, dom K ν η (t, s) = (8 * ((2 * Real.pi)⁻¹ * ∫ r, h1 ν r)) *
      (h2 ν (2 * (2 * Real.pi) ^ 2 * η * t + -ν) + h2 ν (2 * (2 * Real.pi) ^ 2 * η * t + ν)) := by
  have h2π : 0 < 2 * Real.pi := by positivity
  have i1 := integrable_affine (h1_integrable hν) h2π (-rad K η t)
  have i2 := integrable_affine (h1_integrable hν) h2π (rad K η t)
  have e1 := integral_affine (h1 ν) h2π (-rad K η t)
  have e2 := integral_affine (h1 ν) h2π (rad K η t)
  unfold dom
  simp only [sub_eq_add_neg]
  refine ⟨((i1.add i2).mul_const _).const_mul 4, ?_⟩
  rw [integral_const_mul, integral_mul_const, integral_add i1 i2, e1, e2]
  ring

theorem dom_integrable {K ν η : ℝ} (hν : 0 < ν) (hη : 0 < η) : Integrable (dom K ν η) ∧
    ∫ z, dom K ν η z = (16 * ((2 * Real.pi)⁻¹ * ∫ r, h1 ν r) *
      ((2 * (2 * Real.pi) ^ 2)⁻¹ * ∫ r, h2 ν r)) / η := by
  have hc : 0 < 2 * (2 * Real.pi) ^ 2 * η := by positivity
  have i1 := integrable_affine (h2_integrable hν) hc (-ν)
  have i2 := integrable_affine (h2_integrable hν) hc ν
  have e1 := integral_affine (h2 ν) hc (-ν)
  have e2 := integral_affine (h2 ν) hc ν
  have hI : Integrable (dom K ν η) (volume.prod volume) := by
    rw [integrable_prod_iff (dom_measurable K ν η).aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t => (dom_inner hν t).1, ?_⟩
    have : (fun t => ∫ s, ‖dom K ν η (t, s)‖) = fun t =>
        (8 * ((2 * Real.pi)⁻¹ * ∫ r, h1 ν r)) *
          (h2 ν (2 * (2 * Real.pi) ^ 2 * η * t + -ν) +
            h2 ν (2 * (2 * Real.pi) ^ 2 * η * t + ν)) := by
      funext t
      rw [← (dom_inner (K := K) hν t).2]
      exact integral_congr_ae (Eventually.of_forall fun s => Real.norm_of_nonneg (dom_nonneg hν _))
    rw [this]
    exact (i1.add i2).const_mul _
  refine ⟨hI, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod _ hI]
  simp_rw [(dom_inner (K := K) hν _).2]
  rw [integral_const_mul, integral_add i1 i2, e1, e2, mul_inv _ η]
  field_simp
  ring

/-- The bound by the dominating function holds almost everywhere. -/
theorem inv_norm_PP_ae {K ν η : ℝ} (hν : 0 < ν) (hη : 0 < η) :
    ∀ᵐ z : ℝ × ℝ, ‖PP K ν (z.1 + η * I) z.2‖⁻¹ ≤ dom K ν η z := by
  have h2π : 0 < 2 * Real.pi := by positivity
  have hc : 0 < 2 * (2 * Real.pi) ^ 2 * η := by positivity
  have hmeas : Measurable fun z : ℝ × ℝ => ‖PP K ν (z.1 + η * I) z.2‖⁻¹ := by
    unfold PP; fun_prop
  have hset : MeasurableSet {z : ℝ × ℝ | ‖PP K ν (z.1 + η * I) z.2‖⁻¹ ≤ dom K ν η z} :=
    measurableSet_le hmeas (dom_measurable K ν η)
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_mem_iff_ae_ae_mem hset).2 ?_
  have point : ∀ a : ℝ, ∀ᵐ x : ℝ, x ≠ a := fun a => by simp [ae_iff]
  filter_upwards [point (ν / (2 * (2 * Real.pi) ^ 2 * η)),
    point (-ν / (2 * (2 * Real.pi) ^ 2 * η))] with t ht1 ht2
  filter_upwards [point (rad K η t / (2 * Real.pi)), point (-rad K η t / (2 * Real.pi))]
    with s hs1 hs2
  refine inv_norm_PP_le hν ?_ ?_ ?_ ?_
  · intro h; exact hs1 ((eq_div_iff h2π.ne').2 (by linarith))
  · intro h; exact hs2 ((eq_div_iff h2π.ne').2 (by linarith))
  · intro h; exact ht1 ((eq_div_iff hc.ne').2 (by linarith))
  · intro h; exact ht2 ((eq_div_iff hc.ne').2 (by linarith))

theorem integrable_inv_PP {K ν η : ℝ} (hν : 0 < ν) (hη : 0 < η) :
    Integrable fun z : ℝ × ℝ => ‖PP K ν (z.1 + η * I) z.2‖⁻¹ := by
  refine (dom_integrable (K := K) hν hη).1.mono' ?_ ?_
  · exact Measurable.aestronglyMeasurable (by unfold PP; fun_prop)
  · filter_upwards [inv_norm_PP_ae (K := K) hν hη] with z hz
    rwa [Real.norm_of_nonneg (by positivity)]

/-- The constant of the weighted `L¹ → L^∞` estimate, `O(1/η)`. -/
theorem exists_integral_inv_PP_le (K : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η →
      ∫ z : ℝ × ℝ, ‖PP K ν (z.1 + η * I) z.2‖⁻¹ ≤ C / η := by
  refine ⟨16 * ((2 * Real.pi)⁻¹ * ∫ r, h1 ν r) * ((2 * (2 * Real.pi) ^ 2)⁻¹ * ∫ r, h2 ν r),
    ?_, fun η hη => ?_⟩
  · have i1 : 0 ≤ ∫ r, h1 ν r := integral_nonneg (h1_nonneg hν)
    have i2 : 0 ≤ ∫ r, h2 ν r := integral_nonneg (h2_nonneg hν)
    positivity
  · rw [← (dom_integrable (K := K) hν hη).2]
    exact integral_mono_ae (integrable_inv_PP hν hη) (dom_integrable hν hη).1
      (inv_norm_PP_ae hν hη)

end ReyesMath.GC16Tube
