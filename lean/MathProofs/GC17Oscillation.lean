import Mathlib

/-!
# GC17: decay of the circular oscillatory integral

`‖∫_{-π}^{π} exp(i(a cos θ + b sin θ)) dθ‖² ≤ C / (1 + √(a² + b²))`, the elementary van der Corput
bound for the Bessel function `J₀`.
-/

open MeasureTheory Set Filter Topology intervalIntegral
open scoped Real
namespace ReyesMath.GC17Osc

noncomputable def ph (s θ : ℝ) : ℂ := Complex.exp (((s * Real.cos θ : ℝ) : ℂ) * Complex.I)

theorem norm_ph (s θ : ℝ) : ‖ph s θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_ph (s : ℝ) : Continuous (ph s) := by unfold ph; fun_prop

theorem hasDerivAt_ph (s θ : ℝ) :
    HasDerivAt (ph s) (ph s θ * (((-(s * Real.sin θ) : ℝ) : ℂ) * Complex.I)) θ := by
  have h1 : HasDerivAt (fun t : ℝ => ((s * Real.cos t : ℝ) : ℂ)) ((-(s * Real.sin θ) : ℝ) : ℂ) θ := by
    have h := ((Real.hasDerivAt_cos θ).const_mul s).ofReal_comp
    convert h using 2
    ring
  exact (h1.mul_const Complex.I).cexp

/-- Integration by parts away from the stationary point. -/
theorem norm_integral_away {s ε : ℝ} (hs : 0 < |s|) (hε : 0 < ε) (hε2 : ε ≤ π / 2) :
    ‖∫ θ in ε..(π / 2), ph s θ‖ ≤ π / (|s| * ε) := by
  have hpos : ∀ θ ∈ uIcc ε (π / 2), 0 < Real.sin θ := by
    intro θ hθ
    rw [uIcc_of_le hε2] at hθ
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hsinε : 2 / π * ε ≤ Real.sin ε := Real.mul_le_sin hε.le hε2
  have hsin0 : 0 < Real.sin ε := hpos ε left_mem_uIcc
  -- the real primitive
  have hr : ∀ θ ∈ uIcc ε (π / 2), HasDerivAt (fun t => -(Real.sin t)⁻¹)
      (Real.cos θ / Real.sin θ ^ 2) θ := by
    intro θ hθ
    have h := ((Real.hasDerivAt_sin θ).inv (hpos θ hθ).ne').neg
    convert h using 1
    ring
  have hrc : ContinuousOn (fun θ => Real.cos θ / Real.sin θ ^ 2) (uIcc ε (π / 2)) :=
    Real.continuous_cos.continuousOn.div (Real.continuous_sin.pow 2).continuousOn
      fun θ hθ => pow_ne_zero 2 (hpos θ hθ).ne'
  have hint : ∫ θ in ε..(π / 2), Real.cos θ / Real.sin θ ^ 2 = (Real.sin ε)⁻¹ - 1 := by
    rw [integral_eq_sub_of_hasDerivAt hr hrc.intervalIntegrable]
    simp only [Real.sin_pi_div_two, inv_one]
    ring
  -- the complex primitive
  have hc : ∀ θ ∈ uIcc ε (π / 2), HasDerivAt (fun t => ph s t * (((Real.sin t)⁻¹ : ℝ) : ℂ))
      (-((s : ℂ) * Complex.I) * ph s θ - ph s θ * ((Real.cos θ / Real.sin θ ^ 2 : ℝ) : ℂ)) θ := by
    intro θ hθ
    have h0 : HasDerivAt (fun t => (Real.sin t)⁻¹) (-(Real.cos θ / Real.sin θ ^ 2)) θ := by
      have h := (Real.hasDerivAt_sin θ).inv (hpos θ hθ).ne'
      convert h using 1
      ring
    have h1 : HasDerivAt (fun t : ℝ => (((Real.sin t)⁻¹ : ℝ) : ℂ))
        ((-(Real.cos θ / Real.sin θ ^ 2) : ℝ) : ℂ) θ := h0.ofReal_comp
    have h := (hasDerivAt_ph s θ).mul h1
    have hne : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast (hpos θ hθ).ne'
    have hval : -((s : ℂ) * Complex.I) * ph s θ - ph s θ * ((Real.cos θ / Real.sin θ ^ 2 : ℝ) : ℂ) =
        ph s θ * (((-(s * Real.sin θ) : ℝ) : ℂ) * Complex.I) * (((Real.sin θ)⁻¹ : ℝ) : ℂ) +
          ph s θ * ((-(Real.cos θ / Real.sin θ ^ 2) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv]
      have h3 : (Real.sin θ : ℂ) * (Real.sin θ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hne
      linear_combination (ph s θ * s * Complex.I) * h3
    rw [hval]
    exact h
  have hphI : IntervalIntegrable (fun θ => -((s : ℂ) * Complex.I) * ph s θ) volume ε (π / 2) :=
    (continuous_const.mul (continuous_ph s)).intervalIntegrable _ _
  have hqc : ContinuousOn (fun θ => ph s θ * ((Real.cos θ / Real.sin θ ^ 2 : ℝ) : ℂ))
      (uIcc ε (π / 2)) :=
    (continuous_ph s).continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hrc)
  have hqI : IntervalIntegrable (fun θ => ph s θ * ((Real.cos θ / Real.sin θ ^ 2 : ℝ) : ℂ))
      volume ε (π / 2) := hqc.intervalIntegrable
  have hftc := integral_eq_sub_of_hasDerivAt hc (hphI.sub hqI)
  rw [intervalIntegral.integral_sub hphI hqI, intervalIntegral.integral_const_mul] at hftc
  have hq : ‖∫ θ in ε..(π / 2), ph s θ * ((Real.cos θ / Real.sin θ ^ 2 : ℝ) : ℂ)‖ ≤
      (Real.sin ε)⁻¹ - 1 := by
    rw [← hint]
    refine intervalIntegral.norm_integral_le_of_norm_le hε2 (Eventually.of_forall fun θ hθ => ?_)
      hrc.intervalIntegrable
    rw [norm_mul, norm_ph, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    positivity
  have hkey : ‖(s : ℂ) * Complex.I * ∫ θ in ε..(π / 2), ph s θ‖ ≤ 2 * (Real.sin ε)⁻¹ := by
    have h1 : (s : ℂ) * Complex.I * ∫ θ in ε..(π / 2), ph s θ =
        -(ph s (π / 2) * (((Real.sin (π / 2))⁻¹ : ℝ) : ℂ)) + ph s ε * (((Real.sin ε)⁻¹ : ℝ) : ℂ) -
          ∫ θ in ε..(π / 2), ph s θ * ((Real.cos θ / Real.sin θ ^ 2 : ℝ) : ℂ) := by
      linear_combination -hftc
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    have h2 : ‖-(ph s (π / 2) * (((Real.sin (π / 2))⁻¹ : ℝ) : ℂ)) +
        ph s ε * (((Real.sin ε)⁻¹ : ℝ) : ℂ)‖ ≤ 1 + (Real.sin ε)⁻¹ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_mul, norm_mul, norm_ph, norm_ph, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsin0)]
      simp
    linarith
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hkey
  have h3 : (Real.sin ε)⁻¹ ≤ π / (2 * ε) := by
    rw [inv_le_comm₀ hsin0 (by positivity)]
    calc (π / (2 * ε))⁻¹ = 2 / π * ε := by rw [inv_div]; ring
      _ ≤ _ := hsinε
  rw [le_div_iff₀ (by positivity)]
  have h4 : |s| * ‖∫ θ in ε..(π / 2), ph s θ‖ ≤ π / ε := by
    refine hkey.trans ?_
    calc 2 * (Real.sin ε)⁻¹ ≤ 2 * (π / (2 * ε)) := by linarith
      _ = π / ε := by field_simp
  rw [le_div_iff₀ hε] at h4
  linarith

theorem norm_integral_quarter {s : ℝ} (hs : 1 ≤ |s|) :
    ‖∫ θ in (0 : ℝ)..(π / 2), ph s θ‖ ≤ 5 / Real.sqrt |s| := by
  have hs0 : 0 < |s| := by linarith
  have hr : 0 < Real.sqrt |s| := Real.sqrt_pos.2 hs0
  have hr1 : 1 ≤ Real.sqrt |s| := Real.one_le_sqrt.2 hs
  have hsq : Real.sqrt |s| * Real.sqrt |s| = |s| := Real.mul_self_sqrt hs0.le
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / Real.sqrt |s| := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hr]; exact hr1
  have hε2 : ε ≤ π / 2 := by linarith [Real.pi_gt_three]
  rw [← integral_add_adjacent_intervals ((continuous_ph s).intervalIntegrable 0 ε)
    ((continuous_ph s).intervalIntegrable ε (π / 2))]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖∫ θ in (0 : ℝ)..ε, ph s θ‖ ≤ 1 * |ε - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => (norm_ph s θ).le
  rw [sub_zero, abs_of_pos hε0, one_mul] at h1
  have h2 := norm_integral_away hs0 hε0 hε2
  have h3 : π / (|s| * ε) = π / Real.sqrt |s| := by
    rw [hε, ← hsq]
    field_simp
    rw [Real.sqrt_sq (Real.sqrt_nonneg _)] <;> skip
  rw [h3] at h2
  have h4 : ε + π / Real.sqrt |s| ≤ 5 / Real.sqrt |s| := by
    rw [hε, ← add_div]
    gcongr
    linarith [Real.pi_lt_four]
  linarith

theorem integral_period_eq (s : ℝ) : ∫ θ in (-π)..π, ph s θ =
    2 * ((∫ θ in (0 : ℝ)..(π / 2), ph s θ) + ∫ θ in (0 : ℝ)..(π / 2), ph (-s) θ) := by
  have hI : ∀ a b, IntervalIntegrable (ph s) volume a b := (continuous_ph s).intervalIntegrable
  have h1 : ∫ θ in (-π)..0, ph s θ = ∫ θ in (0 : ℝ)..π, ph s θ := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := π) (ph s)
    rw [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [ph]
  have h2 : ∫ θ in (π / 2)..π, ph s θ = ∫ θ in (0 : ℝ)..(π / 2), ph (-s) θ := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2) (ph s) π
    rw [sub_zero, show π - π / 2 = π / 2 by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [ph]
  rw [← integral_add_adjacent_intervals (hI (-π) 0) (hI 0 π), h1,
    ← integral_add_adjacent_intervals (hI 0 (π / 2)) (hI (π / 2) π), h2]
  ring

theorem norm_integral_period_le (s : ℝ) : ‖∫ θ in (-π)..π, ph s θ‖ ≤ 2 * π := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π) (f := ph s)
    (C := 1) fun θ _ => (norm_ph s θ).le
  rw [sub_neg_eq_add, one_mul, abs_of_pos (by linarith [Real.pi_pos])] at h
  linarith

/-- The squared decay bound. -/
theorem norm_integral_period_sq_le {s : ℝ} (hs : 0 ≤ s) :
    ‖∫ θ in (-π)..π, ph s θ‖ ^ 2 ≤ 800 / (1 + s) := by
  rw [le_div_iff₀ (by linarith)]
  by_cases h1 : s ≤ 1
  · have h := norm_integral_period_le s
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have h3 : (2 * π) ^ 2 ≤ 64 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    nlinarith [sq_nonneg ‖∫ θ in (-π)..π, ph s θ‖]
  · push_neg at h1
    have h2 : ‖∫ θ in (-π)..π, ph s θ‖ ≤ 20 / Real.sqrt s := by
      rw [integral_period_eq, norm_mul, Complex.norm_ofNat]
      have a := norm_integral_quarter (s := s) (by rw [abs_of_pos] <;> linarith)
      have b := norm_integral_quarter (s := -s) (by rw [abs_neg, abs_of_pos] <;> linarith)
      rw [abs_neg] at b
      rw [abs_of_pos (by linarith)] at a b
      have c := norm_add_le (∫ θ in (0 : ℝ)..(π / 2), ph s θ) (∫ θ in (0 : ℝ)..(π / 2), ph (-s) θ)
      have d : 20 / Real.sqrt s = 2 * (5 / Real.sqrt s + 5 / Real.sqrt s) := by ring
      rw [d]
      gcongr
      linarith
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [div_pow, Real.sq_sqrt hs, le_div_iff₀ (by linarith)] at h3
    nlinarith [sq_nonneg ‖∫ θ in (-π)..π, ph s θ‖]

/-- **Decay of the circular oscillatory integral.** -/
theorem circle_integral_sq_le (a b : ℝ) :
    ‖∫ θ in (-π)..π, Complex.exp (((a * Real.cos θ + b * Real.sin θ : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      800 / (1 + Real.sqrt (a ^ 2 + b ^ 2)) := by
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Complex.arg (⟨a, b⟩ : ℂ) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (a ^ 2 + b ^ 2) := ⟨_, rfl⟩
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = s := by rw [hs, Complex.norm_eq_sqrt_sq_add_sq]
  have ha : a = s * Real.cos φ := by
    have := Complex.norm_mul_cos_arg (⟨a, b⟩ : ℂ); rw [hn, ← hφ] at this; exact this.symm
  have hb : b = s * Real.sin φ := by
    have := Complex.norm_mul_sin_arg (⟨a, b⟩ : ℂ); rw [hn, ← hφ] at this; exact this.symm
  have h1 : ∀ θ : ℝ, Complex.exp (((a * Real.cos θ + b * Real.sin θ : ℝ) : ℂ) * Complex.I) =
      ph s (θ - φ) := by
    intro θ
    rw [ph, Real.cos_sub, ha, hb]
    congr 3
    ring
  have hper : Function.Periodic (ph s) (2 * π) := fun θ => by simp [ph]
  have h2 : ∫ θ in (-π)..π, ph s (θ - φ) = ∫ θ in (-π)..π, ph s θ := by
    rw [intervalIntegral.integral_comp_sub_right (ph s) φ]
    have h := hper.intervalIntegral_add_eq (-π - φ) (-π)
    rw [show -π - φ + 2 * π = π - φ by ring, show -π + 2 * π = π by ring] at h
    exact h
  simp_rw [h1]
  rw [h2, ← hs]
  exact norm_integral_period_sq_le (hs ▸ Real.sqrt_nonneg _)

end ReyesMath.GC17Osc
