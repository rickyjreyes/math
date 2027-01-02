import MathProofs.GC09Winding
import MathProofs.GC47Cutoff

/-!
# GC09, part 2: free evolution disperses a winding defect; first-order energy does not see it

* `SC t ψ`: the free Schrödinger evolution `e^{itΔ}ψ` of Schwartz data on `ℝ^d`; it solves
  `∂ₜv = iΔv` pointwise (`hasDerivAt_SC`), conserves `∫|Δv|²` and `∫|v|²`, and satisfies the
  dispersive estimate `|e^{itΔ}ψ| ≤ (4π|t|)^{-d/2} ∫|ψ|` (`dispersive`).
* `gc09`: winding forces a positive lower bound for a second-order energy; that energy is conserved by
  the free Schrödinger equation, and yet there are solutions which wind at time `0` and converge to
  the constant state uniformly in space.  For the first-order Ginzburg–Landau energy there is no
  positive lower bound.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform unitInterval
noncomputable section
namespace ReyesMath.GC09
open Sobolev Sobolev.H2

/-! ### Free Schrödinger evolution on Schwartz functions -/

section Flow
variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The multiplier `e^{-it|2πξ|²}`. -/
def ht (t : ℝ) (ξ : Rd) : ℂ := Complex.exp ((-(t * qS ξ) : ℝ) * Complex.I)

theorem hasTemperateGrowth_ht (t : ℝ) : (ht (d := d) t).HasTemperateGrowth := by
  have h := TemperateGrowth.exp_mul_I (TemperateGrowth.const_mul (-t)
    (hasTemperateGrowth_qS (d := d)))
  convert h using 1
  funext ξ
  simp only [ht, neg_mul]

theorem norm_ht (t : ℝ) (ξ : Rd) : ‖ht t ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- Multiplication by `e^{-it|2πξ|²}`. -/
def mulHt (t : ℝ) : SchwartzMap Rd ℂ →L[ℂ] SchwartzMap Rd ℂ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (hasTemperateGrowth_ht t)

theorem mulHt_apply (t : ℝ) (φ : SchwartzMap Rd ℂ) (ξ : Rd) : mulHt t φ ξ = φ ξ * ht t ξ := rfl

/-- The free Schrödinger evolution `e^{itΔ}`. -/
def SC (t : ℝ) : SchwartzMap Rd ℂ →L[ℂ] SchwartzMap Rd ℂ :=
  (SchwartzMap.fourierTransformCLE ℂ (V := Rd) (E := ℂ)).symm.toContinuousLinearMap.comp
    ((mulHt t).comp (SchwartzMap.fourierTransformCLE ℂ (V := Rd) (E := ℂ)).toContinuousLinearMap)

theorem fourier_SC (t : ℝ) (φ : SchwartzMap Rd ℂ) (ξ : Rd) :
    𝓕 (⇑(SC t φ)) ξ = ht t ξ * 𝓕 (⇑φ) ξ := by
  have h0 : SchwartzMap.fourierTransformCLE ℂ (SC t φ) =
      mulHt t (SchwartzMap.fourierTransformCLE ℂ φ) := by
    simp only [SC, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  have h := congrArg (fun f : SchwartzMap Rd ℂ => f ξ) h0
  simp only [SchwartzMap.fourierTransformCLE_apply, mulHt_apply] at h
  rw [h, mul_comm]

theorem SC_zero (φ : SchwartzMap Rd ℂ) : SC 0 φ = φ :=
  schwartz_ext_fourier fun ξ => by rw [fourier_SC, ht]; simp

/-- Inversion formula. -/
theorem inversion (φ : SchwartzMap Rd ℂ) (x : Rd) :
    φ x = ∫ ξ, Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ)) * 𝓕 (⇑φ) ξ := by
  have hFφ : Integrable (𝓕 (⇑φ)) := by rw [← coe_fS]; exact (fS φ).integrable
  have hinv : 𝓕⁻ (𝓕 (⇑φ)) = ⇑φ := Continuous.fourier_inversion φ.continuous φ.integrable hFφ
  conv_lhs => rw [← hinv, Real.fourierIntegralInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  show Complex.exp _ • _ = _
  rw [smul_eq_mul, real_inner_comm]
  congr 2
  push_cast; ring

theorem normSq_toL2_SC (t : ℝ) (φ : SchwartzMap Rd ℂ) : ‖toL2 (SC t φ)‖ ^ 2 = ‖toL2 φ‖ ^ 2 := by
  rw [norm_toL2_sq_fourier, norm_toL2_sq_fourier]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  show ‖𝓕 (⇑(SC t φ)) ξ‖ ^ 2 = _
  rw [fourier_SC, norm_mul, norm_ht, one_mul]

theorem normSq_lapS_SC (t : ℝ) (φ : SchwartzMap Rd ℂ) :
    ‖toL2 (lapS (SC t φ))‖ ^ 2 = ‖toL2 (lapS φ)‖ ^ 2 := by
  rw [normSq_lapS, normSq_lapS]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  show qS ξ ^ 2 * ‖𝓕 (⇑(SC t φ)) ξ‖ ^ 2 = _
  rw [fourier_SC, norm_mul, norm_ht, one_mul]

/-- **The evolution solves `∂ₜv = iΔv`** at every point. -/
theorem hasDerivAt_SC (φ : SchwartzMap Rd ℂ) (x : Rd) (t : ℝ) :
    HasDerivAt (fun t => SC t φ x) (Complex.I * Δ (⇑(SC t φ)) x) t := by
  obtain ⟨e, he⟩ : ∃ e : Rd → ℂ, e = fun ξ =>
    Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ)) * 𝓕 (⇑φ) ξ := ⟨_, rfl⟩
  have hec : Continuous e := by
    have h1 : Continuous (𝓕 (⇑φ)) := by rw [← coe_fS]; exact (fS φ).continuous
    rw [he]; fun_prop
  have hen : ∀ ξ, ‖e ξ‖ = ‖𝓕 (⇑φ) ξ‖ := fun ξ => by
    rw [he]
    show ‖Complex.exp _ * _‖ = _
    have : (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ) : ℂ) =
        ((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h0 : ∀ s, SC s φ x = ∫ ξ, ht s ξ * e ξ := fun s => by
    rw [inversion]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    show _ * 𝓕 (⇑(SC s φ)) ξ = _
    rw [fourier_SC, he]
    ring
  have hqe : Integrable fun ξ => qS ξ * ‖𝓕 (⇑φ) ξ‖ := by
    have h1 : Integrable fun ξ => ‖𝓕 (⇑(lapS φ)) ξ‖ := by
      rw [← coe_fS]; exact (fS (lapS φ)).integrable.norm
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    show ‖𝓕 (⇑(lapS φ)) ξ‖ = _
    rw [fourier_lapS, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (qS_nonneg ξ)]
  have hhc : ∀ s, Continuous (ht (d := d) s) := fun s => (hasTemperateGrowth_ht s).1.continuous
  have hqc : Continuous (qS (d := d)) := by unfold qS; fun_prop
  have hint : Integrable fun ξ => ht t ξ * e ξ := by
    have h1 : Integrable fun ξ => ‖𝓕 (⇑φ) ξ‖ := by rw [← coe_fS]; exact (fS φ).integrable.norm
    refine h1.mono' ((hhc t).mul hec).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_ht, one_mul, hen]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Rd))
    (F := fun s ξ => ht s ξ * e ξ) (F' := fun s ξ => (-(qS ξ : ℂ) * Complex.I) * (ht s ξ * e ξ))
    (x₀ := t) (ε := 1) (bound := fun ξ => qS ξ * ‖𝓕 (⇑φ) ξ‖) one_pos
    (Eventually.of_forall fun s => ((hhc s).mul hec).aestronglyMeasurable) hint
    (((Complex.continuous_ofReal.comp hqc).neg.mul continuous_const).mul
      ((hhc t).mul hec)).aestronglyMeasurable
    (Eventually.of_forall fun ξ s _ => by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_ht, one_mul, hen, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (qS_nonneg ξ)])
    hqe
    (Eventually.of_forall fun ξ s _ => by
      have h1 : HasDerivAt (fun s : ℝ => ((-(s * qS ξ) : ℝ) : ℂ) * Complex.I)
          (-(qS ξ : ℂ) * Complex.I) s := by
        have h2 : HasDerivAt (fun s : ℝ => -(s * qS ξ)) (-(1 * qS ξ)) s :=
          ((hasDerivAt_id s).mul_const _).neg
        have h3 := h2.ofReal_comp.mul_const Complex.I
        convert h3 using 1
        push_cast; ring
      have h4 := h1.cexp.mul_const (e ξ)
      refine h4.congr_deriv ?_
      show _ = (-(qS ξ : ℂ) * Complex.I) * (Complex.exp _ * e ξ)
      ring)
  have h5 : Complex.I * Δ (⇑(SC t φ)) x = ∫ ξ, (-(qS ξ : ℂ) * Complex.I) * (ht t ξ * e ξ) := by
    rw [← lapS_apply, inversion, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    show Complex.I * (_ * 𝓕 (⇑(lapS (SC t φ))) ξ) = _
    rw [fourier_lapS, fourier_SC, he]
    ring
  rw [h5]
  exact hd.2.congr_of_eventuallyEq (Eventually.of_forall h0)

/-- **Dispersive estimate**: `|e^{itΔ}ψ(x)| ≤ (4π|t|)^{-d/2} ∫|ψ|`. -/
theorem dispersive (ψ : SchwartzMap Rd ℂ) {t : ℝ} (ht0 : t ≠ 0) (x : Rd) :
    ‖SC t ψ x‖ ≤ (1 / (4 * Real.pi * |t|)) ^ ((d : ℝ) / 2) * ∫ y, ‖ψ y‖ := by
  have hpi := Real.pi_pos
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℂ, b = fun n : ℕ =>
    ((2 * Real.pi) ^ 2 : ℝ) * (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hbre : ∀ n, 0 < (b n).re := fun n => by
    rw [hb]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero]
    positivity
  have hbn : ∀ n, (2 * Real.pi) ^ 2 * |t| ≤ ‖b n‖ := fun n => by
    rw [hb]
    show _ ≤ ‖_ * _‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    simp
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Rd → ℂ, g = fun n ξ =>
    Complex.exp (-b n * ‖ξ‖ ^ 2 + (2 * Real.pi * Complex.I) * (inner ℝ x ξ : ℝ)) := ⟨_, rfl⟩
  have hgi : ∀ n, Integrable (g n) := fun n => by
    rw [hg]
    exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (hbre n) _ x
  -- the transform of `g n`
  have hFg : ∀ n y, ‖𝓕 (g n) y‖ ≤ (1 / (4 * Real.pi * |t|)) ^ ((d : ℝ) / 2) := by
    intro n y
    have h1 : 𝓕 (g n) y = ∫ v : Rd, Complex.exp (-b n * ‖v‖ ^ 2 +
        (2 * Real.pi * Complex.I) * (inner ℝ (x - y) v : ℝ)) := by
      rw [Real.fourierIntegral_eq']
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      show Complex.exp _ • g n v = _
      rw [hg, smul_eq_mul, ← Complex.exp_add]
      congr 1
      rw [inner_sub_left, real_inner_comm v y]
      push_cast; ring
    rw [h1, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (hbre n), norm_mul]
    have h2 : ((Module.finrank ℝ Rd : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) := by
      rw [finrank_euclideanSpace_fin]; push_cast; ring
    rw [h2, Complex.norm_cpow_real]
    have hb0 : 0 < ‖b n‖ := lt_of_lt_of_le (by positivity) (hbn n)
    have h3 : ‖(Real.pi : ℂ) / b n‖ ≤ 1 / (4 * Real.pi * |t|) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpi.le, div_le_div_iff₀ hb0 (by positivity)]
      have := hbn n
      nlinarith
    have h4 : ‖Complex.exp ((2 * Real.pi * Complex.I) ^ 2 * ‖x - y‖ ^ 2 / (4 * b n))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have h5 : ((2 * Real.pi * Complex.I) ^ 2 * ‖x - y‖ ^ 2 / (4 * b n) : ℂ) =
          ((-(Real.pi ^ 2 * ‖x - y‖ ^ 2) : ℝ) : ℂ) * (b n)⁻¹ := by
        have : b n ≠ 0 := norm_pos_iff.1 hb0
        push_cast
        field_simp
        linear_combination (4 * (‖x - y‖ : ℂ) ^ 2) * Complex.I_sq
      rw [h5, Complex.re_ofReal_mul, Complex.inv_re]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (Real.pi * ‖x - y‖)])
        (div_nonneg (hbre n).le (Complex.normSq_nonneg _))
    calc _ ≤ (1 / (4 * Real.pi * |t|)) ^ ((d : ℝ) / 2) * 1 :=
          mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) h3 (by positivity)) h4 (norm_nonneg _)
            (by positivity)
      _ = _ := mul_one _
  -- the regularized integrals are bounded
  have hbound : ∀ n, ‖∫ ξ, 𝓕 (⇑ψ) ξ * g n ξ‖ ≤
      (1 / (4 * Real.pi * |t|)) ^ ((d : ℝ) / 2) * ∫ y, ‖ψ y‖ := by
    intro n
    have h1 : ∫ ξ, 𝓕 (⇑ψ) ξ * g n ξ = ∫ y, ψ y * 𝓕 (g n) y := by
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Rd)
        (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner ψ.integrable (hgi n)
      simp only [smul_eq_mul] at h
      rw [show (innerₗ Rd).flip = innerₗ Rd from by ext; simp [real_inner_comm]] at h
      exact h
    rw [h1, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (ψ.integrable.norm.const_mul _) (Eventually.of_forall fun y => ?_)
    show ‖ψ y * 𝓕 (g n) y‖ ≤ _ * ‖ψ y‖
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hFg n y) (norm_nonneg _)
  -- and converge to the evolution
  have hlim : Tendsto (fun n => ∫ ξ, 𝓕 (⇑ψ) ξ * g n ξ) atTop (𝓝 (SC t ψ x)) := by
    rw [inversion]
    have hψc : Continuous (𝓕 (⇑ψ)) := by rw [← coe_fS]; exact (fS ψ).continuous
    refine tendsto_integral_of_dominated_convergence (fun ξ => ‖𝓕 (⇑ψ) ξ‖) (fun n => ?_) ?_
      (fun n => ?_) ?_
    · exact (hψc.aestronglyMeasurable).mul (hgi n).1
    · rw [← coe_fS]; exact (fS ψ).integrable.norm
    · refine Eventually.of_forall fun ξ => ?_
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [hg]
      show ‖Complex.exp _‖ ≤ 1
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have h1 : (-b n * ‖ξ‖ ^ 2 + (2 * Real.pi * Complex.I) * (inner ℝ x ξ : ℝ) : ℂ).re =
          -((b n).re * ‖ξ‖ ^ 2) := by
        have h2 : (-b n * ‖ξ‖ ^ 2 + (2 * Real.pi * Complex.I) * (inner ℝ x ξ : ℝ) : ℂ) =
            ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (-b n) + ((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h2, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.I_re,
          Complex.neg_re]
        ring
      rw [h1]
      have := mul_nonneg (hbre n).le (sq_nonneg ‖ξ‖)
      linarith
    · refine Eventually.of_forall fun ξ => ?_
      have h1 : Tendsto (fun n => g n ξ) atTop
          (𝓝 (Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ)) * ht t ξ)) := by
        have h2 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
          have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
          rw [Complex.ofReal_zero] at this
          exact this
        have h3 : Tendsto b atTop (𝓝 (((2 * Real.pi) ^ 2 : ℝ) * (0 + (t : ℂ) * Complex.I))) := by
          rw [hb]; exact (h2.add_const _).const_mul _
        have h4 := ((h3.neg.mul_const ((‖ξ‖ : ℂ) ^ 2)).add_const
          ((2 * Real.pi * Complex.I) * (inner ℝ x ξ : ℝ))).cexp
        rw [hg]
        convert h4 using 2
        rw [ht, ← Complex.exp_add]
        congr 1
        rw [qS]
        push_cast; ring
      have h5 := h1.const_mul (𝓕 (⇑ψ) ξ)
      convert h5 using 2
      rw [fourier_SC]; ring
  exact le_of_tendsto hlim.norm (Eventually.of_forall hbound)

end Flow

end ReyesMath.GC09
