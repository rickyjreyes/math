import MathProofs.GC03Loss
import MathProofs.GC03Homog

/-!
# The Bessel potential

`Bes hσ : L² → H^σ`, `w ↦ (1+|ξ|²)^{-σ/2} ŵ`, is the isometric parametrization of `H^σ` by `L²`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

theorem bes_meas (σ : ℝ) : AEStronglyMeasurable
    (fun ξ : Rd => (((1 + ‖ξ‖ ^ 2) ^ (-(σ / 2)) : ℝ) : ℂ)) volume :=
  (Complex.continuous_ofReal.comp
    (Continuous.rpow_const (by fun_prop) fun ξ => Or.inl (by positivity))).aestronglyMeasurable

theorem bes_le {σ : ℝ} (hσ : 0 ≤ σ) (ξ : Rd) : ‖(((1 + ‖ξ‖ ^ 2) ^ (-(σ / 2)) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖ξ‖]) (by linarith)

/-- The Bessel potential of order `σ`. -/
def Bes {σ : ℝ} (hσ : 0 ≤ σ) (w : L2 d) : L2 d :=
  fourierL2.symm (mulL2 _ (bes_meas σ) (bes_le hσ) (fourierL2 w))

theorem fourier_Bes {σ : ℝ} (hσ : 0 ≤ σ) (w : L2 d) : (fourierL2 (Bes hσ w) : Rd → ℂ) =ᵐ[volume]
    fun ξ => (((1 + ‖ξ‖ ^ 2) ^ (-(σ / 2)) : ℝ) : ℂ) * fourierL2 w ξ := by
  rw [Bes, LinearIsometryEquiv.apply_symm_apply]
  exact coeFn_mulL2 (bes_meas σ) (bes_le hσ) (fourierL2 w)

theorem Bes_add {σ : ℝ} (hσ : 0 ≤ σ) (v w : L2 d) : Bes hσ (v + w) = Bes hσ v + Bes hσ w := by
  rw [Bes, Bes, Bes, map_add, map_add, map_add]

theorem Bes_sub {σ : ℝ} (hσ : 0 ≤ σ) (v w : L2 d) : Bes hσ (v - w) = Bes hσ v - Bes hσ w := by
  rw [Bes, Bes, Bes, map_sub, map_sub, map_sub]

theorem norm_Bes_le {σ : ℝ} (hσ : 0 ≤ σ) (w : L2 d) : ‖Bes hσ w‖ ≤ ‖w‖ := by
  rw [← fourierL2.norm_map (Bes hσ w), ← fourierL2.norm_map w]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [fourier_Bes hσ w] with ξ h
  rw [h, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (bes_le hσ ξ)

theorem weight_sq (σ : ℝ) (ξ : Rd) : (1 + ‖ξ‖ ^ 2) ^ σ * ((1 + ‖ξ‖ ^ 2) ^ (-(σ / 2))) ^ 2 = 1 := by
  have h : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (-(σ / 2))), ← Real.rpow_mul h.le, ← Real.rpow_add h]
  rw [show σ + -(σ / 2) * ((2 : ℕ) : ℝ) = 0 by push_cast; ring, Real.rpow_zero]

/-- The Bessel potential is an isometry of `L²` onto `H^σ`. -/
theorem Hs_Bes {σ : ℝ} (hσ : 0 ≤ σ) (w : L2 d) : Hs σ (Bes hσ w) = ENNReal.ofReal (‖w‖ ^ 2) := by
  rw [← fourierL2.norm_map w, SpectralConc.norm_sq_L2, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_L2 _)
    (Eventually.of_forall fun ξ => sq_nonneg _), Hs]
  refine lintegral_congr_ae ?_
  filter_upwards [fourier_Bes hσ w] with ξ h
  rw [h, norm_mul, mul_pow, ← mul_assoc, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    weight_sq, one_mul]

theorem Hs_integrable {σ : ℝ} {f : L2 d} (h : Hs σ f < ⊤) :
    Integrable fun ξ => (1 + ‖ξ‖ ^ 2) ^ σ * ‖fourierL2 f ξ‖ ^ 2 := by
  refine ⟨((Continuous.rpow_const (by fun_prop) fun ξ => Or.inl (by positivity)).aestronglyMeasurable).mul
    ((Lp.aestronglyMeasurable _).norm.pow 2), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ξ => by
    simp only [Pi.zero_apply]; positivity)]
  exact h

theorem Hs_integral_le {σ m : ℝ} (hm : 0 ≤ m) {f : L2 d} (h : Hs σ f ≤ ENNReal.ofReal m) :
    ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ σ * ‖fourierL2 f ξ‖ ^ 2 ≤ m := by
  have h1 := Hs_integrable (h.trans_lt ENNReal.ofReal_lt_top)
  have h0 : 0 ≤ᵐ[volume] fun ξ => (1 + ‖ξ‖ ^ 2) ^ σ * ‖fourierL2 f ξ‖ ^ 2 :=
    Eventually.of_forall fun ξ => by simp only [Pi.zero_apply]; positivity
  rw [Hs, ← ofReal_integral_eq_lintegral_ofReal h1 h0] at h
  exact (ENNReal.ofReal_le_ofReal_iff hm).1 h

theorem Bes_surj {σ : ℝ} (hσ : 0 ≤ σ) {f : L2 d} (h : Hs σ f < ⊤) : ∃ w : L2 d, Bes hσ w = f := by
  have h1 := Hs_integrable h
  have h2 : AEStronglyMeasurable (fun ξ : Rd => (((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ) * fourierL2 f ξ) volume :=
    (Complex.continuous_ofReal.comp (Continuous.rpow_const (by fun_prop)
      fun ξ => Or.inl (by positivity))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have h3 : MemLp (fun ξ : Rd => (((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ) * fourierL2 f ξ) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm h2]
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    have h : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    simp only
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast
      ((1 + ‖ξ‖ ^ 2) ^ (σ / 2)), ← Real.rpow_mul h.le]
    congr 2; push_cast; ring
  refine ⟨fourierL2.symm (h3.toLp _), ?_⟩
  apply fourierL2.injective
  apply Lp.ext
  filter_upwards [fourier_Bes hσ (fourierL2.symm (h3.toLp _)), h3.coeFn_toLp] with ξ a1 a2
  rw [a1, LinearIsometryEquiv.apply_symm_apply, a2, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add
    (by positivity), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Functions with bounded Bessel potential are dense. -/
theorem bes_bounded_dense {σ : ℝ} (hσ : 0 ≤ σ) (w : L2 d) {e : ℝ} (he : 0 < e) :
    ∃ (w' : L2 d) (B : ℝ), 0 ≤ B ∧ ‖w' - w‖ < e ∧ ∀ᵐ x ∂(volume : Measure Rd), ‖Bes hσ w' x‖ ≤ B := by
  have h1 : Tendsto (fun n : ℕ => ∫ ξ in (Metric.ball (0 : Rd) n)ᶜ, ‖fourierL2 w ξ‖ ^ 2) atTop
      (𝓝 (∫ ξ in ⋂ n : ℕ, (Metric.ball (0 : Rd) n)ᶜ, ‖fourierL2 w ξ‖ ^ 2)) :=
    tendsto_setIntegral_of_antitone (fun n => measurableSet_ball.compl)
      (fun m n hmn => compl_subset_compl.2 (Metric.ball_subset_ball (by exact_mod_cast hmn)))
      ⟨0, (integrable_norm_sq_L2 _).integrableOn⟩
  have h2 : ⋂ n : ℕ, (Metric.ball (0 : Rd) n)ᶜ = ∅ := by
    rw [← compl_iUnion, Metric.iUnion_ball_nat, compl_univ]
  rw [h2, setIntegral_empty] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (show 0 < e ^ 2 by positivity))).exists
  have hB : MeasurableSet (Metric.ball (0 : Rd) n) := measurableSet_ball
  rw [← norm_sub_cutF_sq hB w] at hn
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h3 : IntegrableOn (fourierL2 (Bes hσ w) : Rd → ℂ) (Metric.ball (0 : Rd) n) :=
    ((Lp.memLp (fourierL2 (Bes hσ w))).restrict _).integrable one_le_two
  have h4 : Bes hσ (cutF hB w) = cutF hB (Bes hσ w) := by
    apply fourierL2.injective
    apply Lp.ext
    have a3 := cutF_coe hB (Bes hσ w)
    have a4 := cutF_coe hB w
    have a5 := fourier_Bes hσ (cutF hB w)
    rw [cutF, LinearIsometryEquiv.apply_symm_apply] at a5
    rw [cutF, cutF, LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [a3, a4, a5, fourier_Bes hσ w] with ξ b1 b2 b3 b4
    rw [b1, b3, b2]
    by_cases h : ξ ∈ Metric.ball (0 : Rd) n
    · rw [indicator_of_mem h, indicator_of_mem h, b4]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  refine ⟨cutF hB w, _, integral_nonneg fun ξ => norm_nonneg _, ?_, h4 ▸ ae_cutF_le _ _ h3⟩
  rw [norm_sub_rev]
  exact lt_of_pow_lt_pow_left₀ 2 he.le hn

end ReyesMath.GC03
