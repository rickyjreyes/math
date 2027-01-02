import MathProofs.GC03Homog
import MathProofs.GC03Sobolev

/-!
# Local `L^q` bounds from a homogeneous Sobolev bound
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

theorem add_rpow_le' {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have h1 : 0 ≤ a ^ q := by positivity
  have h2 : 0 ≤ b ^ q := by positivity
  have h3 : (0 : ℝ) ≤ 2 ^ q := by positivity
  rcases le_total a b with h | h
  · calc (a + b) ^ q ≤ (2 * b) ^ q := Real.rpow_le_rpow (by positivity) (by linarith) hq
      _ = 2 ^ q * b ^ q := Real.mul_rpow two_pos.le hb
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h3
  · calc (a + b) ^ q ≤ (2 * a) ^ q := Real.rpow_le_rpow (by positivity) (by linarith) hq
      _ = 2 ^ q * a ^ q := Real.mul_rpow two_pos.le ha
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h3

/-- **Local `L^q` bounds**, uniform on bounded sets of the homogeneous space `Ḣ^k`. -/
theorem hom_local_power [NeZero d] {k : ℝ} (hk : 1 ≤ k) (hkd : 2 * k < d) {q : ℝ} (hq2 : 2 < q)
    (hq : ((d : ℝ) - 2 * k) * (q - 2) ≤ 4 * k) {M : ℝ} (hM : 0 ≤ M) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : L2 d, Hom k M f →
      IntegrableOn (fun x => ‖f x‖ ^ q) (Metric.ball (0 : Rd) R) ∧
        ∫ x in Metric.ball (0 : Rd) R, ‖f x‖ ^ q ≤ K := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h2kM : 0 ≤ 2 ^ k * M := by positivity
  obtain ⟨G, hG0, hG⟩ := sobolev_real (d := d) (show 0 < k by linarith) (s := q - 1) (by linarith)
    (by rw [show q - 1 - 1 = q - 2 by ring]; exact hq) h2kM
  obtain ⟨B, hB⟩ : ∃ B, B = (lowc d 0 k + M) / 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; have := lowc_nonneg (d := d) 0 k; positivity
  refine ⟨2 ^ q * (B ^ q * volume.real (Metric.ball (0 : Rd) R) + G), by positivity, fun f hf => ?_⟩
  have hS : MeasurableSet {ξ : Rd | freq ξ ≤ 1} := (isClosed_le continuous_freq continuous_const).measurableSet
  obtain ⟨i1, b1⟩ := low_part (d := d) (k := 0) (by linarith) hf
  rw [← hB] at b1
  have e0 : (fun ξ : Rd => if freq ξ ≤ 1 then freq ξ ^ (0 : ℝ) * ‖fourierL2 f ξ‖ else 0) =
      {ξ : Rd | freq ξ ≤ 1}.indicator fun ξ => ‖fourierL2 f ξ‖ := by
    funext ξ; simp only [indicator, mem_setOf_eq, Real.rpow_zero, one_mul]
  rw [e0] at i1 b1
  have i2 : IntegrableOn (fourierL2 f : Rd → ℂ) {ξ : Rd | freq ξ ≤ 1} :=
    (integrable_norm_iff (Lp.aestronglyMeasurable _).restrict).1 ((integrable_indicator_iff hS).1 i1)
  have hlow := ae_cutF_le hS f i2
  rw [← integral_indicator hS] at hlow
  obtain ⟨h, hh⟩ : ∃ h, h = f - cutF hS f := ⟨_, rfl⟩
  have hhF : (fourierL2 h : Rd → ℂ) =ᵐ[volume] {ξ : Rd | freq ξ ≤ 1}ᶜ.indicator (fourierL2 f : Rd → ℂ) := by
    rw [hh, map_sub]
    have a1 := cutF_coe hS f
    have a2 : fourierL2 (cutF hS f) = mulL2 _ (measurable_indOne hS) (norm_indOne_le _) (fourierL2 f) := by
      rw [cutF, LinearIsometryEquiv.apply_symm_apply]
    rw [a2]
    filter_upwards [a1, Lp.coeFn_sub (fourierL2 f)
      (mulL2 _ (measurable_indOne hS) (norm_indOne_le _) (fourierL2 f))] with ξ b1 b2
    rw [b2, Pi.sub_apply, b1]
    by_cases hξ : ξ ∈ {ξ : Rd | freq ξ ≤ 1} <;> simp [hξ]
  have hHs : Hs k h ≤ ENNReal.ofReal (2 ^ k * M) := by
    have i3 := hf.int.const_mul (2 ^ k)
    have h1 : Hs k h ≤ ∫⁻ ξ, ENNReal.ofReal (2 ^ k * (freq ξ ^ (2 * k) * ‖fourierL2 f ξ‖ ^ 2)) := by
      rw [Hs]
      refine lintegral_mono_ae ?_
      filter_upwards [hhF] with ξ hξ
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hξ]
      have h0 := freq_nonneg ξ
      by_cases h1 : ξ ∈ {ξ : Rd | freq ξ ≤ 1}ᶜ
      · rw [indicator_of_mem h1, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h2 : 1 < freq ξ := not_le.1 h1
        have h3 : ‖ξ‖ ≤ freq ξ := by
          rw [freq]; nlinarith [norm_nonneg ξ, Real.pi_gt_three]
        have h4 : (freq ξ) ^ (2 * k) = (freq ξ ^ 2) ^ k := by
          rw [Real.rpow_mul h0, Real.rpow_two]
        rw [h4, ← Real.mul_rpow (by norm_num) (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
        nlinarith [pow_le_pow_left₀ (norm_nonneg ξ) h3 2]
      · rw [indicator_of_notMem h1]
        have := Real.rpow_nonneg h0 (2 * k)
        simp only [norm_zero]
        have h5 : 0 ≤ 2 ^ k * (freq ξ ^ (2 * k) * ‖fourierL2 f ξ‖ ^ 2) := by positivity
        simpa using h5
    refine h1.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal i3 (Eventually.of_forall fun ξ => by
      have := Real.rpow_nonneg (freq_nonneg ξ) (2 * k)
      simp only [Pi.zero_apply]; positivity), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hf.le (by positivity))
  obtain ⟨j1, j2⟩ := hG h hHs
  rw [Pw] at j2
  rw [sub_add_cancel] at j1 j2
  have hq0 : 0 ≤ q := by linarith
  have hpt : ∀ᵐ x ∂(volume : Measure Rd), ‖f x‖ ^ q ≤ 2 ^ q * (B ^ q + ‖h x‖ ^ q) := by
    filter_upwards [hlow, hh ▸ Lp.coeFn_sub f (cutF hS f)] with x a1 a2
    have a3 : ‖f x‖ ≤ B + ‖h x‖ := by
      have : f x = cutF hS f x + h x := by rw [a2, Pi.sub_apply]; ring
      rw [this]
      exact (norm_add_le _ _).trans (by linarith [a1.trans b1])
    exact (Real.rpow_le_rpow (norm_nonneg _) a3 hq0).trans (add_rpow_le' hB0 (norm_nonneg _) hq0)
  have i4 : IntegrableOn (fun x => 2 ^ q * (B ^ q + ‖h x‖ ^ q)) (Metric.ball (0 : Rd) R) :=
    ((integrable_const _).add j1.integrableOn).const_mul _
  have i5 : IntegrableOn (fun x => ‖f x‖ ^ q) (Metric.ball (0 : Rd) R) := by
    refine i4.mono' ((Real.continuous_rpow_const hq0).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f).norm).restrict (ae_restrict_of_ae ?_)
    filter_upwards [hpt] with x hx
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨i5, (integral_mono_ae i5 i4 (ae_restrict_of_ae hpt)).trans ?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e1 : ∫ x in Metric.ball (0 : Rd) R, (B ^ q + ‖h x‖ ^ q) =
      (∫ x in Metric.ball (0 : Rd) R, B ^ q) + ∫ x in Metric.ball (0 : Rd) R, ‖h x‖ ^ q :=
    integral_add (integrable_const _) j1.integrableOn
  rw [e1, setIntegral_const, smul_eq_mul, mul_comm]
  have := (setIntegral_le_integral (s := Metric.ball (0 : Rd) R) j1
    (Eventually.of_forall fun x => by positivity)).trans j2
  linarith

end ReyesMath.GC03
