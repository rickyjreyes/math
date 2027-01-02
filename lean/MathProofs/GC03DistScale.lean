import MathProofs.GC03Dist
import MathProofs.GC03Bessel

/-!
# Scaling of distributional solutions
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- Changing the time scale in an almost-everywhere statement. -/
theorem ae_time {P : ℝ → Prop} {κ T T₀ : ℝ} (hκ : 0 < κ) (hT : κ * T ≤ T₀)
    (h : ∀ᵐ t ∂(volume.restrict (Icc 0 T₀)), P t) : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), P (κ * t) := by
  rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
  have h1 : ∀ᵐ t : ℝ, κ • t ∈ Icc 0 T₀ → P (κ • t) :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hκ.ne').ae h
  filter_upwards [h1] with t ht ht'
  exact ht ⟨mul_nonneg hκ.le ht'.1, (mul_le_mul_of_nonneg_left ht'.2 hκ.le).trans hT⟩

theorem int_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {κ T T₀ : ℝ} (hκ : 0 < κ)
    (hT0 : 0 ≤ T) (hT : κ * T ≤ T₀) (h : IntegrableOn g (Icc 0 T₀)) :
    IntegrableOn (fun t => g (κ * t)) (Icc 0 T) := by
  have h0 : 0 ≤ κ * T := by positivity
  have h1 : IntervalIntegrable g volume (κ * 0) (κ * T) := by
    rw [mul_zero, intervalIntegrable_iff_integrableOn_Icc_of_le h0]
    exact h.mono_set (Icc_subset_Icc_right hT)
  have h2 := h1.comp_mul_left (c := κ)
  rw [mul_div_cancel_left₀ _ hκ.ne', mul_div_cancel_left₀ _ hκ.ne',
    intervalIntegrable_iff_integrableOn_Icc_of_le hT0] at h2
  exact h2

/-- Local integrals of rescaled functions. -/
theorem Sc_ball {A L : ℝ} (hA : 0 < A) (hL : 0 < L) (s R : ℝ) (f : L2 d)
    (h : IntegrableOn (fun x => ‖f x‖ ^ s) (Metric.ball (0 : Rd) (L * R))) :
    IntegrableOn (fun x => ‖Sc A hL f x‖ ^ s) (Metric.ball (0 : Rd) R) ∧
      ∫ x in Metric.ball (0 : Rd) R, ‖Sc A hL f x‖ ^ s =
        A⁻¹ ^ s * (L ^ d)⁻¹ * ∫ x in Metric.ball (0 : Rd) (L * R), ‖f x‖ ^ s := by
  obtain ⟨G, hG⟩ : ∃ G : Rd → ℝ, G = (Metric.ball (0 : Rd) (L * R)).indicator fun x => ‖f x‖ ^ s := ⟨_, rfl⟩
  have hGi : Integrable G := hG ▸ (integrable_indicator_iff measurableSet_ball).2 h
  have e : (Metric.ball (0 : Rd) R).indicator (fun x => ‖Sc A hL f x‖ ^ s) =ᵐ[volume]
      fun x => A⁻¹ ^ s * G (L • x) := by
    filter_upwards [ae_Sc A hL f] with x hx
    have h1 : L • x ∈ Metric.ball (0 : Rd) (L * R) ↔ x ∈ Metric.ball (0 : Rd) R := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hL.le]
      exact ⟨fun h => lt_of_mul_lt_mul_left h hL.le, fun h => mul_lt_mul_of_pos_left h hL⟩
    by_cases hb : x ∈ Metric.ball (0 : Rd) R
    · rw [indicator_of_mem hb, hG, indicator_of_mem (h1.2 hb), hx, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (norm_nonneg _)]
    · rw [indicator_of_notMem hb, hG, indicator_of_notMem (fun h => hb (h1.1 h)), mul_zero]
  have i1 : Integrable fun x => A⁻¹ ^ s * G (L • x) :=
    ((integrable_comp_smul_iff volume G hL.ne').2 hGi).const_mul _
  refine ⟨(integrable_indicator_iff measurableSet_ball).1 (i1.congr e.symm), ?_⟩
  rw [← integral_indicator measurableSet_ball, integral_congr_ae e, integral_const_mul,
    Measure.integral_comp_smul volume G, finrank_euclideanSpace_fin, abs_of_pos (by positivity), hG,
    integral_indicator measurableSet_ball, smul_eq_mul, mul_assoc]

/-- **Scaling of distributional solutions.** -/
theorem DistSol.scale {p : ℕ} {β γ r s T₀ T A L : ℝ} {u₀ : L2 d} {u : ℝ → L2 d} (hA : 0 < A) (hL : 0 < L)
    (h : DistSol p 1 β γ r s T₀ u₀ u) (hT : 0 ≤ T) (hT₀ : A ^ (1 - s) * T ≤ T₀) :
    DistSol p (A ^ (1 - s) * (L ^ (2 * p))⁻¹) (β * A ^ (r - s)) γ r s T (Sc A hL u₀)
      (fun τ => Sc A hL (u (A ^ (1 - s) * τ))) := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = A ^ (1 - s) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ Real.rpow_pos_of_pos hA _
  have hζ : ∀ η : SchwartzMap Rd ℂ, HasCompactSupport η →
      ∃ ζ : SchwartzMap Rd ℂ, HasCompactSupport ζ ∧ toL2 η = dilL2 hL (toL2 ζ) := by
    intro η hη
    refine ⟨dilS (inv_pos.2 hL) η, ?_, ?_⟩
    · have h1 : HasCompactSupport fun x : Rd => η (L⁻¹ • x) := hη.comp_smul (inv_ne_zero hL.ne')
      have e : ⇑(dilS (inv_pos.2 hL) η) = fun x => ((L⁻¹ ^ ((d : ℝ) / 2) : ℝ) : ℂ) * η (L⁻¹ • x) := by
        funext x; rw [dilS_apply, dilF]
      rw [e]; exact h1.mul_left
    · rw [toL2_dilS]
      exact ((dilLIE hL).apply_symm_apply (toL2 η)).symm
  rw [← hκ] at hT₀ ⊢
  refine ⟨fun R => ?_, fun η hη => ?_, fun η hη => ?_⟩
  · obtain ⟨g, hg1, hg2⟩ := h.loc (L * R)
    refine ⟨fun t => A⁻¹ ^ s * (L ^ d)⁻¹ * g (κ * t), (int_time hκ0 hT hT₀ hg1).const_mul _, ?_⟩
    filter_upwards [ae_time hκ0 hT₀ hg2] with t ht
    obtain ⟨a1, a2⟩ := Sc_ball hA hL s R (u (κ * t)) ht.1
    exact ⟨a1, a2 ▸ mul_le_mul_of_nonneg_left ht.2 (by positivity)⟩
  · obtain ⟨ζ, hζ1, hζ2⟩ := hζ η hη
    have h1 := int_time hκ0 hT hT₀ (h.int ζ hζ1)
    simp only [hζ2, hκ, rhs_scale hA hL]
    rw [← hκ]
    exact (h1.const_mul _).const_mul _
  · obtain ⟨ζ, hζ1, hζ2⟩ := hζ η hη
    filter_upwards [ae_time hκ0 hT₀ (h.weak ζ hζ1)] with t h1
    simp only [hζ2, hκ, rhs_scale hA hL]
    rw [← hκ, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h2 : ((κ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..t, rhs p 1 β γ r s (u (κ * x)) (toL2 ζ) =
        ∫ x in (0 : ℝ)..κ * t, rhs p 1 β γ r s (u x) (toL2 ζ) := by
      have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := t)
        (fun x => rhs p 1 β γ r s (u x) (toL2 ζ)) κ
      rwa [mul_zero, Complex.real_smul] at this
    rw [h2, ← h1, Sc, Sc, inner_smul_right, inner_smul_right, ← dilLIE_apply,
      ← dilLIE_apply, ← dilLIE_apply, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.inner_map_map]
    ring

/-- The homogeneous bound of the rescaled function. -/
theorem Hom_Sc {σ m A L : ℝ} (hσ : 0 ≤ σ) (hm : 0 ≤ m) (hA : 0 < A) (hL : 0 < L) {f : L2 d}
    (hf : Hs σ f ≤ ENNReal.ofReal m) :
    Hom σ (A⁻¹ ^ 2 * L ^ (2 * σ - d) * ((2 * Real.pi) ^ (2 * σ) * m)) (Sc A hL f) := by
  have hpi := Real.pi_pos
  have i0 := Hs_integrable (hf.trans_lt ENNReal.ofReal_lt_top)
  have hb := Hs_integral_le hm hf
  have hpt : ∀ ξ : Rd, freq (L • ξ) ^ (2 * σ) * ‖fourierL2 f ξ‖ ^ 2 ≤
      L ^ (2 * σ) * (2 * Real.pi) ^ (2 * σ) * ((1 + ‖ξ‖ ^ 2) ^ σ * ‖fourierL2 f ξ‖ ^ 2) := by
    intro ξ
    have h1 : freq (L • ξ) ^ (2 * σ) ≤ L ^ (2 * σ) * (2 * Real.pi) ^ (2 * σ) * (1 + ‖ξ‖ ^ 2) ^ σ := by
      rw [freq_smul hL, Real.mul_rpow hL.le (freq_nonneg ξ), freq,
        Real.mul_rpow (by positivity) (norm_nonneg _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hσ
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hm1 : AEStronglyMeasurable (fun ξ : Rd => freq (L • ξ) ^ (2 * σ) * ‖fourierL2 f ξ‖ ^ 2) volume :=
    ((Continuous.rpow_const (continuous_freq.comp (continuous_const_smul L))
      fun ξ => Or.inr (by linarith)).aestronglyMeasurable).mul ((Lp.aestronglyMeasurable _).norm.pow 2)
  have i1 : Integrable fun ξ : Rd => freq (L • ξ) ^ (2 * σ) * ‖fourierL2 f ξ‖ ^ 2 := by
    refine (i0.const_mul (L ^ (2 * σ) * (2 * Real.pi) ^ (2 * σ))).mono' hm1 (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (freq_nonneg _) _) (sq_nonneg _))]
    exact hpt ξ
  have i2 := weight_dil_int hL f (fun ξ => freq ξ ^ (2 * σ)) i1
  have e : (fun ξ => freq ξ ^ (2 * σ) * ‖fourierL2 (Sc A hL f) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ => A⁻¹ ^ 2 * (L ^ d)⁻¹ * (freq ξ ^ (2 * σ) * ‖fourierL2 (dilL2 hL f) ξ‖ ^ 2) := by
    rw [Sc, map_smul]
    filter_upwards [Lp.coeFn_smul ((A⁻¹ * L⁻¹ ^ ((d : ℝ) / 2) : ℝ) : ℂ) (fourierL2 (dilL2 hL f))] with ξ hξ
    rw [hξ, Pi.smul_apply, norm_smul, mul_pow, coef_sq hA hL]; ring
  refine ⟨(i2.const_mul _).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_const_mul, weight_dil hL f fun ξ => freq ξ ^ (2 * σ)]
  have h2 : ∫ ξ : Rd, freq (L • ξ) ^ (2 * σ) * ‖fourierL2 f ξ‖ ^ 2 ≤
      L ^ (2 * σ) * (2 * Real.pi) ^ (2 * σ) * m := by
    refine (integral_mono i1 (i0.const_mul _) hpt).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  rw [Real.rpow_sub hL, Real.rpow_natCast]; field_simp

end ReyesMath.GC03
