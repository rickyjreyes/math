import MathProofs.GC47Cutoff
import MathProofs.FourierMultiplierL2
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Low frequencies, translations and a Sobolev inequality in every dimension

Tools for GC10 and GC55.  The point of this file is that one elementary estimate replaces all the
Sobolev embeddings `H²(ℝ^d) ⊂ L^p`: if `∫_{Λ < t} |û| ≤ t / 2`, then
`|{|u| > t}| ≤ 4 t⁻² ∫_{Λ ≥ t} |û|²` (`measure_gt_le`), and integration in `t` gives bounds for
`∫ G(|u|)` (`layer`).
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC10
open Sobolev Sobolev.H2 SpectralConc FMult

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-! ### The inverse transform on `L¹ ∩ L²` -/

theorem ae_eq_of_pairing {f g : Rd → ℂ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume)
    (hi1 : ∀ χ : SchwartzMap Rd ℂ, Integrable fun x => χ x * f x)
    (hi2 : ∀ χ : SchwartzMap Rd ℂ, Integrable fun x => χ x * g x)
    (h : ∀ χ : SchwartzMap Rd ℂ, ∫ x, χ x * f x = ∫ x, χ x * g x) : f =ᵐ[volume] g := by
  have h := ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg) fun G hG hGc => by
    obtain ⟨χ, hχ⟩ : ∃ χ : SchwartzMap Rd ℂ, ⇑χ = fun x => ((G x : ℝ) : ℂ) :=
      ⟨schwartzOfCompact (fun x => ((G x : ℝ) : ℂ)) (Complex.ofRealCLM.contDiff.comp hG)
        (hGc.comp_left Complex.ofReal_zero), by ext x; rfl⟩
    have hχx : ∀ x, ((G x : ℝ) : ℂ) = χ x := fun x => by rw [hχ]
    have e : (fun x => G x • (f - g) x) = fun x => χ x * f x - χ x * g x := by
      funext x
      rw [Complex.real_smul, hχx, Pi.sub_apply, mul_sub]
    rw [e, integral_sub (hi1 χ) (hi2 χ), h χ, sub_self]
  filter_upwards [h] with x hx using sub_eq_zero.1 hx

theorem inv_eq_neg (g : Rd → ℂ) (x : Rd) : 𝓕⁻ g x = 𝓕 g (-x) :=
  Real.fourierIntegralInv_eq_fourierIntegral_neg _ _

theorem continuous_inv {g : Rd → ℂ} (hg : Integrable g) : Continuous (𝓕⁻ g) := by
  rw [show 𝓕⁻ g = fun x => 𝓕 g (-x) from funext (inv_eq_neg g)]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hg).comp continuous_neg

theorem norm_inv_le (g : Rd → ℂ) (x : Rd) : ‖𝓕⁻ g x‖ ≤ ∫ x, ‖g x‖ := by
  rw [inv_eq_neg]; exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

theorem integrable_mul_bdd (χ : SchwartzMap Rd ℂ) {g : Rd → ℂ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) : Integrable fun x => χ x * g x := by
  have h := (χ.integrable (μ := volume)).bdd_mul' (c := C) hg.aestronglyMeasurable
    (Eventually.of_forall hC)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only; rw [mul_comm]

theorem pairing_inv (χ : SchwartzMap Rd ℂ) {g : Rd → ℂ} (hg : Integrable g) :
    ∫ x, χ x * 𝓕⁻ g x = ∫ ξ, fSi χ ξ * g ξ := by
  have hχn : Integrable fun x => χ (-x) := (χ.integrable (μ := volume)).comp_neg
  have h3 := integral_fourier_mul_eq hg hχn
  rw [← integral_neg_eq_self]
  have h4 : ∫ x, χ (-x) * 𝓕⁻ g (-x) = ∫ x, 𝓕 g x * χ (-x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; rw [inv_eq_neg, neg_neg, mul_comm]
  rw [h4, h3]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [mul_comm, coe_fSi, Real.fourierIntegralInv_eq_fourierIntegral_comp_neg]

theorem pairing_symm (χ : SchwartzMap Rd ℂ) (g : L2 d) :
    ∫ x, χ x * (fourierL2.symm g : Rd → ℂ) x = ∫ ξ, fSi χ ξ * (g : Rd → ℂ) ξ := by
  have h := integral_mul_fourierL2 (fSi χ) (fourierL2.symm g)
  have h2 : fourierL2 (fourierL2.symm g) = g := LinearIsometryEquiv.apply_symm_apply _ _
  rw [h2, fS_fSi] at h
  exact h.symm

/-- The inverse Plancherel transform is the inverse Fourier integral on `L¹ ∩ L²`. -/
theorem symm_ae (g : L2 d) (hg : Integrable (g : Rd → ℂ)) :
    (fourierL2.symm g : Rd → ℂ) =ᵐ[volume] 𝓕⁻ (g : Rd → ℂ) :=
  ae_eq_of_pairing ((Lp.memLp _).locallyIntegrable (by norm_num))
    (continuous_inv hg).locallyIntegrable
    (fun χ => integrable_schwartz_mul χ _)
    (fun χ => integrable_mul_bdd χ (continuous_inv hg) (norm_inv_le _))
    (fun χ => by rw [pairing_symm, pairing_inv χ hg])

/-! ### Cutting in frequency -/

theorem measurable_indOne {B : Set Rd} (hB : MeasurableSet B) :
    AEStronglyMeasurable (B.indicator fun _ => (1 : ℂ)) volume :=
  aestronglyMeasurable_const.indicator hB

theorem norm_indOne_le (B : Set Rd) (ξ : Rd) : ‖B.indicator (fun _ => (1 : ℂ)) ξ‖ ≤ 1 := by
  by_cases h : ξ ∈ B <;> simp [h]

/-- The part of `u` with frequencies in `B`. -/
def cutF {B : Set Rd} (hB : MeasurableSet B) (u : L2 d) : L2 d :=
  fourierL2.symm (mulL2 _ (measurable_indOne hB) (norm_indOne_le B) (fourierL2 u))

theorem cutF_coe {B : Set Rd} (hB : MeasurableSet B) (u : L2 d) :
    (mulL2 _ (measurable_indOne hB) (norm_indOne_le B) (fourierL2 u) : Rd → ℂ) =ᵐ[volume]
      B.indicator (fourierL2 u : Rd → ℂ) := by
  filter_upwards [coeFn_mulL2 (measurable_indOne hB) (norm_indOne_le B) (fourierL2 u)] with ξ e
  rw [e]
  by_cases h : ξ ∈ B <;> simp [h]

theorem ae_cutF_le {B : Set Rd} (hB : MeasurableSet B) (u : L2 d)
    (hi : IntegrableOn (fourierL2 u : Rd → ℂ) B) :
    ∀ᵐ x ∂(volume : Measure Rd), ‖cutF hB u x‖ ≤ ∫ ξ in B, ‖fourierL2 u ξ‖ := by
  have h1 := cutF_coe hB u
  have hg : Integrable (mulL2 _ (measurable_indOne hB) (norm_indOne_le B) (fourierL2 u) : Rd → ℂ) :=
    ((integrable_indicator_iff hB).2 hi).congr h1.symm
  filter_upwards [symm_ae _ hg] with x hx
  rw [cutF, hx]
  refine (norm_inv_le _ x).trans (le_of_eq ?_)
  rw [← integral_indicator hB]
  refine integral_congr_ae ?_
  filter_upwards [h1] with ξ e
  rw [e, norm_indicator_eq_indicator_norm]

theorem norm_sub_cutF_sq {B : Set Rd} (hB : MeasurableSet B) (u : L2 d) :
    ‖u - cutF hB u‖ ^ 2 = ∫ ξ in Bᶜ, ‖fourierL2 u ξ‖ ^ 2 := by
  rw [← fourierL2.norm_map (u - cutF hB u), map_sub, cutF, LinearIsometryEquiv.apply_symm_apply,
    SpectralConc.norm_sq_L2, ← integral_indicator hB.compl]
  refine integral_congr_ae ?_
  filter_upwards [cutF_coe hB u, Lp.coeFn_sub (fourierL2 u)
    (mulL2 _ (measurable_indOne hB) (norm_indOne_le B) (fourierL2 u))] with ξ e1 e2
  rw [e2, Pi.sub_apply, e1]
  by_cases h : ξ ∈ B <;> simp [h]

/-- **Distribution function.**  If the frequencies with `Λ < t` contribute at most `t / 2`, then
`|{|u| > t}| ≤ 4 t⁻² ∫_{Λ ≥ t} |û|²`. -/
theorem measure_gt_le (u : L2 d) {B : Set Rd} (hB : MeasurableSet B) {t : ℝ} (ht : 0 < t)
    (hi : IntegrableOn (fourierL2 u : Rd → ℂ) B) (hl : ∫ ξ in B, ‖fourierL2 u ξ‖ ≤ t / 2) :
    volume {x : Rd | t < ‖u x‖} ≤
      ENNReal.ofReal (4 / t ^ 2) * ENNReal.ofReal (∫ ξ in Bᶜ, ‖fourierL2 u ξ‖ ^ 2) := by
  obtain ⟨w, hw⟩ : ∃ w : L2 d, w = u - cutF hB u := ⟨_, rfl⟩
  have h1 : volume {x : Rd | t < ‖u x‖} ≤ volume {x : Rd | t ^ 2 / 4 ≤ ‖w x‖ ^ 2} := by
    refine measure_mono_ae ?_
    have h2 := Lp.coeFn_sub u (cutF hB u)
    rw [← hw] at h2
    filter_upwards [ae_cutF_le hB u hi, h2] with x e1 e2 (hx : t < ‖u x‖)
    show t ^ 2 / 4 ≤ ‖w x‖ ^ 2
    have h3 : t / 2 ≤ ‖w x‖ := by
      rw [e2, Pi.sub_apply]
      have := norm_sub_norm_le (u x) (cutF hB u x)
      linarith
    have := pow_le_pow_left₀ (by positivity) h3 2
    linarith [this]
  refine h1.trans ?_
  have h4 := mul_meas_ge_le_integral_of_nonneg (μ := (volume : Measure Rd))
    (Eventually.of_forall fun x => sq_nonneg ‖w x‖) (integrable_norm_sq_L2 w) (t ^ 2 / 4)
  rw [← SpectralConc.norm_sq_L2, hw, norm_sub_cutF_sq, ← hw] at h4
  have hfin : volume {x : Rd | t ^ 2 / 4 ≤ ‖w x‖ ^ 2} ≠ ⊤ :=
    ((integrable_norm_sq_L2 w).measure_ge_lt_top (by positivity)).ne
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.le_ofReal_iff_toReal_le hfin
    (by have : 0 ≤ ∫ ξ in Bᶜ, ‖fourierL2 u ξ‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
        positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h5 : t ^ 2 / 4 * (volume {x : Rd | t ^ 2 / 4 ≤ ‖w x‖ ^ 2}).toReal ≤
      ∫ ξ in Bᶜ, ‖fourierL2 u ξ‖ ^ 2 := h4
  linarith

/-- **Layer-cake form.**  For `h ≥ 0`, if the frequencies with `Λ < t` contribute at most `t / 2`
whenever `h t ≠ 0`, then `∫ G(|u|) ≤ 4 ∫ H(Λ) |û|²` with `G' = t² h`, `H' = h`. -/
theorem layer (u : L2 d) {Λ : Rd → ℝ} (hΛ : Measurable Λ) (hΛ0 : ∀ ξ, 0 ≤ Λ ξ) {h : ℝ → ℝ}
    (h0 : ∀ t > 0, 0 ≤ h t) (hi1 : ∀ t > 0, IntervalIntegrable h volume 0 t)
    (hi2 : ∀ t > 0, IntervalIntegrable (fun t => t ^ 2 * h t) volume 0 t)
    (hc : ∀ t > 0, h t ≠ 0 → IntegrableOn (fourierL2 u : Rd → ℂ) {ξ | Λ ξ < t} ∧
      ∫ ξ in {ξ | Λ ξ < t}, ‖fourierL2 u ξ‖ ≤ t / 2) :
    ∫⁻ x, ENNReal.ofReal (∫ t in (0 : ℝ)..‖u x‖, t ^ 2 * h t) ≤
      4 * ∫⁻ ξ, ENNReal.ofReal (∫ t in (0 : ℝ)..Λ ξ, h t) * ENNReal.ofReal (‖fourierL2 u ξ‖ ^ 2) := by
  have hmv : AEMeasurable (fun ξ => ENNReal.ofReal (‖fourierL2 u ξ‖ ^ 2)) (volume : Measure Rd) :=
    (integrable_norm_sq_L2 _).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  obtain ⟨ν, hν⟩ : ∃ ν : Measure Rd,
      ν = volume.withDensity fun ξ => ENNReal.ofReal (‖fourierL2 u ξ‖ ^ 2) := ⟨_, rfl⟩
  have hmeas : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ h t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using h0 t ht
  have h1 : ∫⁻ ξ, ENNReal.ofReal (∫ t in (0 : ℝ)..Λ ξ, h t) *
      ENNReal.ofReal (‖fourierL2 u ξ‖ ^ 2) = ∫⁻ ξ, ENNReal.ofReal (∫ t in (0 : ℝ)..Λ ξ, h t) ∂ν := by
    rw [hν, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hmv
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [Pi.mul_apply, mul_comm]
  rw [h1, lintegral_comp_eq_lintegral_meas_le_mul ν (Eventually.of_forall hΛ0) hΛ.aemeasurable hi1 hmeas,
    lintegral_comp_eq_lintegral_meas_lt_mul volume (Eventually.of_forall fun x => norm_nonneg (u x))
      (Lp.aestronglyMeasurable u).norm.aemeasurable hi2 (by
        filter_upwards [hmeas] with t ht using mul_nonneg (sq_nonneg t) ht),
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
  by_cases hz : h t = 0
  · rw [hz, mul_zero, ENNReal.ofReal_zero, mul_zero]; exact zero_le _
  obtain ⟨c1, c2⟩ := hc t ht hz
  have hB : MeasurableSet {ξ : Rd | Λ ξ < t} := hΛ measurableSet_Iio
  have h2 := measure_gt_le u hB ht c1 c2
  have h3 : ENNReal.ofReal (∫ ξ in {ξ : Rd | Λ ξ < t}ᶜ, ‖fourierL2 u ξ‖ ^ 2) = ν {ξ | t ≤ Λ ξ} := by
    have e : {ξ : Rd | Λ ξ < t}ᶜ = {ξ | t ≤ Λ ξ} := by ext ξ; simp
    have hm : MeasurableSet {ξ : Rd | t ≤ Λ ξ} := hΛ measurableSet_Ici
    rw [e, hν, withDensity_apply _ hm, ofReal_integral_eq_lintegral_ofReal
      (integrable_norm_sq_L2 _).integrableOn (Eventually.of_forall fun _ => sq_nonneg _)]
  rw [h3] at h2
  calc _ ≤ ENNReal.ofReal (4 / t ^ 2) * ν {ξ | t ≤ Λ ξ} * ENNReal.ofReal (t ^ 2 * h t) := by gcongr
    _ = ν {ξ | t ≤ Λ ξ} * (ENNReal.ofReal (4 / t ^ 2) * ENNReal.ofReal (t ^ 2 * h t)) := by ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), show 4 / t ^ 2 * (t ^ 2 * h t) = 4 * h t by field_simp,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

/-! ### The Laplacian and translations on the Fourier side -/

theorem qS_nonneg (ξ : Rd) : 0 ≤ qS ξ := by unfold qS; positivity

/-- `F(Δu) = -|2πξ|² F(u)`. -/
theorem fourier_lap (U : H2 d) : (fourierL2 U.lap : Rd → ℂ) =ᵐ[volume]
    fun ξ => -(qS ξ : ℂ) * fourierL2 U.val ξ := by
  obtain ⟨φ, h0, -, h2⟩ := U.approx
  have a0 := (fourierL2.continuous.tendsto _).comp h0
  have a2 := (fourierL2.continuous.tendsto _).comp h2
  obtain ⟨s, hs, e0⟩ := (tendstoInMeasure_of_tendsto_Lp a0).exists_seq_tendsto_ae
  have a2' := a2.comp hs.tendsto_atTop
  obtain ⟨r, hr, e2⟩ := (tendstoInMeasure_of_tendsto_Lp a2').exists_seq_tendsto_ae
  have b0 : ∀ᵐ ξ ∂(volume : Measure Rd), ∀ n, (fourierL2 (toL2 (φ n)) : Rd → ℂ) ξ = fS (φ n) ξ :=
    ae_all_iff.2 fun n => by rw [fourierL2_toL2]; exact coeFn_toL2 _
  have b2 : ∀ᵐ ξ ∂(volume : Measure Rd), ∀ n,
      (fourierL2 (toL2 (lapS (φ n))) : Rd → ℂ) ξ = -(qS ξ : ℂ) * fS (φ n) ξ :=
    ae_all_iff.2 fun n => by
      rw [fourierL2_toL2]
      filter_upwards [coeFn_toL2 (fS (lapS (φ n)))] with ξ e
      rw [e, coe_fS, coe_fS, fourier_lapS]
  filter_upwards [e0, e2, b0, b2] with ξ c0 c2 d0 d2
  have g1 := (c0.comp hr.tendsto_atTop).const_mul (-(qS ξ : ℂ))
  refine tendsto_nhds_unique c2 (g1.congr fun n => ?_)
  simp only [Function.comp_apply]
  rw [d0, d2]

theorem D_eq (U : H2 d) : D U = ∫ ξ, qS ξ ^ 2 * ‖fourierL2 U.val ξ‖ ^ 2 := by
  rw [D, ← fourierL2.norm_map U.lap, SpectralConc.norm_sq_L2]
  refine integral_congr_ae ?_
  filter_upwards [fourier_lap U] with ξ e
  rw [e, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (qS_nonneg ξ), mul_pow]

theorem M_eq (U : H2 d) : M U = ∫ ξ, ‖fourierL2 U.val ξ‖ ^ 2 := by
  rw [M, ← fourierL2.norm_map U.val, SpectralConc.norm_sq_L2]

theorem integrable_D (U : H2 d) : Integrable fun ξ => qS ξ ^ 2 * ‖fourierL2 U.val ξ‖ ^ 2 := by
  refine (integrable_norm_sq_L2 (fourierL2 U.lap)).congr ?_
  filter_upwards [fourier_lap U] with ξ e
  rw [e, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (qS_nonneg ξ), mul_pow]

/-- The phase of a translation. -/
def phase (y ξ : Rd) : ℂ := Real.fourierChar (inner ℝ y ξ)

theorem norm_phase (y ξ : Rd) : ‖phase y ξ‖ ≤ 1 := by rw [phase, Circle.norm_coe]

theorem continuous_phase (y : Rd) : Continuous (phase y) :=
  continuous_induced_dom.comp (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))

theorem fourier_trans (y : Rd) (u : L2 d) : (fourierL2 (transL2 y u) : Rd → ℂ) =ᵐ[volume]
    fun ξ => phase y ξ * fourierL2 u ξ := by
  have h : fourierL2 (transL2 y u) =
      mulL2 (phase y) (continuous_phase y).aestronglyMeasurable (norm_phase y) (fourierL2 u) := by
    refine denseRange_toL2.induction_on u (isClosed_eq
      (fourierL2.continuous.comp (transL2 y).continuous)
      ((ContinuousLinearMap.continuous _).comp fourierL2.continuous)) fun φ => ?_
    rw [← toL2_transS, fourierL2_toL2, fourierL2_toL2]
    refine Lp.ext ?_
    filter_upwards [coeFn_toL2 (fS (transS y φ)), coeFn_toL2 (fS φ),
      coeFn_mulL2 (continuous_phase y).aestronglyMeasurable (norm_phase y) (toL2 (fS φ))] with ξ e1 e2 e3
    rw [e1, e3, e2, coe_fS, coe_fS]
    have := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ Rd) (⇑φ) y) ξ
    exact this
  rw [h]
  exact coeFn_mulL2 _ _ _

/-! ### Low frequencies as a pairing with a fixed function -/

theorem ball_fin (ρ : ℝ) : volume (Metric.ball (0 : Rd) ρ) ≠ ⊤ := measure_ball_lt_top.ne

/-- The `L²` function with Fourier transform `1_{|ξ| < ρ}`. -/
def ker (d : ℕ) (ρ : ℝ) : L2 d :=
  fourierL2.symm (ind (Metric.ball 0 ρ) measurableSet_ball (ball_fin ρ))

/-- The low-frequency part of `u`, evaluated at `y`. -/
def low (ρ : ℝ) (u : L2 d) (y : Rd) : ℂ := inner ℂ (ker d ρ) (transL2 y u)

theorem norm_low_le (ρ : ℝ) (u : L2 d) (y : Rd) : ‖low ρ u y‖ ≤ ‖ker d ρ‖ * ‖u‖ := by
  refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [LinearIsometry.norm_map]

theorem integrableOn_L2 (f : L2 d) {B : Set Rd} (hB : volume B ≠ ⊤) :
    IntegrableOn (f : Rd → ℂ) B := by
  have : IsFiniteMeasure (volume.restrict B) := ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  exact ((Lp.memLp f).restrict B).integrable (by norm_num)

theorem low_eq (ρ : ℝ) (u : L2 d) (y : Rd) :
    low ρ u y = 𝓕⁻ ((Metric.ball (0 : Rd) ρ).indicator (fourierL2 u : Rd → ℂ)) y := by
  rw [low, ker, ← fourierL2.inner_map_map, LinearIsometryEquiv.apply_symm_apply, L2.inner_def,
    Real.fourierIntegralInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [fourier_trans y u, coeFn_ind (Metric.ball (0 : Rd) ρ) measurableSet_ball (ball_fin ρ)]
    with ξ e1 e2
  rw [e1, e2, RCLike.inner_apply, phase, real_inner_comm, Circle.smul_def, smul_eq_mul]
  by_cases h : ξ ∈ Metric.ball (0 : Rd) ρ <;> simp [h]

theorem low_ae (ρ : ℝ) (u : L2 d) :
    (cutF (measurableSet_ball (x := (0 : Rd)) (ε := ρ)) u : Rd → ℂ) =ᵐ[volume] low ρ u := by
  have h1 := cutF_coe (measurableSet_ball (x := (0 : Rd)) (ε := ρ)) u
  have hg : Integrable (mulL2 _ (measurable_indOne measurableSet_ball)
      (norm_indOne_le (Metric.ball (0 : Rd) ρ)) (fourierL2 u) : Rd → ℂ) :=
    ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_L2 _ (ball_fin ρ))).congr h1.symm
  filter_upwards [symm_ae _ hg] with y hy
  rw [cutF, hy, low_eq, Real.fourierIntegralInv_eq, Real.fourierIntegralInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [h1] with ξ e
  rw [e]

/-- High frequencies are small in `L²`. -/
theorem norm_sub_low_sq {ρ : ℝ} (hρ : 0 < ρ) (U : H2 d) :
    ‖U.val - cutF (measurableSet_ball (x := (0 : Rd)) (ε := ρ)) U.val‖ ^ 2 ≤ D U / ρ ^ 4 := by
  rw [norm_sub_cutF_sq, D_eq, le_div_iff₀ (by positivity), ← integral_mul_const]
  refine (setIntegral_mono_on ((integrable_norm_sq_L2 _).integrableOn.mul_const _)
    (integrable_D U).integrableOn measurableSet_ball.compl fun ξ hξ => ?_).trans
      (setIntegral_le_integral (integrable_D U) (Eventually.of_forall fun ξ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h1 : ρ ≤ ‖ξ‖ := by simpa using hξ
  have h2 : ρ ^ 2 ≤ qS ξ := by
    have h3 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    have h4 : ρ ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hρ.le h1 2
    rw [qS]; nlinarith [sq_nonneg ‖ξ‖]
  have h5 : ρ ^ 4 ≤ qS ξ ^ 2 := by
    calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h2 2
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)

end ReyesMath.GC10
