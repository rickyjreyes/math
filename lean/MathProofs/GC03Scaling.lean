import MathProofs.GC03High
import MathProofs.E69Sobolev

/-!
# Scaling of weak energy solutions

If `u` is a weak energy solution with dispersion coefficient `1` and lower coefficient `β`, then
`v(τ,y) = A⁻¹ u(A^{1-s}τ, L y)` is a weak energy solution with dispersion coefficient
`A^{1-s} L^{-2p}` and lower coefficient `β A^{r-s}`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-! ### Dilations and the Fourier transform -/

/-- The dilation on test functions. -/
def dilS {L : ℝ} (hL : 0 < L) (χ : SchwartzMap Rd ℂ) : SchwartzMap Rd ℂ :=
  ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 L hL.ne') : Rd ≃L[ℝ] Rd) χ

theorem dilS_apply {L : ℝ} (hL : 0 < L) (χ : SchwartzMap Rd ℂ) (x : Rd) :
    dilS hL χ x = dilF L χ x := rfl

theorem toL2_dilS {L : ℝ} (hL : 0 < L) (χ : SchwartzMap Rd ℂ) :
    toL2 (dilS hL χ) = dilL2 hL (toL2 χ) := by
  apply Lp.ext
  filter_upwards [coeFn_toL2 (dilS hL χ), coeFn_dilL2 hL (toL2 χ),
    dilF_congr_ae hL (coeFn_toL2 χ)] with x h1 h2 h3
  rw [h1, h2, h3, dilS_apply]

theorem dil_coef {L : ℝ} (hL : 0 < L) :
    L ^ ((d : ℝ) / 2) * (L ^ d)⁻¹ = L⁻¹ ^ ((d : ℝ) / 2) := by
  rw [Real.inv_rpow hL.le, ← Real.rpow_natCast L d, ← Real.rpow_neg hL.le, ← Real.rpow_add hL,
    ← Real.rpow_neg hL.le]
  congr 1; ring

theorem fourierL2_dilL2 {L : ℝ} (hL : 0 < L) (f : L2 d) :
    fourierL2 (dilL2 hL f) = dilL2 (inv_pos.2 hL) (fourierL2 f) := by
  have hc1 : Continuous fun f : L2 d => fourierL2 (dilL2 hL f) :=
    fourierL2.continuous.comp (dilLIE hL).continuous
  have hc2 : Continuous fun f : L2 d => dilL2 (inv_pos.2 hL) (fourierL2 f) :=
    (dilLIE (inv_pos.2 hL)).continuous.comp fourierL2.continuous
  refine denseRange_toL2.induction_on f (isClosed_eq hc1 hc2) fun χ => ?_
  rw [← toL2_dilS, fourierL2_toL2, fourierL2_toL2, ← toL2_dilS]
  congr 1
  ext ξ
  rw [coe_fS, dilS_apply, dilF, coe_fS]
  have h1 : ⇑(dilS hL χ) = dilF L χ := rfl
  rw [h1, E69.fourier_dilF hL, dil_coef hL]

theorem ae_fourier_dil {L : ℝ} (hL : 0 < L) (f : L2 d) :
    (fourierL2 (dilL2 hL f) : Rd → ℂ) =ᵐ[volume] fun ξ => dilF L⁻¹ (fourierL2 f) ξ := by
  rw [fourierL2_dilL2]; exact coeFn_dilL2 _ _

theorem weight_dil {L : ℝ} (hL : 0 < L) (f : L2 d) (W : Rd → ℝ) :
    ∫ ξ, W ξ * ‖fourierL2 (dilL2 hL f) ξ‖ ^ 2 = ∫ ξ, W (L • ξ) * ‖fourierL2 f ξ‖ ^ 2 := by
  have hL' := inv_pos.2 hL
  have e : (fun ξ => W ξ * ‖fourierL2 (dilL2 hL f) ξ‖ ^ 2) =ᵐ[volume] fun ξ =>
      L⁻¹ ^ d * (fun ζ => W (L • ζ) * ‖fourierL2 f ζ‖ ^ 2) (L⁻¹ • ξ) := by
    filter_upwards [ae_fourier_dil hL f] with ξ hξ
    rw [hξ, norm_dilF_sq hL']
    simp only
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]; ring
  rw [integral_congr_ae e, integral_const_mul, integral_comp_dil hL'
    (fun ζ => W (L • ζ) * ‖fourierL2 f ζ‖ ^ 2), ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

theorem weight_dil_int {L : ℝ} (hL : 0 < L) (f : L2 d) (W : Rd → ℝ)
    (h : Integrable fun ξ => W (L • ξ) * ‖fourierL2 f ξ‖ ^ 2) :
    Integrable fun ξ => W ξ * ‖fourierL2 (dilL2 hL f) ξ‖ ^ 2 := by
  have hL' := inv_pos.2 hL
  refine (((integrable_comp_smul_iff volume _ hL'.ne').2 h).const_mul (L⁻¹ ^ d)).congr ?_
  filter_upwards [ae_fourier_dil hL f] with ξ hξ
  rw [hξ, norm_dilF_sq hL', smul_smul, mul_inv_cancel₀ hL.ne', one_smul]; ring

theorem freq_smul {L : ℝ} (hL : 0 < L) (ξ : Rd) : freq (L • ξ) = L * freq ξ := by
  rw [freq, freq, norm_smul, Real.norm_of_nonneg hL.le]; ring

theorem Kin_dil {L : ℝ} (hL : 0 < L) (p : ℕ) (f : L2 d) :
    Kin p (dilL2 hL f) = L ^ (2 * p) * Kin p f := by
  rw [Kin, weight_dil hL f fun ξ => freq ξ ^ (2 * p), Kin, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [freq_smul hL, mul_pow, mul_assoc]

theorem Hi_dil {L : ℝ} (hL : 0 < L) (c : ℝ) (f : L2 d) : Hi c (dilL2 hL f) = Hi (c / L) f := by
  have e : ∀ (c : ℝ) (g : L2 d), Hi c g = ∫ ξ, (if c < freq ξ then 1 else 0) * ‖fourierL2 g ξ‖ ^ 2 := by
    intro c g
    rw [Hi]; congr 1; funext ξ; split_ifs <;> simp
  rw [e, e, weight_dil hL f fun ξ => if c < freq ξ then 1 else 0]
  congr 1; funext ξ
  rw [freq_smul hL]
  have : c < L * freq ξ ↔ c / L < freq ξ := by rw [div_lt_iff₀ hL, mul_comm]
  simp only [this]

theorem form_dil {L : ℝ} (hL : 0 < L) (p : ℕ) (f g : L2 d) :
    form p (dilL2 hL f) (dilL2 hL g) = ((L ^ (2 * p) : ℝ) : ℂ) * form p f g := by
  have hL' := inv_pos.2 hL
  obtain ⟨H, hH⟩ : ∃ H : Rd → ℂ, H = fun ζ => ((freq (L • ζ) ^ (2 * p) : ℝ) : ℂ) *
    (fourierL2 f ζ * conj (fourierL2 g ζ)) := ⟨_, rfl⟩
  have e : (fun ξ => ((freq ξ ^ (2 * p) : ℝ) : ℂ) *
      (fourierL2 (dilL2 hL f) ξ * conj (fourierL2 (dilL2 hL g) ξ))) =ᵐ[volume]
      fun ξ => ((L⁻¹ ^ d : ℝ) : ℂ) * H (L⁻¹ • ξ) := by
    filter_upwards [ae_fourier_dil hL f, ae_fourier_dil hL g] with ξ h1 h2
    rw [h1, h2, hH]
    simp only [dilF]
    rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul, map_mul, Complex.conj_ofReal]
    have h3 : ((L⁻¹ ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ((L⁻¹ ^ ((d : ℝ) / 2) : ℝ) : ℂ) =
        ((L⁻¹ ^ d : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hL', add_halves, Real.rpow_natCast]
    rw [← h3]; ring
  rw [form, integral_congr_ae e, integral_const_mul, Measure.integral_comp_smul,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul, hH, form,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [freq_smul hL, mul_pow]
  push_cast; ring

/-! ### The scaling map -/

/-- `f ↦ A⁻¹ f(L ·)`. -/
def Sc (A : ℝ) {L : ℝ} (hL : 0 < L) (f : L2 d) : L2 d :=
  ((A⁻¹ * L⁻¹ ^ ((d : ℝ) / 2) : ℝ) : ℂ) • dilL2 hL f

theorem ae_Sc (A : ℝ) {L : ℝ} (hL : 0 < L) (f : L2 d) :
    (Sc A hL f : Rd → ℂ) =ᵐ[volume] fun x => ((A⁻¹ : ℝ) : ℂ) * f (L • x) := by
  filter_upwards [Lp.coeFn_smul ((A⁻¹ * L⁻¹ ^ ((d : ℝ) / 2) : ℝ) : ℂ) (dilL2 hL f),
    coeFn_dilL2 hL f] with x h1 h2
  rw [Sc, h1, Pi.smul_apply, h2, dilF, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [mul_assoc, ← Real.mul_rpow (by positivity) hL.le, inv_mul_cancel₀ hL.ne', Real.one_rpow, mul_one]

theorem Kin_smul (p : ℕ) (c : ℂ) (f : L2 d) : Kin p (c • f) = ‖c‖ ^ 2 * Kin p f := by
  rw [Kin, Kin, ← integral_const_mul, map_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (fourierL2 f)] with ξ hξ
  rw [hξ, Pi.smul_apply, norm_smul]; ring

theorem form_smul (p : ℕ) (c : ℂ) (f g : L2 d) : form p (c • f) g = c * form p f g := by
  rw [form, form, ← integral_const_mul, map_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (fourierL2 f)] with ξ hξ
  rw [hξ, Pi.smul_apply, smul_eq_mul]; ring

theorem Hi_smul (k : ℝ) (c : ℂ) (f : L2 d) : Hi k (c • f) = ‖c‖ ^ 2 * Hi k f := by
  rw [Hi, Hi, ← integral_const_mul, map_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (fourierL2 f)] with ξ hξ
  rw [hξ, Pi.smul_apply, norm_smul]
  split_ifs <;> ring

theorem InX.smul {p : ℕ} {s : ℝ} {f : L2 d} (hf : InX p s f) (c : ℂ) : InX p s (c • f) where
  kin := by
    refine (hf.kin.const_mul (‖c‖ ^ 2)).congr ?_
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (fourierL2 f)] with ξ hξ
    rw [hξ, Pi.smul_apply, norm_smul]; ring
  pow := by
    refine (hf.pow.const_mul (‖c‖ ^ (s + 1))).congr ?_
    filter_upwards [Lp.coeFn_smul c f] with ξ hξ
    rw [hξ, Pi.smul_apply, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

theorem InX.dil {p : ℕ} {s : ℝ} {f : L2 d} (hf : InX p s f) {L : ℝ} (hL : 0 < L) :
    InX p s (dilL2 hL f) where
  kin := by
    refine weight_dil_int hL f (fun ξ => freq ξ ^ (2 * p)) ?_
    refine (hf.kin.const_mul (L ^ (2 * p))).congr (Eventually.of_forall fun ξ => ?_)
    simp only [freq_smul hL, mul_pow]; ring
  pow := by
    have h1 := (integrable_comp_smul_iff volume _ hL.ne').2 hf.pow
    refine (h1.const_mul ((L ^ ((d : ℝ) / 2)) ^ (s + 1))).congr ?_
    filter_upwards [coeFn_dilL2 hL f] with x hx
    rw [hx, dilF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _)]

theorem Pw_Sc {A L : ℝ} (hA : 0 < A) (hL : 0 < L) (q : ℝ) (f : L2 d) :
    Pw q (Sc A hL f) = A⁻¹ ^ q * (L ^ d)⁻¹ * Pw q f := by
  rw [Pw, Pw, mul_assoc, ← integral_comp_dil hL fun x => ‖f x‖ ^ q, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_Sc A hL f] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg _)]

theorem coef_sq {A L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    ‖((A⁻¹ * L⁻¹ ^ ((d : ℝ) / 2) : ℝ) : ℂ)‖ ^ 2 = A⁻¹ ^ 2 * (L ^ d)⁻¹ := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, ← Real.rpow_natCast
    (L⁻¹ ^ ((d : ℝ) / 2)), ← Real.rpow_mul (by positivity)]
  rw [show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = d by push_cast; ring, Real.rpow_natCast, inv_pow,
    inv_pow]

theorem energy_Sc {A L : ℝ} (hA : 0 < A) (hL : 0 < L) (p : ℕ) (β γ r s : ℝ) (f : L2 d) :
    energy p (A ^ (1 - s) * (L ^ (2 * p))⁻¹) (β * A ^ (r - s)) γ r s (Sc A hL f) =
      A⁻¹ ^ (s + 1) * (L ^ d)⁻¹ * energy p 1 β γ r s f := by
  rw [energy, energy, Pw_Sc hA hL, Pw_Sc hA hL, Sc, Kin_smul, Kin_dil, coef_sq hA hL]
  have h1 : A ^ (1 - s) * A⁻¹ ^ 2 = A⁻¹ ^ (s + 1) := by
    rw [← Real.rpow_natCast A⁻¹ 2, Real.inv_rpow hA.le, Real.inv_rpow hA.le, ← Real.rpow_neg hA.le,
      ← Real.rpow_neg hA.le, ← Real.rpow_add hA]
    congr 1; push_cast; ring
  have h2 : A ^ (r - s) * A⁻¹ ^ (r + 1) = A⁻¹ ^ (s + 1) := by
    rw [Real.inv_rpow hA.le, Real.inv_rpow hA.le, ← Real.rpow_neg hA.le,
      ← Real.rpow_neg hA.le, ← Real.rpow_add hA]
    congr 1; ring
  have h3 : (L ^ (2 * p))⁻¹ * L ^ (2 * p) = 1 := inv_mul_cancel₀ (by positivity)
  calc _ = (A ^ (1 - s) * A⁻¹ ^ 2) * (L ^ d)⁻¹ * ((L ^ (2 * p))⁻¹ * L ^ (2 * p)) / 2 * Kin p f -
        β * (A ^ (r - s) * A⁻¹ ^ (r + 1)) * (L ^ d)⁻¹ / (r + 1) * Pw (r + 1) f +
        γ / (s + 1) * (A⁻¹ ^ (s + 1) * (L ^ d)⁻¹ * Pw (s + 1) f) := by ring
    _ = _ := by rw [h1, h2, h3]; ring

theorem Fnl_scale {A : ℝ} (hA : 0 < A) (β γ r s : ℝ) (z : ℂ) :
    Fnl (β * A ^ (r - s)) γ r s (((A⁻¹ : ℝ) : ℂ) * z) =
      ((A⁻¹ * A ^ (1 - s) : ℝ) : ℂ) * Fnl β γ r s z := by
  rw [Fnl, Fnl, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow (by positivity) (norm_nonneg _)]
  have h1 : A⁻¹ ^ (s - 1) = A ^ (1 - s) := by
    rw [Real.inv_rpow hA.le, ← Real.rpow_neg hA.le, neg_sub]
  have h2 : A ^ (r - s) * A⁻¹ ^ (r - 1) = A ^ (1 - s) := by
    rw [Real.inv_rpow hA.le, ← Real.rpow_neg hA.le, ← Real.rpow_add hA]; congr 1; ring
  rw [h1, show β * A ^ (r - s) * (A⁻¹ ^ (r - 1) * ‖z‖ ^ (r - 1)) =
    β * (A ^ (r - s) * A⁻¹ ^ (r - 1)) * ‖z‖ ^ (r - 1) by ring, h2]
  push_cast; ring

theorem pr_scale {A L : ℝ} (hA : 0 < A) (hL : 0 < L) (β γ r s : ℝ) (u ζ : L2 d) :
    pr (β * A ^ (r - s)) γ r s (Sc A hL u) (dilL2 hL ζ) =
      ((A⁻¹ * L⁻¹ ^ ((d : ℝ) / 2) * A ^ (1 - s) : ℝ) : ℂ) * pr β γ r s u ζ := by
  have e : (fun x => Fnl (β * A ^ (r - s)) γ r s (Sc A hL u x) * conj (dilL2 hL ζ x)) =ᵐ[volume]
      fun x => ((A⁻¹ * A ^ (1 - s) * L ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        (fun y => Fnl β γ r s (u y) * conj (ζ y)) (L • x) := by
    filter_upwards [ae_Sc A hL u, coeFn_dilL2 hL ζ] with x h1 h2
    rw [h1, h2, Fnl_scale hA, dilF, map_mul, Complex.conj_ofReal]
    push_cast; ring
  rw [pr, integral_congr_ae e, integral_const_mul, Measure.integral_comp_smul volume
      (fun y => Fnl β γ r s (u y) * conj (ζ y)),
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, pr]
  congr 2
  rw [← dil_coef hL]; ring

theorem rhs_scale {A L : ℝ} (hA : 0 < A) (hL : 0 < L) (p : ℕ) (β γ r s : ℝ) (u ζ : L2 d) :
    rhs p (A ^ (1 - s) * (L ^ (2 * p))⁻¹) (β * A ^ (r - s)) γ r s (Sc A hL u) (dilL2 hL ζ) =
      ((A⁻¹ * L⁻¹ ^ ((d : ℝ) / 2) : ℝ) : ℂ) * (((A ^ (1 - s) : ℝ) : ℂ) * rhs p 1 β γ r s u ζ) := by
  rw [rhs, pr_scale hA hL, Sc, form_smul, form_dil, rhs]
  have h3 : (((L ^ (2 * p))⁻¹ : ℝ) : ℂ) * ((L ^ (2 * p) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  rw [Complex.ofReal_mul (A ^ (1 - s)) _, Complex.ofReal_mul _ (A ^ (1 - s)), Complex.ofReal_one]
  linear_combination (-I * ((A ^ (1 - s) : ℝ) : ℂ) * ((A⁻¹ * L⁻¹ ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
    form p u ζ) * h3

/-- **Scaling of weak energy solutions.** -/
theorem WeakSol.scale {p : ℕ} {β γ r s T₀ T A L : ℝ} {u : ℝ → L2 d} (hA : 0 < A) (hL : 0 < L)
    (h : WeakSol p 1 β γ r s T₀ u) (hT : 0 ≤ T) (hT₀ : A ^ (1 - s) * T ≤ T₀) :
    WeakSol p (A ^ (1 - s) * (L ^ (2 * p))⁻¹) (β * A ^ (r - s)) γ r s T
      (fun τ => Sc A hL (u (A ^ (1 - s) * τ))) := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = A ^ (1 - s) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ Real.rpow_pos_of_pos hA _
  have hmem : ∀ t ∈ Icc 0 T, κ * t ∈ Icc 0 T₀ := fun t ht =>
    ⟨by have := ht.1; positivity, (mul_le_mul_of_nonneg_left ht.2 hκ0.le).trans (hκ ▸ hT₀)⟩
  have hζ : ∀ η : L2 d, InX p s η → ∃ ζ : L2 d, InX p s ζ ∧ η = dilL2 hL ζ := by
    intro η hη
    refine ⟨dilL2 (inv_pos.2 hL) η, hη.dil _, ?_⟩
    exact ((dilLIE hL).apply_symm_apply η).symm
  rw [← hκ]
  refine ⟨fun t ht => ((h.mem _ (hmem t ht)).dil hL).smul _, fun t ht => ?_, fun t ht => ?_,
    fun η hη => ?_, fun η hη t ht => ?_⟩
  · simp only [Sc, norm_smul, norm_dilL2, mul_zero]
    exact mul_le_mul_of_nonneg_left (h.mass _ (hmem t ht)) (norm_nonneg _)
  · simp only [mul_zero]
    rw [hκ, energy_Sc hA hL, energy_Sc hA hL]
    exact mul_le_mul_of_nonneg_left (h.energy _ (hκ ▸ hmem t ht)) (by positivity)
  · obtain ⟨ζ, hζ1, rfl⟩ := hζ η hη
    simp only [hκ, rhs_scale hA hL]
    rw [← hκ]
    have h1 := (h.int ζ hζ1).mono_set (a := 0) (b := T₀) (c := κ * 0) (d := κ * T) (by
      have h0 := hmem T ⟨hT, le_rfl⟩
      rw [mul_zero, uIcc_of_le h0.1, uIcc_of_le (h0.1.trans h0.2)]
      exact Icc_subset_Icc_right h0.2)
    have h2 := h1.comp_mul_left (c := κ)
    rw [mul_div_cancel_left₀ _ hκ0.ne', mul_div_cancel_left₀ _ hκ0.ne'] at h2
    exact (h2.const_mul _).const_mul _
  · obtain ⟨ζ, hζ1, rfl⟩ := hζ η hη
    simp only [hκ, rhs_scale hA hL]
    rw [← hκ, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h1 := h.weak ζ hζ1 _ (hmem t ht)
    have h2 : ((κ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..t, rhs p 1 β γ r s (u (κ * x)) ζ =
        ∫ x in (0 : ℝ)..κ * t, rhs p 1 β γ r s (u x) ζ := by
      have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := t)
        (fun x => rhs p 1 β γ r s (u x) ζ) κ
      rwa [mul_zero, Complex.real_smul] at this
    rw [h2, ← h1, mul_zero, Sc, Sc, inner_smul_right, inner_smul_right, ← dilLIE_apply,
      ← dilLIE_apply, ← dilLIE_apply, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.inner_map_map]
    ring

end ReyesMath.GC03
