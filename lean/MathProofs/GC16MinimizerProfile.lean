import MathProofs.GC16EulerLagrange

/-!
# GC16: regular representatives of minimizers with negative multiplier
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate
namespace ReyesMath.GC16EulerLagrange
open Sobolev Sobolev.H2 StrictBinding GC06SpectralMerging GC16Tube

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

/-- Two locally integrable functions with the same Schwartz pairings agree a.e. -/
theorem ae_eq_of_schwartz_pairing {f g : R2 → ℂ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume)
    (hi1 : ∀ χ : SchwartzMap R2 ℂ, Integrable fun x => χ x * f x)
    (hi2 : ∀ χ : SchwartzMap R2 ℂ, Integrable fun x => χ x * g x)
    (h : ∀ χ : SchwartzMap R2 ℂ, ∫ x, χ x * f x = ∫ x, χ x * g x) : f =ᵐ[volume] g := by
  have h := ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg) fun G hG hGc => by
    obtain ⟨χ, hχ⟩ : ∃ χ : SchwartzMap R2 ℂ, ⇑χ = fun x => ((G x : ℝ) : ℂ) :=
      ⟨schwartzOfCompact (fun x => ((G x : ℝ) : ℂ)) (Complex.ofRealCLM.contDiff.comp hG)
        (hGc.comp_left Complex.ofReal_zero), by ext x; rfl⟩
    have hχx : ∀ x, ((G x : ℝ) : ℂ) = χ x := fun x => by rw [hχ]
    have e : (fun x => G x • (f - g) x) = fun x => χ x * f x - χ x * g x := by
      funext x
      rw [Complex.real_smul, hχx, Pi.sub_apply, mul_sub]
    rw [e, integral_sub (hi1 χ) (hi2 χ), h χ, sub_self]
  filter_upwards [h] with x hx using sub_eq_zero.1 hx

theorem fourierInv_eq_neg (g : R2 → ℂ) (x : R2) : 𝓕⁻ g x = 𝓕 g (-x) :=
  Real.fourierIntegralInv_eq_fourierIntegral_neg _ _

theorem continuous_fourierInv {g : R2 → ℂ} (hg : Integrable g) : Continuous (𝓕⁻ g) := by
  rw [show 𝓕⁻ g = fun x => 𝓕 g (-x) from funext (fourierInv_eq_neg g)]
  exact (fourier_continuous hg).comp continuous_neg

theorem norm_fourierInv_le (g : R2 → ℂ) (x : R2) : ‖𝓕⁻ g x‖ ≤ ∫ x, ‖g x‖ := by
  rw [fourierInv_eq_neg]; exact norm_fourier_le _

theorem integrable_schwartz_mul_bdd (χ : SchwartzMap R2 ℂ) {g : R2 → ℂ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) : Integrable fun x => χ x * g x := by
  have h := (χ.integrable (μ := volume)).bdd_mul' (c := C) hg.aestronglyMeasurable
    (Eventually.of_forall hC)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only; rw [mul_comm]

theorem pairing_fourierInv (χ : SchwartzMap R2 ℂ) {g : R2 → ℂ} (hg : Integrable g) :
    ∫ x, χ x * 𝓕⁻ g x = ∫ ξ, fSi χ ξ * g ξ := by
  have hχn : Integrable fun x => χ (-x) := (χ.integrable (μ := volume)).comp_neg
  have h3 := integral_fourier_mul_eq hg hχn
  rw [← integral_neg_eq_self]
  have h4 : ∫ x, χ (-x) * 𝓕⁻ g (-x) = ∫ x, 𝓕 g x * χ (-x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; rw [fourierInv_eq_neg, neg_neg, mul_comm]
  rw [h4, h3]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [mul_comm, coe_fSi, Real.fourierIntegralInv_eq_fourierIntegral_comp_neg]

theorem pairing_symm (χ : SchwartzMap R2 ℂ) (g : L2 2) :
    ∫ x, χ x * (fourierL2.symm g : R2 → ℂ) x = ∫ ξ, fSi χ ξ * (g : R2 → ℂ) ξ := by
  have h := integral_mul_fourierL2 (fSi χ) (fourierL2.symm g)
  have h2 : fourierL2 (fourierL2.symm g) = g := LinearIsometryEquiv.apply_symm_apply _ _
  rw [h2, fS_fSi] at h
  exact h.symm

theorem locallyIntegrable_L2 (g : L2 2) : LocallyIntegrable (g : R2 → ℂ) volume :=
  (Lp.memLp g).locallyIntegrable (by norm_num)

/-- The inverse Plancherel transform is the inverse Fourier integral on `L¹ ∩ L²`. -/
theorem fourierL2_symm_ae (g : L2 2) (hg : Integrable (g : R2 → ℂ)) :
    (fourierL2.symm g : R2 → ℂ) =ᵐ[volume] 𝓕⁻ (g : R2 → ℂ) :=
  ae_eq_of_schwartz_pairing (locallyIntegrable_L2 _)
    (continuous_fourierInv hg).locallyIntegrable
    (fun χ => integrable_schwartz_mul χ _)
    (fun χ => integrable_schwartz_mul_bdd χ (continuous_fourierInv hg) (norm_fourierInv_le _))
    (fun χ => by rw [pairing_symm, pairing_fourierInv χ hg])

theorem sym_eq_qS (k ν : ℝ) (ξ : R2) : sym k ν ξ = (k ^ 2 - qS ξ) ^ 2 + ν ^ 2 := by
  unfold sym qS; ring

/-- The test function whose inverse transform is `sym · ψ`. -/
noncomputable def chiS (k ν : ℝ) (ψ : SchwartzMap R2 ℂ) : SchwartzMap R2 ℂ :=
  AS k (AS k (fS ψ)) + ((ν ^ 2 : ℝ) : ℂ) • fS ψ

theorem fSi_chiS (k ν : ℝ) (ψ : SchwartzMap R2 ℂ) (ξ : R2) :
    fSi (chiS k ν ψ) ξ = (sym k ν ξ : ℂ) * ψ ξ := by
  have h1 : ∀ f : SchwartzMap R2 ℂ, fSi f ξ = 𝓕 (⇑f) (-ξ) := fun f => by
    rw [coe_fSi, fourierInv_eq_neg]
  have h2 : fSi (chiS k ν ψ) ξ =
      fSi (AS k (AS k (fS ψ))) ξ + ((ν ^ 2 : ℝ) : ℂ) * fSi (fS ψ) ξ := by
    simp only [fSi, chiS, map_add, map_smul, SchwartzMap.add_apply, SchwartzMap.smul_apply,
      smul_eq_mul]
  rw [h2, h1 (AS k (AS k (fS ψ))), fourier_AS, fourier_AS, ← h1 (fS ψ), fSi_fS, qS_neg, sym_eq_qS]
  push_cast; ring

theorem conjS_AS (k : ℝ) (f : SchwartzMap R2 ℂ) : conjS (AS k f) = AS k (conjS f) := by
  ext x
  have h1 := congrArg (fun g : SchwartzMap R2 ℂ => g x) (lapS_conjS f)
  simp only [AS, conjS_apply, SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul, map_add,
    map_mul, Complex.conj_ofReal] at h1 ⊢
  rw [h1]

theorem conjS_chiS (k ν : ℝ) (ψ : SchwartzMap R2 ℂ) :
    conjS (chiS k ν ψ) = AS k (AS k (conjS (fS ψ))) + ((ν ^ 2 : ℝ) : ℂ) • conjS (fS ψ) := by
  rw [← conjS_AS, ← conjS_AS]
  ext x
  simp only [chiS, conjS_apply, SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul,
    map_add, map_mul, Complex.conj_ofReal]

theorem nl_eq_neg_fnl (β γ : ℝ) (z : ℂ) : nl β γ z = -fnl β γ z := by
  rw [fnl_eq, nl]; push_cast; ring

/-- The Plancherel form of the Euler-Lagrange equation. -/
theorem fourier_equation {ν : ℝ} (hγ : 0 < γ) (U : H2 2) (hM : 0 < M U)
    (hU : energy β γ k U = Imin β γ k (M U)) (hω : multiplier β γ k U = -ν ^ 2) :
    ∀ᵐ ξ ∂(volume : Measure R2), (sym k ν ξ : ℂ) * (fourierL2 U.val : R2 → ℂ) ξ =
      (fourierL2 (-vl (Fnl β γ (toSp U))) : R2 → ℂ) ξ := by
  refine ae_eq_of_schwartz_pairing ?_ (locallyIntegrable_L2 _) (fun ψ => ?_)
    (fun ψ => integrable_schwartz_mul ψ _) (fun ψ => ?_)
  · have hsc : Continuous fun ξ : R2 => (sym k ν ξ : ℂ) :=
      Complex.continuous_ofReal.comp (sym_continuous k ν)
    have h := (locallyIntegrableOn_univ.2 (locallyIntegrable_L2 (fourierL2 U.val))).continuousOn_mul
      hsc.continuousOn isOpen_univ.isLocallyClosed
    exact locallyIntegrableOn_univ.1 h
  · refine (integrable_schwartz_mul (fSi (chiS k ν ψ)) (fourierL2 U.val)).congr
      (Eventually.of_forall fun ξ => ?_)
    simp only; rw [fSi_chiS]; ring
  · have e1 : ∫ ξ, ψ ξ * ((sym k ν ξ : ℂ) * (fourierL2 U.val : R2 → ℂ) ξ) =
        ∫ ξ, fSi (chiS k ν ψ) ξ * (fourierL2 U.val : R2 → ℂ) ξ := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only; rw [fSi_chiS]; ring
    rw [e1, integral_mul_fourierL2, integral_mul_fourierL2, fS_fSi,
      integral_schwartz_mul_eq_inner, integral_schwartz_mul_eq_inner]
    have hval : U.val = vl (toSp U) := rfl
    have hEL := congrArg (starRingEnd ℂ) (euler_lagrange hγ U hM hU (ιS (conjS (fS ψ))))
    rw [map_add, map_mul, inner_conj_symm, inner_conj_symm, inner_conj_symm, Complex.conj_ofReal,
      hω, Asp_ιS, vl_ιS, ← inner_AS_vl] at hEL
    rw [conjS_chiS, map_add, map_smul, inner_add_left, inner_smul_left, Complex.conj_ofReal, hval,
      inner_neg_right]
    push_cast at hEL ⊢
    linear_combination hEL

/-- **Regular profile of a minimizer with multiplier `-ν²`.** -/
theorem exists_profile {ν : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (hν : 0 < ν) (U : H2 2) (hM : 0 < M U)
    (hU : energy β γ k U = Imin β γ k (M U)) (hω : multiplier β γ k U = -ν ^ 2) :
    ∃ v : R2 → ℂ, IsProfile β γ k ν v ∧ (U.val : R2 → ℂ) =ᵐ[volume] v := by
  set e := toSp U with he
  have hval : U.val = vl e := rfl
  set n : L2 2 := -vl (Fnl β γ e) with hn
  have hnae : (n : R2 → ℂ) =ᵐ[volume] fun x => nl β γ (U.val x) := by
    filter_upwards [Lp.coeFn_neg (vl (Fnl β γ e)), vl_Fnl_ae β γ e] with x h1 h2
    rw [hn, h1, Pi.neg_apply, h2, nl_eq_neg_fnl, hval]
  have hsq : Integrable fun x => ‖U.val x‖ ^ 2 := integrable_sq_val U
  have hnI : Integrable (n : R2 → ℂ) := by
    refine ((hsq.const_mul (β * ‖e‖ + γ * ‖e‖ ^ 3))).mono' (Lp.aestronglyMeasurable n) ?_
    filter_upwards [hnae, ae_norm_vl_le e] with x h1 h2
    rw [h1]
    refine (norm_nl_le hβ hγ.le _).trans ?_
    rw [← hval] at h2
    have h0 := norm_nonneg (U.val x)
    have h3 := pow_le_pow_left₀ h0 h2 3
    have e1 : β * ‖U.val x‖ ≤ β * ‖e‖ := mul_le_mul_of_nonneg_left h2 hβ
    have e2 : γ * ‖U.val x‖ ^ 3 ≤ γ * ‖e‖ ^ 3 := mul_le_mul_of_nonneg_left h3 hγ.le
    calc _ = (β * ‖U.val x‖ + γ * ‖U.val x‖ ^ 3) * ‖U.val x‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hFn := fourierL2_ae_eq_fourier n hnI
  have hg : (fourierL2 U.val : R2 → ℂ) =ᵐ[volume] fun ξ => 𝓕 (n : R2 → ℂ) ξ / (sym k ν ξ : ℂ) := by
    filter_upwards [fourier_equation hγ U hM hU hω, hFn] with ξ h1 h2
    have hs : (sym k ν ξ : ℂ) ≠ 0 := by exact_mod_cast (sym_pos k hν ξ).ne'
    rw [eq_div_iff hs, mul_comm, h1, ← h2]
  have hgI : Integrable fun ξ => 𝓕 (n : R2 → ℂ) ξ / (sym k ν ξ : ℂ) :=
    integrable_div_sym k hν (fourier_continuous hnI) (fun ξ => norm_fourier_le ξ)
  have hUv : (U.val : R2 → ℂ) =ᵐ[volume] syn k ν (𝓕 (n : R2 → ℂ)) := by
    have h1 := fourierL2_symm_ae (fourierL2 U.val) (hgI.congr hg.symm)
    rw [LinearIsometryEquiv.symm_apply_apply] at h1
    refine h1.trans (Eventually.of_forall fun x => ?_)
    rw [syn, Real.fourierIntegralInv_eq', Real.fourierIntegralInv_eq']
    refine integral_congr_ae ?_
    filter_upwards [hg] with ξ hξ
    rw [hξ]
  set v := syn k ν (𝓕 (n : R2 → ℂ)) with hv
  have hvneg : v = fun x => 𝓕 (fun ξ => 𝓕 (n : R2 → ℂ) ξ / (sym k ν ξ : ℂ)) (-x) :=
    funext fun x => Real.fourierIntegralInv_eq_fourierIntegral_neg _ _
  refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, hUv⟩
  · rw [hvneg]; exact (fourier_continuous hgI).comp continuous_neg
  · refine ⟨∫ ξ, ‖𝓕 (n : R2 → ℂ) ξ / (sym k ν ξ : ℂ)‖, integral_nonneg fun _ => norm_nonneg _,
      fun x => ?_⟩
    rw [hvneg]; exact norm_fourier_le _
  · refine hsq.congr ?_
    filter_upwards [hUv] with x hx; rw [hx]
  · have h1 : 𝓕 (n : R2 → ℂ) = 𝓕 fun x => nl β γ (v x) := by
      funext ξ
      rw [Real.fourierIntegral_eq, Real.fourierIntegral_eq]
      refine integral_congr_ae ?_
      filter_upwards [hnae, hUv] with x h2 h3
      rw [h2, h3]
    rw [← h1]

end ReyesMath.GC16EulerLagrange
