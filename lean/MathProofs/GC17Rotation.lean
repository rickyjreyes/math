import MathProofs.GC17RadialDecay
import MathProofs.StrictBinding

/-!
# GC17: rotations and translations of `H²` functions on the Fourier side
-/

open Filter Topology Set MeasureTheory
open scoped FourierTransform RealInnerProductSpace Real
namespace ReyesMath.GC17Rot
open Sobolev Sobolev.H2 StrictBinding GC16Tube GC16EulerLagrange GC17Quartic GC17Radial

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

/-- `φ ↦ φ ∘ R_a` on Schwartz space. -/
noncomputable def rotS (a : ℝ) : SchwartzMap R2 ℂ →L[ℂ] SchwartzMap R2 ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rotE a).toContinuousLinearEquiv

theorem rotS_apply (a : ℝ) (φ : SchwartzMap R2 ℂ) (x : R2) : rotS a φ x = φ (rotE a x) := rfl

/-- `f ↦ f ∘ R_a` on `L²`. -/
noncomputable def rotL2 (a : ℝ) : L2 2 →ₗᵢ[ℂ] L2 2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (rotE a) (rotE a).measurePreserving

theorem coeFn_rotL2 (a : ℝ) (f : L2 2) :
    (rotL2 a f : R2 → ℂ) =ᵐ[volume] fun x => f (rotE a x) :=
  Lp.coeFn_compMeasurePreserving f (rotE a).measurePreserving

theorem toL2_rotS (a : ℝ) (φ : SchwartzMap R2 ℂ) : toL2 (rotS a φ) = rotL2 a (toL2 φ) := by
  apply Lp.ext
  have h3 : (fun x => (toL2 φ : R2 → ℂ) (rotE a x)) =ᵐ[volume] fun x => φ (rotE a x) :=
    (rotE a).measurePreserving.quasiMeasurePreserving.ae_eq_comp (coeFn_toL2 φ)
  filter_upwards [coeFn_toL2 (rotS a φ), coeFn_rotL2 a (toL2 φ), h3] with x h1 h2 h3'
  rw [h1, h2, h3', rotS_apply]

theorem rotE_ev (a : ℝ) : rotE a (ev 0) = Real.cos a • ev 0 + Real.sin a • ev 1 ∧
    rotE a (ev 1) = (-Real.sin a) • ev 0 + Real.cos a • ev 1 := by
  constructor <;> (rw [rotE_apply]; ext i; fin_cases i <;> simp [ev])

/-- The rotation coefficients. -/
noncomputable def rc (a : ℝ) (i : Fin 2) : ℝ := ![Real.cos a, -Real.sin a] i
noncomputable def rs (a : ℝ) (i : Fin 2) : ℝ := ![Real.sin a, Real.cos a] i

theorem dS_rotS (a : ℝ) (i : Fin 2) (ψ : SchwartzMap R2 ℂ) :
    dS i (rotS a ψ) = (rc a i : ℂ) • rotS a (dS 0 ψ) + (rs a i : ℂ) • rotS a (dS 1 ψ) := by
  have h : rotE a (ev i) = rc a i • ev 0 + rs a i • ev 1 := by
    fin_cases i
    · exact (rotE_ev a).1
    · exact (rotE_ev a).2
  ext x
  rw [dS_apply]
  have h1 : ⇑(rotS a ψ) = ⇑ψ ∘ ⇑(rotE a).toContinuousLinearEquiv := rfl
  rw [h1, ContinuousLinearEquiv.comp_right_fderiv]
  change fderiv ℝ (⇑ψ) (rotE a x) (rotE a (ev i)) = _
  rw [h, map_add, map_smul, map_smul]
  rfl

theorem toL2_dS_rotS (a : ℝ) (i : Fin 2) (ψ : SchwartzMap R2 ℂ) : toL2 (dS i (rotS a ψ)) =
    (rc a i : ℂ) • rotL2 a (toL2 (dS 0 ψ)) + (rs a i : ℂ) • rotL2 a (toL2 (dS 1 ψ)) := by
  rw [dS_rotS, map_add, map_smul, map_smul, toL2_rotS, toL2_rotS]

theorem norm_rotE (a : ℝ) (x : R2) : ‖rotE a x‖ = ‖x‖ := (rotE a).norm_map x

theorem qS_rotE (a : ℝ) (ξ : R2) : qS (rotE a ξ) = qS ξ := by simp only [qS, norm_rotE]

theorem fourier_rotS (a : ℝ) (φ : SchwartzMap R2 ℂ) (ξ : R2) :
    𝓕 (⇑(rotS a φ)) ξ = 𝓕 (⇑φ) (rotE a ξ) :=
  Real.fourierIntegral_comp_linearIsometry (rotE a) (⇑φ) ξ

theorem lapS_rotS (a : ℝ) (φ : SchwartzMap R2 ℂ) : lapS (rotS a φ) = rotS a (lapS φ) := by
  refine schwartz_ext_fourier fun ξ => ?_
  rw [fourier_lapS, fourier_rotS, fourier_rotS, fourier_lapS, qS_rotE]

/-- The rotated function `U ∘ R_a` in `H²`. -/
noncomputable def rotU (a : ℝ) (U : H2 2) : H2 2 where
  val := rotL2 a U.val
  grad := fun i => (rc a i : ℂ) • rotL2 a (U.grad 0) + (rs a i : ℂ) • rotL2 a (U.grad 1)
  lap := rotL2 a U.lap
  approx := by
    obtain ⟨φ, h0, h1, h2⟩ := U.approx
    refine ⟨fun n => rotS a (φ n), ?_, fun i => ?_, ?_⟩
    · have h : (fun n => toL2 (rotS a (φ n))) = fun n => rotL2 a (toL2 (φ n)) :=
        funext fun n => toL2_rotS a (φ n)
      rw [h]
      exact ((rotL2 a).continuous.tendsto _).comp h0
    · have h : (fun n => toL2 (dS i (rotS a (φ n)))) = fun n =>
          (rc a i : ℂ) • rotL2 a (toL2 (dS 0 (φ n))) + (rs a i : ℂ) • rotL2 a (toL2 (dS 1 (φ n))) :=
        funext fun n => toL2_dS_rotS a i (φ n)
      rw [h]
      exact ((((rotL2 a).continuous.tendsto _).comp (h1 0)).const_smul _).add
        ((((rotL2 a).continuous.tendsto _).comp (h1 1)).const_smul _)
    · have h : (fun n => toL2 (lapS (rotS a (φ n)))) = fun n => rotL2 a (toL2 (lapS (φ n))) :=
        funext fun n => by rw [lapS_rotS, toL2_rotS]
      rw [h]
      exact ((rotL2 a).continuous.tendsto _).comp h2

theorem M_rotU (a : ℝ) (U : H2 2) : M (rotU a U) = M U := by simp [M, rotU]

theorem T_rotU (a : ℝ) (U : H2 2) : T k (rotU a U) = T k U := by
  unfold T
  simp only [rotU]
  rw [← map_smul, ← map_add, LinearIsometry.norm_map]

theorem integral_rotU (a : ℝ) (U : H2 2) (n : ℕ) :
    ∫ x, ‖(rotU a U).val x‖ ^ n = ∫ x, ‖U.val x‖ ^ n := by
  have h1 : ∫ x, ‖(rotU a U).val x‖ ^ n = ∫ x, ‖U.val (rotE a x)‖ ^ n := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_rotL2 a U.val] with x hx
    simp only [rotU]; rw [hx]
  rw [h1]
  exact (rotE a).measurePreserving.integral_comp (rotE a).toHomeomorph.measurableEmbedding
    (fun x => ‖U.val x‖ ^ n)

theorem energy_rotU (a : ℝ) (U : H2 2) : energy β γ k (rotU a U) = energy β γ k U := by
  have he : ∀ V : H2 2, energy β γ k V = T k V - β / 2 * Q V + γ / 3 * S V := fun _ => rfl
  rw [he, he, T_rotU]
  unfold Q S
  rw [integral_rotU, integral_rotU]

/-! ### Fourier moduli -/

theorem fourierL2_rotL2 (a : ℝ) (f : L2 2) : fourierL2 (rotL2 a f) = rotL2 a (fourierL2 f) := by
  refine denseRange_toL2.induction_on f (isClosed_eq
    (fourierL2.continuous.comp (rotL2 a).continuous)
    ((rotL2 a).continuous.comp fourierL2.continuous)) fun φ => ?_
  rw [← toL2_rotS, fourierL2_toL2, fourierL2_toL2, ← toL2_rotS]
  congr 1
  ext ξ
  rw [coe_fS, rotS_apply, coe_fS, fourier_rotS]

theorem mF_rotU (a : ℝ) (U : H2 2) : ∀ᵐ ξ ∂(volume : Measure R2), mF (rotU a U) ξ = mF U (rotE a ξ) := by
  filter_upwards [coeFn_rotL2 a (fourierL2 U.val)] with ξ hξ
  rw [mF, mF, ← hξ, ← fourierL2_rotL2]
  rfl

theorem fSi_transS (y : R2) (ψ : SchwartzMap R2 ℂ) (ξ : R2) :
    fSi (transS (-y) (fS ψ)) ξ = ch ξ y * ψ ξ := by
  have h1 : ⇑(transS (-y) (fS ψ)) = ⇑(fS ψ) ∘ fun x => x + -y := rfl
  rw [coe_fSi, fourierInv_eq_ch]
  have h2 : ∫ x, ch ξ x * (transS (-y) (fS ψ)) x = ∫ x, ch ξ (x + y) * (fS ψ) x := by
    rw [← integral_add_right_eq_self (fun x => ch ξ x * (transS (-y) (fS ψ)) x) y]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [transS_apply, add_neg_cancel_right]
  rw [h2]
  have h3 : ψ ξ = ∫ x, ch ξ x * (fS ψ) x := by
    rw [← fourierInv_eq_ch, ← coe_fSi, fSi_fS]
  rw [h3, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ch_add]
  ring

theorem fourierL2_transL2_ae (y : R2) (f : L2 2) : ∀ᵐ ξ ∂(volume : Measure R2),
    (fourierL2 (transL2 y f) : R2 → ℂ) ξ = ch ξ y * (fourierL2 f : R2 → ℂ) ξ := by
  have hc : Continuous fun ξ : R2 => ch ξ y := by unfold ch; fun_prop
  refine ae_eq_of_schwartz_pairing (locallyIntegrable_L2 _) ?_
    (fun ψ => integrable_schwartz_mul ψ _) (fun ψ => ?_) (fun ψ => ?_)
  · have h := (locallyIntegrableOn_univ.2 (locallyIntegrable_L2 (fourierL2 f))).continuousOn_mul
      hc.continuousOn isOpen_univ.isLocallyClosed
    exact locallyIntegrableOn_univ.1 h
  · refine (integrable_schwartz_mul (fSi (transS (-y) (fS ψ))) (fourierL2 f)).congr
      (Eventually.of_forall fun ξ => ?_)
    simp only; rw [fSi_transS]; ring
  · have e1 : ∫ ξ, ψ ξ * (ch ξ y * (fourierL2 f : R2 → ℂ) ξ) =
        ∫ ξ, fSi (transS (-y) (fS ψ)) ξ * (fourierL2 f : R2 → ℂ) ξ := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only; rw [fSi_transS]; ring
    rw [e1, integral_mul_fourierL2, integral_mul_fourierL2, fS_fSi]
    have e2 : ∫ x, fS ψ x * (transL2 y f : R2 → ℂ) x = ∫ x, fS ψ x * (f : R2 → ℂ) (x + y) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_transL2 y f] with x hx
      rw [hx]
    rw [e2, ← integral_add_right_eq_self (fun x => (transS (-y) (fS ψ)) x * (f : R2 → ℂ) x) y]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [transS_apply, add_neg_cancel_right]

/-- Phase rotations and translations do not change the Fourier modulus. -/
theorem mF_equiv {c : ℂ} (hc : ‖c‖ = 1) (y : R2) (U : H2 2) :
    ∀ᵐ ξ ∂(volume : Measure R2), mF (smul c (translate y U)) ξ = mF U ξ := by
  have h1 : fourierL2 (smul c (translate y U)).val = c • fourierL2 (transL2 y U.val) := by
    change fourierL2 (c • transL2 y U.val) = _
    exact map_smul _ _ _
  filter_upwards [fourierL2_transL2_ae y U.val, Lp.coeFn_smul c (fourierL2 (transL2 y U.val))]
    with ξ h2 h3
  rw [mF, h1, h3, Pi.smul_apply, smul_eq_mul, h2, norm_mul, norm_mul, hc, norm_ch, one_mul, one_mul]
  rfl

end ReyesMath.GC17Rot
