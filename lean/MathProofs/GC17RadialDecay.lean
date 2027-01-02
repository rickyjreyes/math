import MathProofs.GC17Quartic
import MathProofs.GC17Oscillation

/-!
# GC17: quartic norms of `H²` functions with radial Fourier modulus

If `|Û|` is rotation invariant and `‖(Δ + k²)U‖² ≤ η⁶ ‖U‖²` with `k ≠ 0`, `0 < η ≤ 1`, then
`‖U‖₄⁴ ≤ C(k) ‖U‖₂⁴ η⁵`.  This beats the exponent attained by anisotropic wave packets.
-/

open Filter Topology Set MeasureTheory
open scoped FourierTransform RealInnerProductSpace Real
namespace ReyesMath.GC17Radial
open Sobolev Sobolev.H2 GC16Tube GC16EulerLagrange GC17Quartic

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {k : ℝ}

/-- The Plancherel transform of `(Δ + k²)u`. -/
theorem fourier_Asp_ae (k : ℝ) (e : Hsp 2) : ∀ᵐ ξ ∂(volume : Measure R2),
    (fourierL2 (Asp k e) : R2 → ℂ) ξ = ((k ^ 2 - qS ξ : ℝ) : ℂ) * (fourierL2 (vl e) : R2 → ℂ) ξ := by
  have hfSi : ∀ (ψ : SchwartzMap R2 ℂ) (ξ : R2),
      fSi (AS k (fS ψ)) ξ = ((k ^ 2 - qS ξ : ℝ) : ℂ) * ψ ξ := by
    intro ψ ξ
    have h1 : ∀ f : SchwartzMap R2 ℂ, fSi f ξ = 𝓕 (⇑f) (-ξ) := fun f => by
      rw [coe_fSi, fourierInv_eq_neg]
    rw [h1 (AS k (fS ψ)), fourier_AS, ← h1 (fS ψ), fSi_fS, qS_neg]
  refine ae_eq_of_schwartz_pairing (locallyIntegrable_L2 _) ?_
    (fun ψ => integrable_schwartz_mul ψ _) (fun ψ => ?_) (fun ψ => ?_)
  · have hsc : Continuous fun ξ : R2 => ((k ^ 2 - qS ξ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.sub continuous_qS)
    have h := (locallyIntegrableOn_univ.2 (locallyIntegrable_L2 (fourierL2 (vl e)))).continuousOn_mul
      hsc.continuousOn isOpen_univ.isLocallyClosed
    exact locallyIntegrableOn_univ.1 h
  · refine (integrable_schwartz_mul (fSi (AS k (fS ψ))) (fourierL2 (vl e))).congr
      (Eventually.of_forall fun ξ => ?_)
    simp only; rw [hfSi]; ring
  · have e1 : ∫ ξ, ψ ξ * (((k ^ 2 - qS ξ : ℝ) : ℂ) * (fourierL2 (vl e) : R2 → ℂ) ξ) =
        ∫ ξ, fSi (AS k (fS ψ)) ξ * (fourierL2 (vl e) : R2 → ℂ) ξ := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only; rw [hfSi]; ring
    rw [e1, integral_mul_fourierL2, integral_mul_fourierL2, fS_fSi,
      integral_schwartz_mul_eq_inner, integral_schwartz_mul_eq_inner, conjS_AS, inner_AS_vl]

/-- `|Û|`. -/
noncomputable def mF (U : H2 2) (ξ : R2) : ℝ := ‖(fourierL2 U.val : R2 → ℂ) ξ‖

theorem mF_nonneg (U : H2 2) (ξ : R2) : 0 ≤ mF U ξ := norm_nonneg _

theorem mF_measurable (U : H2 2) : AEStronglyMeasurable (mF U) volume :=
  (Lp.aestronglyMeasurable _).norm

theorem integrable_mF_sq (U : H2 2) : Integrable fun ξ => mF U ξ ^ 2 := integrable_sq_L2 _

theorem integral_mF_sq (U : H2 2) : ∫ ξ, mF U ξ ^ 2 = M U := by
  unfold mF
  rw [← normSq_eq_integral, LinearIsometryEquiv.norm_map]; rfl

/-- The weighted Plancherel identity. -/
theorem weighted (k δ : ℝ) (U : H2 2) : Integrable (fun ξ => sym k δ ξ * mF U ξ ^ 2) ∧
    ∫ ξ, sym k δ ξ * mF U ξ ^ 2 = T k U + δ ^ 2 * M U := by
  have h1 := integrable_sq_L2 (fourierL2 (Asp k (toSp U)))
  have hT : ∫ ξ, ‖(fourierL2 (Asp k (toSp U)) : R2 → ℂ) ξ‖ ^ 2 = T k U := by
    rw [← normSq_eq_integral, LinearIsometryEquiv.norm_map]; rfl
  have h2 := (integrable_mF_sq U).const_mul (δ ^ 2)
  have hae : (fun ξ => ‖(fourierL2 (Asp k (toSp U)) : R2 → ℂ) ξ‖ ^ 2 + δ ^ 2 * mF U ξ ^ 2) =ᵐ[volume]
      fun ξ => sym k δ ξ * mF U ξ ^ 2 := by
    filter_upwards [fourier_Asp_ae k (toSp U)] with ξ hξ
    have hv : vl (toSp U) = U.val := rfl
    rw [hξ, hv, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, sym_eq_qS, mF]
    ring
  refine ⟨(h1.add h2).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_add h1 h2, integral_const_mul, hT, integral_mF_sq]

theorem integrable_mF (U : H2 2) : Integrable (mF U) := by
  have h1 := (weighted 0 1 U).1
  have h2 := integrable_inv_sym 0 one_pos
  refine (h1.add h2).mono' (mF_measurable U) (Eventually.of_forall fun ξ => ?_)
  have hs := sym_pos 0 one_pos ξ
  have h0 := mF_nonneg U ξ
  rw [Real.norm_of_nonneg h0, Pi.add_apply]
  have h3 : 2 * mF U ξ ≤ sym 0 1 ξ * mF U ξ ^ 2 + (sym 0 1 ξ)⁻¹ := by
    have h4 : 0 ≤ (sym 0 1 ξ)⁻¹ * (sym 0 1 ξ * mF U ξ - 1) ^ 2 := by positivity
    have h5 : (sym 0 1 ξ)⁻¹ * (sym 0 1 ξ * mF U ξ - 1) ^ 2 =
        sym 0 1 ξ * mF U ξ ^ 2 + (sym 0 1 ξ)⁻¹ - 2 * mF U ξ := by
      field_simp; ring
    linarith
  linarith

/-- The function with transform `|Û|`. -/
noncomputable def sv (U : H2 2) (x : R2) : ℂ := 𝓕⁻ (fun ξ => ((mF U ξ : ℝ) : ℂ)) x

/-- The Fourier modulus of `U` is invariant under rotations. -/
def RadialModulus (U : H2 2) : Prop :=
  ∀ a : ℝ, ∀ᵐ ξ ∂(volume : Measure R2), mF U (rotE a ξ) = mF U ξ

/-! ### The angular average -/

/-- The circular kernel. -/
noncomputable def Kr (x ξ : R2) : ℂ := ∫ θ in Ioc (-π) π, ch x (rotE θ ξ)

theorem rotE_apply (a : ℝ) (x : R2) : rotE a x =
    !₂[x 0 * Real.cos a - x 1 * Real.sin a, x 0 * Real.sin a + x 1 * Real.cos a] := rfl

theorem norm_Kr_sq_le (x ξ : R2) : ‖Kr x ξ‖ ^ 2 ≤ 800 / (1 + ‖x‖ * ‖ξ‖) := by
  have h1 : Kr x ξ = ∫ θ in (-π)..π, Complex.exp ((((2 * π * (ξ 0 * x 0 + ξ 1 * x 1)) * Real.cos θ +
      (2 * π * (ξ 0 * x 1 - ξ 1 * x 0)) * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
    rw [Kr, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    simp only [ch]
    congr 3
    rw [rotE_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp
    ring
  rw [h1]
  refine (GC17Osc.circle_integral_sq_le _ _).trans ?_
  have h2 : (2 * π * (ξ 0 * x 0 + ξ 1 * x 1)) ^ 2 + (2 * π * (ξ 0 * x 1 - ξ 1 * x 0)) ^ 2 =
      (2 * π * (‖x‖ * ‖ξ‖)) ^ 2 := by
    have e : (2 * π * (‖x‖ * ‖ξ‖)) ^ 2 = (2 * π) ^ 2 * (‖x‖ ^ 2 * ‖ξ‖ ^ 2) := by ring
    rw [e, normSq_R2, normSq_R2]; ring
  rw [h2, Real.sqrt_sq (by positivity)]
  have h3 : ‖x‖ * ‖ξ‖ ≤ 2 * π * (‖x‖ * ‖ξ‖) := by
    have : 0 ≤ ‖x‖ * ‖ξ‖ := by positivity
    nlinarith [Real.pi_gt_three]
  gcongr

theorem ch_rot_continuous (x : R2) : Continuous fun z : ℝ × R2 => ch x (rotE z.1 z.2) := by
  have h : ∀ z : ℝ × R2, inner ℝ (rotE z.1 z.2) x =
      (z.2 0 * Real.cos z.1 - z.2 1 * Real.sin z.1) * x 0 +
        (z.2 0 * Real.sin z.1 + z.2 1 * Real.cos z.1) * x 1 := by
    intro z
    rw [rotE_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp
    ring
  unfold ch
  simp_rw [h]
  fun_prop

theorem sv_average {U : H2 2} (hU : RadialModulus U) (x : R2) :
    ((2 * π : ℝ) : ℂ) * sv U x = ∫ ξ, ((mF U ξ : ℝ) : ℂ) * Kr x ξ := by
  have h1 : ∀ θ : ℝ, sv U x = ∫ ξ, ((mF U ξ : ℝ) : ℂ) * ch x (rotE θ ξ) := by
    intro θ
    rw [sv, fourierInv_eq_ch]
    rw [← (rotE θ).measurePreserving.integral_comp (rotE θ).toHomeomorph.measurableEmbedding]
    refine integral_congr_ae ?_
    filter_upwards [hU θ] with ξ hξ
    rw [hξ, mul_comm]
  have h2 := swap_kernel (μ := (volume : Measure ℝ).restrict (Ioc (-π) π))
    (ν := (volume : Measure R2)) (g := fun _ : ℝ => (1 : ℂ)) (F := fun ξ => ((mF U ξ : ℝ) : ℂ))
    (c := fun θ ξ => ch x (rotE θ ξ)) (integrable_const 1) (integrable_mF U).ofReal
    (ch_rot_continuous x).measurable.aestronglyMeasurable fun _ _ => (norm_ch _ _).le
  have h3 : ∀ θ : ℝ, ∫ ξ, ch x (rotE θ ξ) * ((mF U ξ : ℝ) : ℂ) = sv U x := by
    intro θ
    rw [h1 θ]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only; ring
  simp_rw [h3, one_mul] at h2
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos]),
    Complex.real_smul] at h2
  rw [show (2 * π : ℝ) = π - -π by ring, h2]
  rfl

/-! ### The radial integral -/

theorem integrable_lorentz {δ : ℝ} (hδ : 0 < δ) (κ : ℝ) :
    Integrable (fun r : ℝ => (δ ^ 2 + (2 * π * r - κ) ^ 2)⁻¹) ∧
      ∫ r : ℝ, (δ ^ 2 + (2 * π * r - κ) ^ 2)⁻¹ = 1 / (2 * δ) := by
  have hπ := Real.pi_pos
  have hc : (2 * π / δ) ≠ 0 := by positivity
  have h1 : (fun r : ℝ => (δ ^ 2 + (2 * π * r - κ) ^ 2)⁻¹) =
      fun r : ℝ => δ⁻¹ ^ 2 * (fun t : ℝ => (1 + (t - κ / δ) ^ 2)⁻¹) ((2 * π / δ) * r) := by
    funext r
    have : δ ^ 2 + (2 * π * r - κ) ^ 2 = δ ^ 2 * (1 + (2 * π / δ * r - κ / δ) ^ 2) := by
      field_simp
    rw [this, mul_inv, inv_pow]
  have h2 : Integrable fun t : ℝ => (1 + (t - κ / δ) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_sub_right (κ / δ)
  have h3 : ∫ t : ℝ, (1 + (t - κ / δ) ^ 2)⁻¹ = π := by
    rw [integral_sub_right_eq_self (fun t : ℝ => (1 + t ^ 2)⁻¹), integral_univ_inv_one_add_sq]
  rw [h1]
  refine ⟨(h2.comp_mul_left' hc).const_mul _, ?_⟩
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun t : ℝ => (1 + (t - κ / δ) ^ 2)⁻¹) (2 * π / δ), h3, smul_eq_mul,
    abs_of_pos (by positivity)]
  field_simp

set_option maxHeartbeats 1000000 in
/-- The algebraic comparison of the radial weight with a Lorentzian. -/
theorem weight_compare (hk : k ≠ 0) : ∃ A : ℝ, 0 < A ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ r : ℝ, 0 ≤ r →
    (1 + r) * (δ ^ 2 + (2 * π * r - |k|) ^ 2) ≤
      A * (((2 * π) ^ 2 * r ^ 2 - k ^ 2) ^ 2 + δ ^ 2) := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = |k| := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ abs_pos.2 hk
  have hk2 : k ^ 2 = κ ^ 2 := by rw [hκ, sq_abs]
  refine ⟨(2 + 2 * κ) * (1 + 1 / κ ^ 2) + 2 * (1 / κ + 1 / κ ^ 2), by positivity, ?_⟩
  intro δ hδ hδ1 r hr
  rw [← hκ, hk2]
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * π * r - κ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = 2 * π * r + κ := ⟨_, rfl⟩
  have hpk : κ ≤ p := by rw [hp]; nlinarith [Real.pi_pos]
  have hp0 : 0 < p := by linarith
  have hrp : 1 + r ≤ 1 + p := by rw [hp]; nlinarith [Real.pi_gt_three]
  have e1 : ((2 * π) ^ 2 * r ^ 2 - κ ^ 2) = t * p := by rw [ht, hp]; ring
  rw [← ht, e1]
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hp2 : 1 ≤ p ^ 2 / κ ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_pow_left₀ hκ0.le hpk 2
  have hp1 : 1 ≤ p / κ := by rw [le_div_iff₀ hκ0]; linarith
  have h0 : 0 ≤ δ ^ 2 + t ^ 2 := by positivity
  have hS : (1 + r) * (δ ^ 2 + t ^ 2) ≤ (1 + p) * (δ ^ 2 + t ^ 2) :=
    mul_le_mul_of_nonneg_right hrp h0
  refine hS.trans ?_
  by_cases h : t ≤ 1
  · have hpt : p = t + 2 * κ := by rw [hp, ht]; ring
    have h1 : 1 + p ≤ 2 + 2 * κ := by rw [hpt]; linarith
    have h2 : δ ^ 2 + t ^ 2 ≤ (1 + 1 / κ ^ 2) * ((t * p) ^ 2 + δ ^ 2) := by
      have h3 : t ^ 2 ≤ 1 / κ ^ 2 * (t * p) ^ 2 := by
        rw [mul_pow, show 1 / κ ^ 2 * (t ^ 2 * p ^ 2) = t ^ 2 * (p ^ 2 / κ ^ 2) by ring]
        nlinarith [sq_nonneg t]
      have h4 : 0 ≤ 1 / κ ^ 2 * δ ^ 2 := by positivity
      nlinarith [sq_nonneg (t * p)]
    calc (1 + p) * (δ ^ 2 + t ^ 2) ≤ (2 + 2 * κ) * ((1 + 1 / κ ^ 2) * ((t * p) ^ 2 + δ ^ 2)) :=
          mul_le_mul h1 h2 h0 (by linarith)
      _ ≤ _ := by
          have : 0 ≤ 2 * (1 / κ + 1 / κ ^ 2) * ((t * p) ^ 2 + δ ^ 2) := by positivity
          nlinarith
  · push_neg at h
    have h1 : δ ^ 2 + t ^ 2 ≤ 2 * t ^ 2 := by nlinarith
    have h2 : 1 + p ≤ (1 / κ + 1 / κ ^ 2) * p ^ 2 := by
      have h3 : p ≤ 1 / κ * p ^ 2 := by
        rw [show 1 / κ * p ^ 2 = p * (p / κ) by ring]; nlinarith
      have h4 : 1 / κ ^ 2 * p ^ 2 = p ^ 2 / κ ^ 2 := by ring
      nlinarith
    calc (1 + p) * (δ ^ 2 + t ^ 2) ≤ ((1 / κ + 1 / κ ^ 2) * p ^ 2) * (2 * t ^ 2) :=
          mul_le_mul h2 h1 h0 (by positivity)
      _ = 2 * (1 / κ + 1 / κ ^ 2) * (t * p) ^ 2 := by ring
      _ ≤ _ := by
          have : 0 ≤ (2 + 2 * κ) * (1 + 1 / κ ^ 2) * ((t * p) ^ 2 + δ ^ 2) := by positivity
          have : 0 ≤ 2 * (1 / κ + 1 / κ ^ 2) * δ ^ 2 := by positivity
          nlinarith

theorem radial_integral_le (hk : k ≠ 0) : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ ρ : ℝ, 0 ≤ ρ →
    Integrable (fun ξ : R2 => (sym k δ ξ)⁻¹ * (1 + ρ * ‖ξ‖)⁻¹) ∧
    ∫ ξ : R2, (sym k δ ξ)⁻¹ * (1 + ρ * ‖ξ‖)⁻¹ ≤ C / (δ * (1 + ρ)) := by
  obtain ⟨A, hA, hcmp⟩ := weight_compare hk
  obtain ⟨V, hV⟩ : ∃ V, V = (volume : Measure R2).real (Metric.ball 0 1) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ measureReal_nonneg
  refine ⟨V * A + 1, by positivity, fun δ hδ hδ1 ρ hρ => ?_⟩
  have hint : Integrable fun ξ : R2 => (sym k δ ξ)⁻¹ * (1 + ρ * ‖ξ‖)⁻¹ := by
    refine (integrable_inv_sym k hδ).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      exact ((sym_continuous k δ).inv₀ fun ξ => (sym_pos k hδ ξ).ne').mul
        ((continuous_const.add (continuous_const.mul continuous_norm)).inv₀ fun ξ =>
          (by positivity : (0 : ℝ) < 1 + ρ * ‖ξ‖).ne')
    · have h1 := inv_pos.2 (sym_pos k hδ ξ)
      have h2 : (1 : ℝ) ≤ 1 + ρ * ‖ξ‖ := by nlinarith [mul_nonneg hρ (norm_nonneg ξ)]
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right h1.le (inv_le_one_of_one_le₀ h2)
  refine ⟨hint, ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun r =>
      (((2 * π) ^ 2 * r ^ 2 - k ^ 2) ^ 2 + δ ^ 2)⁻¹ * (1 + ρ * r)⁻¹ := ⟨_, rfl⟩
  have h1 : ∫ ξ : R2, (sym k δ ξ)⁻¹ * (1 + ρ * ‖ξ‖)⁻¹ = ∫ ξ : R2, g ‖ξ‖ := by rw [hg]; rfl
  rw [h1, integral_fun_norm_addHaar, finrank_euclideanSpace_fin, ← hV]
  have hL := integrable_lorentz hδ |k|
  have hpt : ∀ r ∈ Ioi (0 : ℝ), r ^ (2 - 1) • g r ≤
      A / (1 + ρ) * (δ ^ 2 + (2 * π * r - |k|) ^ 2)⁻¹ := by
    intro r hr
    have hr0 : 0 < r := hr
    have hw : 0 < ((2 * π) ^ 2 * r ^ 2 - k ^ 2) ^ 2 + δ ^ 2 := by positivity
    have hl : 0 < δ ^ 2 + (2 * π * r - |k|) ^ 2 := by positivity
    have h2 := hcmp δ hδ hδ1 r hr0.le
    have h3 : r * (1 + ρ) ≤ (1 + r) * (1 + ρ * r) := by
      have : 0 ≤ ρ * r * r := by positivity
      nlinarith
    rw [hg, pow_one, smul_eq_mul]
    simp only
    rw [show r * ((((2 * π) ^ 2 * r ^ 2 - k ^ 2) ^ 2 + δ ^ 2)⁻¹ * (1 + ρ * r)⁻¹) =
        r / ((((2 * π) ^ 2 * r ^ 2 - k ^ 2) ^ 2 + δ ^ 2) * (1 + ρ * r)) by
          rw [div_eq_mul_inv, mul_inv],
      show A / (1 + ρ) * (δ ^ 2 + (2 * π * r - |k|) ^ 2)⁻¹ =
        A / ((1 + ρ) * (δ ^ 2 + (2 * π * r - |k|) ^ 2)) by
          rw [div_mul_eq_div_div, div_eq_mul_inv (A / (1 + ρ))],
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc r * ((1 + ρ) * (δ ^ 2 + (2 * π * r - |k|) ^ 2))
        = (r * (1 + ρ)) * (δ ^ 2 + (2 * π * r - |k|) ^ 2) := by ring
      _ ≤ ((1 + r) * (1 + ρ * r)) * (δ ^ 2 + (2 * π * r - |k|) ^ 2) := by gcongr
      _ = ((1 + r) * (δ ^ 2 + (2 * π * r - |k|) ^ 2)) * (1 + ρ * r) := by ring
      _ ≤ (A * (((2 * π) ^ 2 * r ^ 2 - k ^ 2) ^ 2 + δ ^ 2)) * (1 + ρ * r) := by gcongr
      _ = _ := by ring
  have h4 : ∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • g r ≤ A / (1 + ρ) * (1 / (2 * δ)) := by
    rw [← hL.2, ← integral_const_mul]
    have h5 : ∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • g r ≤
        ∫ r in Ioi (0 : ℝ), A / (1 + ρ) * (δ ^ 2 + (2 * π * r - |k|) ^ 2)⁻¹ := by
      refine integral_mono_of_nonneg ?_ (hL.1.const_mul _).integrableOn ?_
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
        have hr0 : 0 < r := hr
        simp only [Pi.zero_apply, hg, smul_eq_mul]
        positivity
      · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hpt)
    refine h5.trans (setIntegral_le_integral (hL.1.const_mul _)
      (Eventually.of_forall fun r => by simp only [Pi.zero_apply]; positivity))
  rw [nsmul_eq_mul, smul_eq_mul]
  calc ((2 : ℕ) : ℝ) * (V * ∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • g r)
      ≤ ((2 : ℕ) : ℝ) * (V * (A / (1 + ρ) * (1 / (2 * δ)))) := by gcongr
    _ = V * A / (δ * (1 + ρ)) := by push_cast; field_simp
    _ ≤ (V * A + 1) / (δ * (1 + ρ)) := by gcongr; linarith

/-! ### Pointwise decay and the quartic norm -/

theorem sv_sq_le (hk : k ≠ 0) : ∃ C : ℝ, 0 < C ∧ ∀ U : H2 2, RadialModulus U →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → T k U ≤ δ ^ 2 * M U → ∀ x : R2,
      ‖sv U x‖ ^ 2 ≤ C * δ * M U / (1 + ‖x‖) := by
  obtain ⟨C, hC, hrad⟩ := radial_integral_le hk
  refine ⟨1600 * C, by positivity, fun U hU δ hδ hδ1 hT x => ?_⟩
  obtain ⟨hI, hIle⟩ := hrad δ hδ hδ1 ‖x‖ (norm_nonneg x)
  obtain ⟨hW, hWe⟩ := weighted k δ U
  have hM := M_nonneg U
  have h1 : (2 * π * ‖sv U x‖) ^ 2 ≤ (∫ ξ, sym k δ ξ * mF U ξ ^ 2) *
      (800 * ∫ ξ : R2, (sym k δ ξ)⁻¹ * (1 + ‖x‖ * ‖ξ‖)⁻¹) := by
    refine sq_le_of_forall_amgm (by positivity) ?_ ?_ fun t ht => ?_
    · exact integral_nonneg fun ξ => mul_nonneg (sym_pos k hδ ξ).le (sq_nonneg _)
    · refine mul_nonneg (by norm_num) (integral_nonneg fun ξ => ?_)
      have := inv_pos.2 (sym_pos k hδ ξ)
      positivity
    · have h2 : 2 * π * ‖sv U x‖ = ‖∫ ξ, ((mF U ξ : ℝ) : ℂ) * Kr x ξ‖ := by
        rw [← sv_average hU x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [h2]
      have h3 : Integrable fun ξ : R2 => (t * (sym k δ ξ * mF U ξ ^ 2) +
          800 / t * ((sym k δ ξ)⁻¹ * (1 + ‖x‖ * ‖ξ‖)⁻¹)) / 2 :=
        ((hW.const_mul t).add (hI.const_mul (800 / t))).div_const 2
      refine (norm_integral_le_of_norm_le h3 (Eventually.of_forall fun ξ => ?_)).trans (le_of_eq ?_)
      · have hs := sym_pos k hδ ξ
        have h4 := norm_Kr_sq_le x ξ
        have h5 : 0 < 1 + ‖x‖ * ‖ξ‖ := by positivity
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mF_nonneg U ξ)]
        have h6 : 0 ≤ (t * sym k δ ξ * mF U ξ - ‖Kr x ξ‖) ^ 2 / (t * sym k δ ξ) := by positivity
        have h7 : (t * sym k δ ξ * mF U ξ - ‖Kr x ξ‖) ^ 2 / (t * sym k δ ξ) =
            t * (sym k δ ξ * mF U ξ ^ 2) + ‖Kr x ξ‖ ^ 2 / (t * sym k δ ξ) -
              2 * (mF U ξ * ‖Kr x ξ‖) := by
          field_simp; ring
        have h8 : ‖Kr x ξ‖ ^ 2 / (t * sym k δ ξ) ≤
            800 / t * ((sym k δ ξ)⁻¹ * (1 + ‖x‖ * ‖ξ‖)⁻¹) := by
          calc ‖Kr x ξ‖ ^ 2 / (t * sym k δ ξ) ≤ 800 / (1 + ‖x‖ * ‖ξ‖) / (t * sym k δ ξ) := by
                gcongr
            _ = _ := by field_simp
        linarith
      · rw [integral_div, integral_add (hW.const_mul t) (hI.const_mul (800 / t)),
          integral_const_mul, integral_const_mul]
        ring
  have h2 : (2 * π * ‖sv U x‖) ^ 2 ≤ (2 * δ ^ 2 * M U) * (800 * (C / (δ * (1 + ‖x‖)))) := by
    refine h1.trans ?_
    have h3 : 0 ≤ ∫ ξ : R2, (sym k δ ξ)⁻¹ * (1 + ‖x‖ * ‖ξ‖)⁻¹ := integral_nonneg fun ξ => by
      have := inv_pos.2 (sym_pos k hδ ξ)
      positivity
    refine mul_le_mul ?_ (by linarith) (by positivity) (by positivity)
    rw [hWe]; linarith
  have h3 : (2 * δ ^ 2 * M U) * (800 * (C / (δ * (1 + ‖x‖)))) = 1600 * C * δ * M U / (1 + ‖x‖) := by
    field_simp; ring
  rw [h3] at h2
  have h4 : ‖sv U x‖ ^ 2 ≤ (2 * π * ‖sv U x‖) ^ 2 := by
    have : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
    have h5 : ‖sv U x‖ ≤ 2 * π * ‖sv U x‖ := by nlinarith [norm_nonneg (sv U x)]
    exact pow_le_pow_left₀ (norm_nonneg _) h5 2
  linarith

theorem sv_mass (U : H2 2) : Integrable (fun x => ‖sv U x‖ ^ 2) ∧ ∫ x, ‖sv U x‖ ^ 2 = M U := by
  have hmem : MemLp (fun ξ => ((mF U ξ : ℝ) : ℂ)) 2 (volume : Measure R2) := by
    have h := (Lp.memLp (fourierL2 U.val)).norm
    exact h.ofReal
  obtain ⟨G, hG⟩ : ∃ G : L2 2, G = hmem.toLp := ⟨_, rfl⟩
  have hGae : (G : R2 → ℂ) =ᵐ[volume] fun ξ => ((mF U ξ : ℝ) : ℂ) := by rw [hG]; exact hmem.coeFn_toLp
  have hGi : Integrable (G : R2 → ℂ) := (integrable_mF U).ofReal.congr hGae.symm
  have h1 : (fourierL2.symm G : R2 → ℂ) =ᵐ[volume] sv U := by
    refine (fourierL2_symm_ae G hGi).trans (Eventually.of_forall fun x => ?_)
    simp only [sv]
    rw [Real.fourierIntegralInv_eq', Real.fourierIntegralInv_eq']
    refine integral_congr_ae ?_
    filter_upwards [hGae] with ξ hξ
    rw [hξ]
  have h2 := integrable_sq_L2 (fourierL2.symm G)
  have h3 : (fun x => ‖(fourierL2.symm G : R2 → ℂ) x‖ ^ 2) =ᵐ[volume] fun x => ‖sv U x‖ ^ 2 := by
    filter_upwards [h1] with x hx
    rw [hx]
  refine ⟨h2.congr h3, ?_⟩
  rw [← integral_congr_ae h3, ← normSq_eq_integral, LinearIsometryEquiv.norm_map,
    normSq_eq_integral, ← integral_mF_sq]
  refine integral_congr_ae ?_
  filter_upwards [hGae] with ξ hξ
  rw [hξ, Complex.norm_real, Real.norm_of_nonneg (mF_nonneg U ξ)]

theorem integrable_sv_four (U : H2 2) : Integrable fun x => ‖sv U x‖ ^ 4 := by
  have hc : Continuous (sv U) := continuous_fourierInv (integrable_mF U).ofReal
  have hb : ∀ x, ‖sv U x‖ ≤ ∫ ξ, ‖((mF U ξ : ℝ) : ℂ)‖ := norm_fourierInv_le _
  refine ((sv_mass U).1.const_mul ((∫ ξ, ‖((mF U ξ : ℝ) : ℂ)‖) ^ 2)).mono'
    (hc.norm.pow 4).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), show ‖sv U x‖ ^ 4 = ‖sv U x‖ ^ 2 * ‖sv U x‖ ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2) (sq_nonneg _)

theorem Q_le_sv (U : H2 2) : Q U ≤ ∫ x, ‖sv U x‖ ^ 4 := by
  have hf : Integrable (fourierL2 U.val : R2 → ℂ) := by
    refine (integrable_mF U).mono (Lp.aestronglyMeasurable _) (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mF_nonneg U ξ)]; rfl
  have h1 : (U.val : R2 → ℂ) =ᵐ[volume] 𝓕⁻ (fourierL2 U.val : R2 → ℂ) := by
    have h := fourierL2_symm_ae (fourierL2 U.val) hf
    rwa [LinearIsometryEquiv.symm_apply_apply] at h
  have h2 : (fun x => ‖U.val x‖ ^ 4) =ᵐ[volume]
      fun x => ‖𝓕⁻ (fourierL2 U.val : R2 → ℂ) x‖ ^ 4 := by
    filter_upwards [h1] with x hx
    rw [hx]
  have h3 : Q U = ∫ x, ‖𝓕⁻ (fourierL2 U.val : R2 → ℂ) x‖ ^ 4 := integral_congr_ae h2
  rw [h3]
  exact quartic_le hf ((integrable_Q U).congr h2) (integrable_sv_four U)

/-- **Quartic bound for radial Fourier moduli.** -/
theorem radial_quartic (hk : k ≠ 0) : ∃ C : ℝ, 0 < C ∧ ∀ U : H2 2, 0 < M U → RadialModulus U →
    ∀ η : ℝ, 0 < η → η ≤ 1 → T k U ≤ η ^ 6 * M U → Q U ≤ C * M U ^ 2 * η ^ 5 := by
  obtain ⟨C, hC, hsv⟩ := sv_sq_le hk
  obtain ⟨B, hB, hB3⟩ : ∃ B : ℝ, 0 < B ∧ B ^ 3 = C :=
    ⟨C ^ ((3 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow hC.le (by norm_num)⟩
  have hJ : Integrable fun x : R2 => (1 + ‖x‖) ^ (-(5 / 2) : ℝ) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  obtain ⟨J, hJe⟩ : ∃ J, J = ∫ x : R2, (1 + ‖x‖) ^ (-(5 / 2) : ℝ) := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := hJe ▸ integral_nonneg fun x => by positivity
  refine ⟨B ^ 5 * (1 + J), by positivity, fun U hM hU η hη hη1 hT => ?_⟩
  refine (Q_le_sv U).trans ?_
  have hpt : ∀ x : R2, ‖sv U x‖ ^ 4 ≤
      B ^ 5 * η ^ 5 * M U * ‖sv U x‖ ^ 2 + B ^ 5 * η ^ 5 * M U ^ 2 * (1 + ‖x‖) ^ (-(5 / 2) : ℝ) := by
    intro x
    have hy : 0 < 1 + ‖x‖ := by positivity
    have h1 := hsv U hU (η ^ 3) (by positivity) (pow_le_one₀ hη.le hη1)
      (by rw [← pow_mul]; exact hT) x
    obtain ⟨p, hp⟩ : ∃ p, p = ‖sv U x‖ ^ 2 / M U := ⟨_, rfl⟩
    have hp0 : 0 ≤ p := by rw [hp]; positivity
    obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 3 = p :=
      ⟨p ^ ((3 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow hp0 (by norm_num)⟩
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (1 + ‖x‖) ^ (-(1 / 6) : ℝ) := ⟨_, rfl⟩
    have hτ0 : 0 < τ := hτ ▸ Real.rpow_pos_of_pos hy _
    have hτ6 : τ ^ 6 = (1 + ‖x‖)⁻¹ := by
      rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
      norm_num
      exact Real.rpow_neg_one _
    have hτ15 : τ ^ 15 = (1 + ‖x‖) ^ (-(5 / 2) : ℝ) := by
      rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
      norm_num
    have hpb : p ≤ (B * η * τ ^ 2) ^ 3 := by
      rw [hp, div_le_iff₀ hM]
      have e : (B * η * τ ^ 2) ^ 3 * M U = B ^ 3 * η ^ 3 * M U * τ ^ 6 := by ring
      rw [e, hB3, hτ6, ← div_eq_mul_inv]
      exact h1
    have hsb : s ≤ B * η * τ ^ 2 := by
      rw [← hs] at hpb
      exact (pow_le_pow_iff_left₀ hs0 (by positivity) three_ne_zero).1 hpb
    have hs5 : s ^ 5 ≤ B ^ 5 * η ^ 5 * τ ^ 10 := by
      calc s ^ 5 ≤ (B * η * τ ^ 2) ^ 5 := pow_le_pow_left₀ hs0 hsb 5
        _ = _ := by ring
    have hamgm : s * τ ^ 10 ≤ s ^ 3 + τ ^ 15 := by
      obtain ⟨σ, hσ⟩ : ∃ σ, σ = τ ^ 5 := ⟨_, rfl⟩
      have hσ0 : 0 < σ := by rw [hσ]; positivity
      rw [show τ ^ 10 = σ ^ 2 by rw [hσ]; ring, show τ ^ 15 = σ ^ 3 by rw [hσ]; ring]
      have h2 : 0 ≤ (s - σ) ^ 2 * (s + 2 * σ) := by positivity
      have h3 : (s - σ) ^ 2 * (s + 2 * σ) = s ^ 3 + 2 * σ ^ 3 - 3 * (s * σ ^ 2) := by ring
      have h4 : 0 ≤ s ^ 3 := by positivity
      have h5 : 0 ≤ σ ^ 3 := by positivity
      linarith
    have hp2 : p ^ 2 ≤ B ^ 5 * η ^ 5 * (p + τ ^ 15) := by
      calc p ^ 2 = s * s ^ 5 := by rw [← hs]; ring
        _ ≤ s * (B ^ 5 * η ^ 5 * τ ^ 10) := mul_le_mul_of_nonneg_left hs5 hs0
        _ = B ^ 5 * η ^ 5 * (s * τ ^ 10) := by ring
        _ ≤ B ^ 5 * η ^ 5 * (s ^ 3 + τ ^ 15) := by gcongr
        _ = _ := by rw [hs]
    have h4 : ‖sv U x‖ ^ 2 = M U * p := by rw [hp]; field_simp
    rw [show ‖sv U x‖ ^ 4 = (‖sv U x‖ ^ 2) ^ 2 by ring, h4, ← hτ15]
    calc (M U * p) ^ 2 = M U ^ 2 * p ^ 2 := by ring
      _ ≤ M U ^ 2 * (B ^ 5 * η ^ 5 * (p + τ ^ 15)) := by gcongr
      _ = _ := by ring
  have hi1 := (sv_mass U).1.const_mul (B ^ 5 * η ^ 5 * M U)
  have hi2 := hJ.const_mul (B ^ 5 * η ^ 5 * M U ^ 2)
  refine (integral_mono (integrable_sv_four U) (hi1.add hi2) hpt).trans (le_of_eq ?_)
  rw [integral_add' hi1 hi2, integral_const_mul, integral_const_mul, (sv_mass U).2, ← hJe]
  ring

end ReyesMath.GC17Radial
