import MathProofs.GC03Renorm

/-!
# Distributional solutions and the renormalized identity

`DistSol p δ β γ r s T u₀ u` is the weakest reasonable notion of solution on `[0,T]`: `u(t) ∈ L²`,
`|u|^s ∈ L¹(0,T; L¹_loc)`, and for every test function `η` the equation tested with `η` holds for
almost every time.  No energy, no continuity in time and no Sobolev bound is part of the definition.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- Distributional solutions on `[0,T]` of `i u_t = δ(-Δ)^p u - β|u|^{r-1}u + γ|u|^{s-1}u` with
initial datum `u₀`. -/
structure DistSol (p : ℕ) (δ β γ r s T : ℝ) (u₀ : L2 d) (u : ℝ → L2 d) : Prop where
  loc : ∀ R : ℝ, ∃ g : ℝ → ℝ, IntegrableOn g (Icc 0 T) ∧ ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
    IntegrableOn (fun x => ‖u t x‖ ^ s) (Metric.ball (0 : Rd) R) ∧
      ∫ x in Metric.ball (0 : Rd) R, ‖u t x‖ ^ s ≤ g t
  int : ∀ η : SchwartzMap Rd ℂ, HasCompactSupport η →
    IntegrableOn (fun t => rhs p δ β γ r s (u t) (toL2 η)) (Icc 0 T)
  weak : ∀ η : SchwartzMap Rd ℂ, HasCompactSupport η → ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
    inner ℂ (toL2 η) (u t) - inner ℂ (toL2 η) u₀ =
      ∫ τ in (0 : ℝ)..t, rhs p δ β γ r s (u τ) (toL2 η)

theorem DistSol.restrict {p : ℕ} {δ β γ r s T T' : ℝ} {u₀ : L2 d} {u : ℝ → L2 d}
    (h : DistSol p δ β γ r s T u₀ u) (hT : T' ≤ T) : DistSol p δ β γ r s T' u₀ u where
  loc R := by
    obtain ⟨g, hg1, hg2⟩ := h.loc R
    exact ⟨g, hg1.mono_set (Icc_subset_Icc_right hT),
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hT) hg2⟩
  int η hη := (h.int η hη).mono_set (Icc_subset_Icc_right hT)
  weak η hη := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hT) (h.weak η hη)

/-- The local integrability, for almost every time and all balls at once. -/
theorem DistSol.loc_all {p : ℕ} {δ β γ r s T : ℝ} {u₀ : L2 d} {u : ℝ → L2 d}
    (h : DistSol p δ β γ r s T u₀ u) : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ R : ℝ,
      IntegrableOn (fun x => ‖u t x‖ ^ s) (Metric.ball (0 : Rd) R) := by
  have h1 : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ k : ℕ,
      IntegrableOn (fun x => ‖u t x‖ ^ s) (Metric.ball (0 : Rd) k) :=
    ae_all_iff.2 fun k => by
      obtain ⟨g, -, hg⟩ := h.loc k
      filter_upwards [hg] with t ht using ht.1
  filter_upwards [h1] with t ht R
  obtain ⟨k, hk⟩ := exists_nat_ge R
  exact (ht k).mono_set (Metric.ball_subset_ball hk)

/-! ### The identity for the mollified solution -/

/-- The mollified right-hand side. -/
theorem rhs_rx (p n : ℕ) (δ β γ r s : ℝ) (f : L2 d) (x : Rd) :
    rhs p δ β γ r s f (toL2 (rx n x)) =
      -I * ((δ : ℂ) * form p f (toL2 (rx n x)) + mo n (fun y => Fnl β γ r s (f y)) x) := by
  rw [rhs, pr_rx]

theorem continuous_form_rx {p : ℕ} (n : ℕ) (f : L2 d)
    (h0 : Integrable fun ξ => freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS (r0 (d := d) n) ξ‖)) :
    Continuous fun x => form p f (toL2 (rx n x)) := by
  simp only [form_rx]
  refine continuous_of_dominated (fun x => ?_) (fun x => Eventually.of_forall fun ξ => ?_) h0
    (Eventually.of_forall fun ξ => ?_)
  · refine ((Complex.continuous_ofReal.comp (continuous_freq.pow _)).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable (fourierL2 f)).mul ?_)
    exact ((continuous_phase x).mul (Complex.continuous_conj.comp (fS (r0 n)).continuous)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (freq_nonneg _) _)]
    have h1 := norm_phase x ξ
    have h2 := pow_nonneg (freq_nonneg ξ) (2 * p)
    have h3 : ‖phase x ξ‖ * ‖fS (r0 n) ξ‖ ≤ ‖fS (r0 n) ξ‖ := mul_le_of_le_one_left (norm_nonneg _) h1
    gcongr
  · have : Continuous fun x : Rd => phase x ξ :=
      continuous_induced_dom.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
    exact continuous_const.mul (continuous_const.mul (this.mul continuous_const))

theorem norm_form_rx_le {p : ℕ} (n : ℕ) (f : L2 d) (x : Rd)
    (h0 : Integrable fun ξ => freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS (r0 (d := d) n) ξ‖)) :
    ‖form p f (toL2 (rx n x))‖ ≤ ∫ ξ, freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS (r0 (d := d) n) ξ‖) := by
  rw [form_rx]
  refine norm_integral_le_of_norm_le h0 (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (freq_nonneg _) _)]
  have h1 := norm_phase x ξ
  have h2 := pow_nonneg (freq_nonneg ξ) (2 * p)
  have h3 : ‖phase x ξ‖ * ‖fS (r0 n) ξ‖ ≤ ‖fS (r0 n) ξ‖ := mul_le_of_le_one_left (norm_nonneg _) h1
  gcongr

/-- Pointwise bound of the mollified nonlinearity on a ball. -/
theorem norm_mo_ball (n : ℕ) {k : Rd → ℂ} {R : ℝ} (hk : IntegrableOn k (Metric.ball (0 : Rd) (R + 1)))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x : Rd, rn n x ≤ C) {x : Rd} (hx : x ∈ Metric.ball (0 : Rd) R) :
    ‖mo n k x‖ ≤ C * ∫ y in Metric.ball (0 : Rd) (R + 1), ‖k y‖ := by
  have h1 : mo n (fun y => ‖k y‖) x = mo n ((Metric.ball (0 : Rd) (R + 1)).indicator fun y => ‖k y‖) x :=
    mo_congr_ball n (fun y hy => by rw [indicator_of_mem hy]) hx
  have hi := locInt_indicator hk.norm
  refine (norm_mo_le n k x).trans ?_
  rw [h1, mo, ← integral_indicator measurableSet_ball, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) (hi.const_mul C)
    (Eventually.of_forall fun y => ?_)
  · exact mul_nonneg (rn_nonneg n _) (indicator_nonneg (fun _ _ => norm_nonneg _) y)
  · exact mul_le_mul_of_nonneg_right (hC _) (indicator_nonneg (fun _ _ => norm_nonneg _) y)

end ReyesMath.GC03
