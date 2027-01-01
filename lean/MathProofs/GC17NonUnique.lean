import MathProofs.GC17Rotation
import MathProofs.GC17SmallMass

/-!
# GC17: fixed-mass minimizers are not unique up to phase and translation

For every `β, γ > 0` and every `k ≠ 0` there is `m₀ > 0` such that at every mass `0 < m < m₀` the
energy `E(u) = ∫ |(Δ + k²)u|² - (β/2)|u|⁴ + (γ/3)|u|⁶` has two fixed-mass minimizers that are not
related by a phase rotation and a translation (`two_inequivalent_minimizers`).  In fact no
minimizer of such a mass is radially symmetric up to phase and translation (`not_radial`), which is
the small-mass part of GC18; the second minimizer is a rotation of the first.
-/

open Filter Topology Set MeasureTheory
namespace ReyesMath.GC17
open Sobolev Sobolev.H2 StrictBinding GC16Tube GC17Radial GC17Rot GC17Small GC37

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

/-- `V = c U(· + y)` for a phase `c` and a translation `y`. -/
def PhaseTranslationEquiv (U V : H2 2) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ y : R2, V = smul c (translate y U)

theorem isMinimizer_rotU {U : H2 2} (hU : IsMinimizer β γ k U) (a : ℝ) :
    IsMinimizer β γ k (rotU a U) := by
  refine ⟨by rw [M_rotU]; exact hU.1, ?_⟩
  rw [M_rotU, energy_rotU, hU.2]

/-- **GC17 (negative answer).** Uniqueness up to phase and translation fails at every sufficiently
small mass, for every `k ≠ 0` and `β, γ > 0`. -/
theorem two_inequivalent_minimizers (hβ : 0 < β) (hγ : 0 < γ) (hk : k ≠ 0) :
    ∃ m₀ > 0, ∀ m : ℝ, 0 < m → m < m₀ → ∃ U V : H2 2,
      (M U = m ∧ energy β γ k U = Imin β γ k m) ∧ (M V = m ∧ energy β γ k V = Imin β γ k m) ∧
      ¬ PhaseTranslationEquiv U V := by
  obtain ⟨m₀, hm₀, h⟩ := small_mass_not_radial hβ hγ hk
  refine ⟨m₀, hm₀, fun m hm hmlt => ?_⟩
  obtain ⟨U, hM, hE⟩ := GC16AllMass.minimizer_exists_all hβ hγ k hm
  have hU : IsMinimizer β γ k U := ⟨by rwa [hM], by rw [hM]; exact hE⟩
  have hnr := h U hU (by rw [hM]; exact hmlt)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ¬ ∀ᵐ ξ ∂(volume : Measure R2), mF U (rotE a ξ) = mF U ξ := by
    by_contra hcon
    push_neg at hcon
    exact hnr hcon
  refine ⟨U, rotU a U, ⟨hM, hE⟩, ⟨by rw [M_rotU, hM], by rw [energy_rotU, hE]⟩, ?_⟩
  rintro ⟨c, hc, y, hV⟩
  apply ha
  have h1 := mF_rotU a U
  rw [hV] at h1
  filter_upwards [h1, mF_equiv hc y U] with ξ h2 h3
  rw [← h2, h3]

/-- The universal uniqueness assertion of GC17 is false for every `k ≠ 0`, `β, γ > 0`. -/
theorem uniqueness_fails (hβ : 0 < β) (hγ : 0 < γ) (hk : k ≠ 0) :
    ¬ ∀ m : ℝ, 0 < m → ∀ U V : H2 2, M U = m → energy β γ k U = Imin β γ k m → M V = m →
      energy β γ k V = Imin β γ k m → PhaseTranslationEquiv U V := by
  obtain ⟨m₀, hm₀, h⟩ := two_inequivalent_minimizers hβ hγ hk
  intro hall
  obtain ⟨U, V, hU, hV, hn⟩ := h (m₀ / 2) (by positivity) (by linarith)
  exact hn (hall (m₀ / 2) (by positivity) U V hU.1 hU.2 hV.1 hV.2)

/-- `U` is radially symmetric up to phase and translation: some translate is invariant, up to a
phase, under every rotation. -/
def RadialUpToSymmetry (U : H2 2) : Prop :=
  ∃ y : R2, ∀ a : ℝ, ∃ c : ℂ, ‖c‖ = 1 ∧ rotU a (translate y U) = smul c (translate y U)

/-- **GC18 (small masses).** For `k ≠ 0` no minimizer of small mass is radially symmetric up to phase
and translation. -/
theorem not_radial (hβ : 0 < β) (hγ : 0 < γ) (hk : k ≠ 0) :
    ∃ m₀ > 0, ∀ m : ℝ, 0 < m → m < m₀ → ∀ U : H2 2, M U = m → energy β γ k U = Imin β γ k m →
      ¬ RadialUpToSymmetry U := by
  obtain ⟨m₀, hm₀, h⟩ := small_mass_not_radial hβ hγ hk
  refine ⟨m₀, hm₀, fun m hm hmlt U hM hE => ?_⟩
  rintro ⟨y, hy⟩
  refine h U ⟨by rwa [hM], by rw [hM]; exact hE⟩ (by rw [hM]; exact hmlt) fun a => ?_
  obtain ⟨c, hc, h1⟩ := hy a
  have hone : smul (1 : ℂ) (translate y U) = translate y U := ext_of_val (one_smul ℂ _)
  have h2 : ∀ᵐ ξ ∂(volume : Measure R2), mF (translate y U) ξ = mF U ξ := by
    have := mF_equiv (c := 1) (by simp) y U
    rwa [hone] at this
  have h3 := mF_rotU a (translate y U)
  rw [h1] at h3
  have h4 : ∀ᵐ ξ ∂(volume : Measure R2), mF (translate y U) (rotE a ξ) = mF U (rotE a ξ) :=
    (rotE a).measurePreserving.quasiMeasurePreserving.ae h2
  filter_upwards [h2, h3, h4, mF_equiv hc y U] with ξ e2 e3 e4 e5
  rw [← e4, ← e3, e5]

/-- **GC18 (no radial-to-nonsymmetric threshold).** For `k ≠ 0` there is no mass `m⋆` below which
every minimizer is radially symmetric up to phase and translation. -/
theorem no_radial_phase_below (hβ : 0 < β) (hγ : 0 < γ) (hk : k ≠ 0) :
    ¬ ∃ m' > 0, ∀ m : ℝ, 0 < m → m < m' → ∀ U : H2 2, M U = m →
      energy β γ k U = Imin β γ k m → RadialUpToSymmetry U := by
  rintro ⟨m', hm', h⟩
  obtain ⟨m₀, hm₀, h0⟩ := not_radial hβ hγ hk
  have hpos : 0 < min m' m₀ / 2 := by positivity
  have hlt : min m' m₀ / 2 < min m' m₀ := by linarith [lt_min hm' hm₀]
  obtain ⟨U, hM, hE⟩ := GC16AllMass.minimizer_exists_all hβ hγ k hpos
  exact h0 _ hpos (hlt.trans_le (min_le_right _ _)) U hM hE
    (h _ hpos (hlt.trans_le (min_le_left _ _)) U hM hE)

end ReyesMath.GC17
