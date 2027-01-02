import MathProofs.GC16PairExclusion
import MathProofs.GC16NegativeMultiplier
import MathProofs.GC16ZeroShell

/-!
# GC16/GC06: strict binding, attainment, compactness and set stability at every mass

For the F01 constrained energy
`E(u) = ‖(Δ + k²)u‖² - (β/2)‖u‖₄⁴ + (γ/3)‖u‖₆⁶` on `H²(ℝ²; ℂ)` and
`I(m) = inf {E(u) : ‖u‖² = m}`, with `β, γ > 0`, arbitrary real `k` and arbitrary masses:

* `strict_binding_all`: `I(m) < I(a) + I(m - a)` whenever `0 < a < m`;
* `minimizer_exists_all`: `I(m)` is attained for every `m > 0`;
* `compactness_all`: every minimizing sequence converges in `H²` up to translations and a
  subsequence;
* `set_stability_all`: the set of minimizers is orbitally stable for the F01 flow.

No hypothesis beyond `β, γ > 0` and positivity of the masses is used.
-/

open Filter Topology Set
namespace ReyesMath.GC16AllMass
open Sobolev Sobolev.H2 StrictBinding GC06SpectralMerging GC06PairExtraction GC16EulerLagrange
open OrbitalStability

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

/-- No two attained minimizers saturate subadditivity. -/
theorem no_equality_pair (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) : NoEqualityPair β γ k := by
  by_cases hk : k = 0
  · subst hk
    exact (all_binding_iff_no_equality_pair hβ hγ).1 fun m a hm ha ham =>
      GC16ZeroShell.strict_binding_all_mass hβ hγ hm ha ham
  · intro U V hMU hMV hU hV heq
    exact no_pair_of_negative hβ hγ hMU hMV hU hV
      (common_multiplier_of_equality hγ U V hMU hMV hU hV heq (ordinary_subadditive hβ hγ))
      (multiplier_neg hβ hγ hk hMU hU) heq

/-- **Strict binding at every mass.** -/
theorem strict_binding_all (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) {m a : ℝ} (hm : 0 < m) (ha : 0 < a)
    (ham : a < m) : Imin β γ k m < Imin β γ k a + Imin β γ k (m - a) :=
  (all_binding_iff_no_equality_pair hβ hγ).2 (no_equality_pair hβ hγ k) m a hm ha ham

/-- **A minimizer exists at every positive mass.** -/
theorem minimizer_exists_all (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ U : H2 2, M U = m ∧ energy β γ k U = Imin β γ k m :=
  all_mass_confinement_of_no_equality_pair hβ hγ (no_equality_pair hβ hγ k) hm

/-- **Every minimizing sequence is relatively compact up to translations.** -/
theorem compactness_all (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) {m : ℝ} (hm : 0 < m) {u : ℕ → H2 2}
    (hM : ∀ n, M (u n) = m)
    (hE : Tendsto (fun n => energy β γ k (u n)) atTop (𝓝 (Imin β γ k m))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℕ → R2, ∃ U : H2 2, M U = m ∧
      energy β γ k U = Imin β γ k m ∧
      Tendsto (fun n => distH2 (translate (y n) (u (φ n))) U) atTop (𝓝 0) :=
  all_mass_compactness_of_no_equality_pair hβ hγ (no_equality_pair hβ hγ k) hm hM hE

/-- **The set of minimizers is orbitally stable at every mass.** -/
theorem set_stability_all (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : ℝ → H2 2, IsSolution β γ k u →
      distX (u 0) (Gset β γ k m) < δ →
      BddAbove (Set.range fun t => distX (u t) (Gset β γ k m)) ∧
      ⨆ t, distX (u t) (Gset β γ k m) < ε :=
  all_mass_stability_of_no_equality_pair hβ hγ (no_equality_pair hβ hγ k) hm hε

end ReyesMath.GC16AllMass
