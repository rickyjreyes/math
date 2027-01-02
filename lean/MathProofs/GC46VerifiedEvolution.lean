import MathProofs.CubicQuinticFlow

/-!
# GC46: verified infinite-dimensional evolution

The single statement requested by GC46, assembled from `CubicQuinticFlow`: for the exact
fourth-order cubic-quintic Schrödinger equation
`i ∂ₜu = (Δ + k²)²u - β|u|²u + γ|u|⁴u` on `ℝ²` with data in `H²(ℝ²; ℂ)`, `γ > 0` and arbitrary real
`β, k`, there are global existence, uniqueness, continuous dependence on the data uniformly on
compact time intervals, and conservation of mass and energy.

`IsSolution` is membership in `C(ℝ; H²)` together with the equation in the sense of distributions.
-/

open Filter Topology Set
namespace ReyesMath.GC46
open Sobolev Sobolev.H2

/-- **GC46.** Global existence, uniqueness, continuous dependence and conservation of mass and
energy for the fourth-order cubic-quintic Schrödinger flow on `H²(ℝ²; ℂ)`. -/
theorem verified_evolution {β γ k : ℝ} (hγ : 0 < γ) :
    -- global existence and uniqueness
    (∀ u₀ : H2 2, ∃! u : ℝ → H2 2, IsSolution β γ k u ∧ u 0 = u₀) ∧
    -- conservation of mass and energy
    (∀ u : ℝ → H2 2, IsSolution β γ k u → ∀ t, M (u t) = M (u 0) ∧
      energy β γ k (u t) = energy β γ k (u 0)) ∧
    -- continuous dependence on the data, uniformly on compact time intervals
    (∀ (u : ℝ → H2 2), IsSolution β γ k u → ∀ T : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ v : ℝ → H2 2,
      IsSolution β γ k v → distH2 (v 0) (u 0) < δ →
        ∀ t ∈ Icc (-T) T, distH2 (v t) (u t) < ε) :=
  ⟨fun u₀ => global_wellposed hγ u₀, fun _ hu t => conservation hu t,
    fun _ hu T _ hε => continuous_dependence hγ hu T hε⟩

end ReyesMath.GC46
