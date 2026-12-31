# Nonuniqueness of the Regularized Nonlinear Curvature Closure: Two Exact Counterexamples and Their Scope

Repository identifier: M6B.

**Status:** Exact analytic counterexamples, independent of any numerical computation. Lean-formalized and kernel-checked in full at the scope below. Not peer-reviewed.

PDF: [build artifact](../../submission/README.md) · [LaTeX source](main.tex) · [M6B registry](https://github.com/rickyjreyes/geometry_of_resonance/blob/main/WCT_FULL_EQUATION_LIST_CORRECTED.md#m6b-nonlinear-curvature-operator)

The manuscript proves:

1. Positivity, regularity at nodes, global U(1) invariance, and the unregularized limit do **not** uniquely select a regularized nonlinear curvature closure. An explicit continuum of distinct closures is constructed.
2. For the canonical operator on (0,π)² with homogeneous Dirichlet conditions, the two explicit fields c(sin(x)sin(2y) ± i sin(2x)sin(y)) have the same curvature image and any prescribed positive mass, yet are not related by a constant phase.

**Limit:** This does not assert nonuniqueness of solutions with identical initial data for the M7 time-dependent evolution, nor does it prove existence for arbitrary forcing. Those problems require separate well-posedness and derivation analyses.

## Lean verification

An earlier version of this note said the manuscript was not formalized. That was written before the formalization and is superseded. All 16 `M6B*` modules contain no `sorry`, `admit` or `axiom`. A [hosted run](https://github.com/rickyjreyes/math/actions/runs/53032117313) on December 31, 2026 built each of them and the whole project.

| Manuscript statement | Declaration in `ReyesMath.M6B` |
|---|---|
| Proposition 1.1, positivity, nodes, limit and phase invariance | `denominator_pos`, `fieldCurvatureD_at_node`, `fieldCurvatureD_downarrow_zero`, `fieldCurvatureD_phase_invariant_on_open` |
| Theorem 2.1, nonunique closure in every dimension d ≥ 1 | `manuscript_closure_nonuniqueness_all_dimensions` |
| Theorem 3.1, two inequivalent fields with equal curvature, boundary data and mass | `manuscript_stationary_noninjectivity` |
| Proposition 4.1, invariance without equivariance | `fieldCurvatureD_phase_invariant_on_open`, `phase_invariant_not_equivariant` |

One presentational difference: Lean shows that equivariance fails at the explicit jet (1, 1) with phase −1, while the manuscript evaluates the field 1 + |x|². The [statement map](theorem-map.json) records the scope of each row. [verify.lean](verify.lean) prints the axioms, and the [manuscript verification workflow](../../.github/workflows/manuscript-verification.yml) rejects any beyond `propext`, `Classical.choice` and `Quot.sound`.

The PDF is compiled by [the repository build workflow](../../.github/workflows/pdfs.yml) from the committed LaTeX source.
