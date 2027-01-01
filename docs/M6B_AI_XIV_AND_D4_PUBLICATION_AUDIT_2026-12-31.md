# Publication readiness: M6B and frozen D4
Author: Richard J. Reyes (ORCID 0009-0005-5975-8718). Documentation audit prepared with OpenAI ChatGPT, 2026-12-31. No new mathematical claims, theorem changes or archive submissions.

## M6B: use the existing paper

[Current manuscript](../papers/m6b-nonlinear-curvature-nonuniqueness/main.tex) · [Existing PDF](../papers/m6b-nonlinear-curvature-nonuniqueness/nonlinear-curvature-nonuniqueness.pdf) · [Exact mapping](../papers/m6b-nonlinear-curvature-nonuniqueness/theorem-map.json) · [Detailed Lean mapping](M6B_LEAN_MANUSCRIPT_MAPPING.md).

Public source examined: `9a19e89c11a066ef94dc5824443ebb735413174b`. Current LaTeX blob `9f0019e0f60a277d3e0544a970c0fc6708be7f72`; current PDF blob `e538471d06145d84852aa67dbb815177d35eb442`. These are Git object IDs, not SHA-256 PDF hashes. The 16 M6B source blobs are unchanged from the theorem-map commit `faca51bfd8b4d3d8f29f022028ee3841f603d47a`. Focused [M6B CI 53032117313](https://github.com/rickyjreyes/math/actions/runs/53032117313) succeeded at `777ddc68f419ec7ec7bcbe508f582d8bc6ab6a77`; the manuscript source is identical to that receipt. Current main has successful [Lean supporting theorems 53059761202](https://github.com/rickyjreyes/math/actions/runs/53059761202) and [PDF validation 53059761203](https://github.com/rickyjreyes/math/actions/runs/53059761203). No fresh local kernel run or PDF build was necessary for this documentation audit.

### Preserve the complete mathematical claim

- Theorem 2.1: an infinite pairwise-distinct family of admissible regularized closures, satisfying the enumerated structural axioms over every dimension d ≥ 1. Exact root: `ReyesMath.M6B.manuscript_closure_nonuniqueness_all_dimensions`.
- Theorem 3.1: for every ε > 0, real α and mass m > 0, two smooth fields on the open square with the same real curvature image, homogeneous boundary values and prescribed mass, not related by any constant phase. Exact root: `ReyesMath.M6B.manuscript_stationary_noninjectivity`.
- Proposition 4.1: invariance does not imply equivariance. The existing map identifies the presentational difference between the field example in the text and the exact explicit jet witness in Lean.

There is no claim of nonuniqueness for an initial-value Euler or M7 evolution, or arbitrary forcing. The two counterexamples are distinct. The source and PDF are not revised or copied here. Confirm the original author/AI declaration and exact novelty context before submission; do not claim an independent peer review.

Command (once the manual declaration is completed and account duplicates checked):

```cmd
node submit.mjs publish m6b-nonlinear-curvature-nonuniqueness
```

## D4: reuse existing F01 papers, don't submit overlapping results as new

The frozen D4 calculation uses the **full complex H²(R²)** class, not a four-dimensional spatial domain or an enforced D4-symmetric admissible class. The existing `lean/MathProofs/D4FrozenWholeSpace.lean` specializes the established whole-space chain at exact dyadics k = 1, β = γ = 4608178181141995/2^50, mass = 1432536998431173/2^49.

- `ReyesMath.D4Frozen.d4_mass_lt_mB`: exact strict threshold comparison.
- `ReyesMath.D4Frozen.d4_strict_binding`: every interior split has strict binding.
- `ReyesMath.D4Frozen.d4_frozen_main`: negative constrained infimum and strict binding; nonempty minimizing set and compactness modulo translations; unique global solution with conservation; stability of the complete minimizing set.

The exact main theorem is an instantiation of `OrbitalStability.main`, not an independent new proof. Existing manuscripts:

- [Negative constrained energy](../papers/negative-constrained-energy-cubic-quintic/main.tex)
- [Strict subadditivity](../papers/strict-subadditivity-fourth-order-cubic-quintic/main.tex)
- [Whole-space minimizers](../papers/whole-space-fourth-order-cubic-quintic-minimizers/main.tex)
- [Orbital stability](../papers/orbital-stability-fourth-order-cubic-quintic/main.tex), already [aiXiv:2612.13233](https://aixiv.online/abs/2612.13233).

The paper on orbital stability already contains the relevant underlying chain. The frozen instance is suitable as a cross-reference or a clearly identified companion example in a justified revision, not a new duplicate submission. No claim of Allen–Cahn classification is made.
