# Formalizing Band-Selective Fourth-Order Resolvents and Green Functions in Lean 4

Repository identifier: E58.

[LaTeX source](main.tex) · [PDF, local revision](../../preprints/band-selective-green-kernel-bound.pdf) · [aiXiv 2612.13257](https://aixiv.online/abs/2612.13257)

The mathematical statements are classical Fourier multiplier and elastic-foundation kernel identities. E58 is the internal repository identifier. The manuscript reports the Lean formalization: explicit weighted domains and bounded Fourier multipliers, Schwartz-test-function characterization, exact norm and nonattainment, torus lattice maximum, and the classical one-dimensional Green function's Fourier inversion and distributional equation. The revised exposition includes the periodic norm proof and the fixed-unit origin comparison with its dimensional qualification.

Lean v4.23.0 / Mathlib v4.23.0. The [certified revision](https://github.com/rickyjreyes/math/commit/a9a5c32f86c6d417c24fedd9863e2f9b0402d009) has successful [focused](https://github.com/rickyjreyes/math/actions/runs/40994057031) and [full](https://github.com/rickyjreyes/math/actions/runs/40994056837) build records. The four main modules are unchanged in the revision: [FourierMultiplierL2](../../lean/MathProofs/FourierMultiplierL2.lean), [E16TorusRemark](../../lean/MathProofs/E16TorusRemark.lean), [E58Certification](../../lean/MathProofs/E58Certification.lean), [E58GreenFunction](../../lean/MathProofs/E58GreenFunction.lean). Not independently peer-reviewed.

The original aiXiv record is [2612.13257](https://aixiv.online/abs/2612.13257). This repository revision responds to its listing feedback; use the existing record's new-version workflow. See the [proposed revision metadata and response](../../scripts/aixiv-batch/revisions/2612.13257.md).
