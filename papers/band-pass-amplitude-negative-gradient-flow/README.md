# The Complex Swift–Hohenberg Equation on a Flat Torus: A Variational Exposition and Lean 4 Verification

Repository identifier: E13 (companion proof: E14).

[PDF](band-pass-amplitude-negative-gradient-flow.pdf) · [aiXiv 2612.13256](https://aixiv.online/abs/2612.13256) · [LaTeX](main.tex) · Companion E14 full proof: [PDF](band-pass-amplitude-negative-gradient-flow-full-proof.pdf), [LaTeX](E14_full_proof.tex), [aiXiv 2612.13260](https://aixiv.online/abs/2612.13260)

Family: F11 (E13/E14). This is a self-contained exposition of the classical Lyapunov structure of the complex Swift–Hohenberg amplitude equation on the periodic torus. It explicitly credits the classical literature, distinguishes Wirtinger from real-gradient normalization, sets out the regularity and sign assumptions, and documents the Lean declarations. The variational identity, dispersion relation and energy lower bound are not claimed as new results. The two Fourier-shell examples distinguish continuum selection from lattice mode availability and give a conditional two-mode counterexample to nonlinear shell invariance; neither asserts global existence or convergence.

The Lean 4.23.0 / Mathlib v4.23.0 [certified revision](https://github.com/rickyjreyes/math/commit/a9a5c32f86c6d417c24fedd9863e2f9b0402d009) has successful [focused](https://github.com/rickyjreyes/math/actions/runs/40994057031) and [full](https://github.com/rickyjreyes/math/actions/runs/40994056837) build records. See the manuscript's declaration map, [BandPassFlow](../../lean/MathProofs/BandPassFlow.lean), [TorusFourier](../../lean/MathProofs/TorusFourier.lean) and [registry](../../lean/formalization.yaml). The proofs are unchanged in the December 30, 2026 revision. Not independently peer-reviewed.

The original aiXiv record is [2612.13256](https://aixiv.online/abs/2612.13256). This repository revision responds to its listing feedback; use the existing record's new-version workflow, not a new paper. See [version note and revised metadata](../../scripts/aixiv-batch/revisions/2612.13256.md).

The companion proof is published separately as [aiXiv 2612.13260](https://aixiv.online/abs/2612.13260). It proves the same core identities and should not be counted as an additional result. See [how the two papers relate](RELATIONSHIP.md).
