# A Lean 4 Formalization of Sharp Fourier Projections on the Flat Torus

Repository identifier: E59.

[PDF, local revision](../../preprints/dominant-annulus-projection.pdf) · [aiXiv 2612.13263](https://aixiv.online/abs/2612.13263) · [LaTeX source](main.tex) · [Manuscript catalogue](../../CONTENTS.md)

**Family:** F11 — Fourier-band dynamics and concentration.  
**Source identifier:** E59 (Manuscript 1 — Self-Emergent Fourier Cymatics).

## Result

On the flat torus, for a **fixed sharp annulus** $\mathcal A$ of allowed Fourier modes, define the Fourier multiplier $P_{\mathcal A}$ by the indicator $\mathbf 1_{\mathcal A}$. The manuscript documents the Lean formalization of the following classical identities

- **Idempotence:** $P_{\mathcal A}^2=P_{\mathcal A}$.
- **Self-adjointness:** $P_{\mathcal A}^*=P_{\mathcal A}$.
- **Contraction:** $\|P_{\mathcal A}u\|_2\le\|u\|_2$.
- **Orthogonal decomposition and best approximation** of $u$ by its selected Fourier-band component.
- **Discrete Fourier-transform version** for a fixed 0/1 mask, plus the associated retained-energy fraction.

These are established Hilbert-space/Fourier identities for a *fixed mask*. The annulus must be defined symmetrically as $\bigl||\xi|-k_\star\bigr|\le\Delta k$ if the intended selection is a shell.

## Formalization artifact

The canonical manuscript includes the exact definitions and theorem statements for `P`, `H`, `e59`, `best_approx`, `e59_fraction`, `fft_projector` and `mult_idem_iff_mem`, pinned proof source, dependency commit and rebuild commands. The contribution is the reproducible formalization on genuine L², not a claim of novel projection theory.

- [Version note](aixiv-version-note.md)
- [Research process summary](research-summary.md)
- [Fresh verification PR #136](https://github.com/rickyjreyes/math/pull/136)

## Scope

A smooth tapered Fourier multiplier is generally **not** an idempotent projection. Re-selecting an adaptive "dominant band" between applications is a different operation. Idempotence does **not** establish invariance under an unprojected nonlinear PDE, nonzero bound states, localization, confinement, or orbital stability.

**Verification:** Analytical proof, Lean-formalized in [TorusFourier](../../lean/MathProofs/TorusFourier.lean) (`ReyesMath.TorusL2.e59`; see the [certification report](../../docs/ANALYTIC_CERTIFICATION_2026-10-30.md) and [lean/formalization.yaml](../../lean/formalization.yaml)). The [PDF workflow](../../.github/workflows/pdfs.yml) recompiles the LaTeX source and attaches the PDF as a build artifact.
