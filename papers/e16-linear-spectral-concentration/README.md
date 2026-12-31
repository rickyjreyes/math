# Linear Spectral Concentration and Convergence of the Dominant Fourier Wavenumber

Repository identifier: E16.

[PDF, local revision](../../preprints/linear-spectral-concentration.pdf) · [aiXiv 2612.13258](https://aixiv.online/abs/2612.13258) · [LaTeX source](main.tex) · [Manuscript catalogue](../../CONTENTS.md)

Family: F11. Manuscript 1 — Self-Emergent Fourier Cymatics. October 26, 2026.

**Precisely proved:** For the linear evolution `∂ₜA=(r−aΔ−bΔ²)A` on ℝᵈ with `a,b>0`, the modal Fourier-power identity `P(ξ,t)=P(ξ,0)e^{2λ(ξ)t}` holds. Its growth rate has a unique maximizing radius `k⋆=√(a/(2b))`. If the initial spectrum has positive integral power in *every* neighborhood of the maximizing shell, the normalized spectral power outside any fixed shell neighborhood tends exponentially to zero. If the initial spectral power has a continuous representative in `C₀(ℝᵈ)`, every maximizer's radius converges to `k⋆`. A quantitative `O(t⁻¹ᐟ²)` bound applies if the initial spectrum is positive at a point on the shell.

**Limits:** No spectral-support hypothesis means no unconditional shell attraction; explicit off-shell counterexample included. The theorem is for a linear flow and does not establish nonlinear persistence, localized bound states, physical confinement, or directional selection.

**Verification:** Lean-formalized in full ([SpectralConcentration](../../lean/MathProofs/SpectralConcentration.lean), [E16TorusRemark](../../lean/MathProofs/E16TorusRemark.lean); see the [certification report](../../docs/ANALYTIC_CERTIFICATION_2026-10-30.md) and [lean/formalization.yaml](../../lean/formalization.yaml)).

[Build workflow](../../.github/workflows/pdfs.yml) compiles `main.tex` and attaches the PDF as a build artifact.
