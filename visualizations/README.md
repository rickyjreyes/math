# Publication figures for 17 aiXiv manuscripts

Companion figures for the aiXiv manuscripts by Richard J. Reyes listed below. Each manuscript has a directory
under [`papers/`](papers) with a reproducible `make_figures.py`, figures in SVG, vector PDF and 300 dpi PNG,
academic captions (`captions.md`), a README that records the mathematical basis, assumptions, parameters and
automated checks, and a machine-readable `figures.json`. [`manifest.json`](manifest.json) and
[`manifest.csv`](manifest.csv) list every figure with its manuscript, depicted statement, source revision,
reproduction command, evidence class and validation status.

These files are companion material only. No manuscript, aiXiv record, `papers/`, `preprints/` or `submission/`
file was changed, and no new version of any manuscript was published.

## Scientific-integrity conventions

- Each figure depicts statements that the manuscript proves, at the stated hypotheses, domains and boundary
  conditions. Theorem statements are quoted or paraphrased without strengthening. Scope limits (for example
  "no uniqueness is asserted", "linear statement only", "does not separate P from NP") appear in the captions
  and in each README.
- Each figure carries an evidence footer and is classified in the manifest:
  - **analytical**: an exact formula or identity from the manuscript, evaluated;
  - **numerical**: a computation that illustrates a stated result and is not part of any proof;
  - **finite-check**: an exhaustive computation on small instances, which is not a proof;
  - **illustrative**: an explicit example or schematic chosen for exposition;
  - **formalized**: the structure of Lean 4 declarations cited by the manuscript.
- Illustrative parameter values are labelled as such. No numerical value is asserted without an automated check
  against the manuscript's formula or an independent computation; the checks and their outcomes are listed in
  each README and in `figures.json`.
- Lean correspondence figures verify that every cited declaration exists in the pinned sources and that those
  files are unchanged since the manuscript's source commit. They do not rerun the Lean kernel; the CI runs cited
  in the manuscripts are referenced. Lean verification is never presented as physical or experimental validation.
- No decorative or generated imagery is used. Diagrams are drawn from the statements and citations in the LaTeX
  sources.

## Design

Computer Modern mathematics (matplotlib mathtext), white backgrounds, the Okabe-Ito colour-blind-safe palette for
categories, `cividis` for sequential data, `PuOr_r` for diverging data and `twilight_shifted` for phase.
Fonts are embedded in the PDFs as TrueType (Type 42). Single-column figures are 3.5 in wide and double-column
figures 7.2 in.

## Interactive demos

Three self-contained HTML pages, which use no network access or external libraries. Each is checked in headless
Chromium against the Python computation during the build:

- [`papers/2612.13259-pattern-formation-threshold/interactive/threshold-explorer.html`](papers/2612.13259-pattern-formation-threshold/interactive/threshold-explorer.html) (2612.13259: Theorem 1 (r_c = 0); Proposition 1 (8)-(9); Remark 1 (near-onset half-width))
- [`papers/2612.13264-fourier-subspace-noninvariance/interactive/quintic-leak-explorer.html`](papers/2612.13264-fourier-subspace-noninvariance/interactive/quintic-leak-explorer.html) (2612.13264: Theorem 2 (10)-(12), with Theorem 1's choice r = 3p − 2q)
- [`papers/2612.13862-positive-wavenumber-minimum/interactive/dispersion-explorer.html`](papers/2612.13862-positive-wavenumber-minimum/interactive/dispersion-explorer.html) (2612.13862: Theorem 1 (5)-(8); Corollary 1 (14); Remarks 1-2)

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/build_all.py --run
```

`build_all.py --run` reruns every `make_figures.py` and then rebuilds the manifest. Without `--run` it only
aggregates. Any single manuscript can be rebuilt with its own command (see the table). The PVNP manuscripts
(aiXiv:2701.00012, 2701.00016, 2701.00090) need a read-only checkout of `rickyjreyes/PVNP` at the revision
recorded in `common/registry.py`, either next to this repository (`../PVNP`) or in `$PVNP_ROOT`. Interactive-demo
checks need Node.js with Playwright and Chromium. The numerical time integrations use an ETDRK4 Fourier
pseudo-spectral scheme whose phi-function contour integrals use the full circle, which complex (dispersive)
linear symbols require.

## Figures by manuscript

| aiXiv | Manuscript | Figures | Checks | Status | Directory |
|---|---|---|---|---|---|
| [2612.13233v1](https://aixiv.online/abs/2612.13233) | Orbital Stability of the Complete Minimizing Set for a Fourth-Order Cubic–Quintic Schrödinger Equation | 4 | 11/11 | all passed | [`2612.13233-orbital-stability`](papers/2612.13233-orbital-stability/README.md) |
| [2612.13256v4](https://aixiv.online/abs/2612.13256) | The Complex Swift–Hohenberg Equation on a Flat Torus: A Variational Exposition and Lean 4 Verification | 4 | 13/13 | all passed | [`2612.13256-complex-swift-hohenberg-torus`](papers/2612.13256-complex-swift-hohenberg-torus/README.md) |
| [2612.13257v2](https://aixiv.online/abs/2612.13257) | Formalizing Band-Selective Fourth-Order Resolvents and Green Functions in Lean 4 | 4 | 15/15 | all passed | [`2612.13257-band-selective-resolvent`](papers/2612.13257-band-selective-resolvent/README.md) |
| [2612.13258v2](https://aixiv.online/abs/2612.13258) | Linear Spectral Concentration and Convergence of the Dominant Fourier Wavenumber | 3 | 10/10 | all passed | [`2612.13258-linear-spectral-concentration`](papers/2612.13258-linear-spectral-concentration/README.md) |
| [2612.13259v2](https://aixiv.online/abs/2612.13259) | Exact Pattern-Formation Threshold in the Continuum | 3 | 16/16 | all passed | [`2612.13259-pattern-formation-threshold`](papers/2612.13259-pattern-formation-threshold/README.md) |
| [2612.13260v2](https://aixiv.online/abs/2612.13260) | The Band-Pass Lyapunov Functional Generates the Band-Pass Amplitude Equation: A Complete Variational and Energy-Dissipation Proof | 2 | 7/7 | all passed | [`2612.13260-band-pass-lyapunov-functional`](papers/2612.13260-band-pass-lyapunov-functional/README.md) |
| [2612.13263v4](https://aixiv.online/abs/2612.13263) | A Lean 4 Formalization of Sharp Fourier Projections on the Flat Torus | 4 | 16/16 | all passed | [`2612.13263-sharp-fourier-projections`](papers/2612.13263-sharp-fourier-projections/README.md) |
| [2612.13264v1](https://aixiv.online/abs/2612.13264) | Non-invariance of finite Fourier coordinate subspaces under cubic–quintic Schrödinger evolution | 2 | 14/14 | all passed | [`2612.13264-fourier-subspace-noninvariance`](papers/2612.13264-fourier-subspace-noninvariance/README.md) |
| [2612.13265v3](https://aixiv.online/abs/2612.13265) | High-Regularity L∞ Bound for the Corrected Regularized Curvature Operator | 2 | 7/7 | all passed | [`2612.13265-regularized-curvature-linf`](papers/2612.13265-regularized-curvature-linf/README.md) |
| [2612.13857v1](https://aixiv.online/abs/2612.13857) | An Isolated Fourier Shell Cannot Support a Nonzero L² Bound State | 2 | 7/7 | all passed | [`2612.13857-isolated-fourier-shell`](papers/2612.13857-isolated-fourier-shell/README.md) |
| [2612.13862v1](https://aixiv.online/abs/2612.13862) | An Exact Positive-Wavenumber Minimum in a Higher-Derivative Dispersion Relation | 2 | 11/11 | all passed | [`2612.13862-positive-wavenumber-minimum`](papers/2612.13862-positive-wavenumber-minimum/README.md) |
| [2612.13864v2](https://aixiv.online/abs/2612.13864) | Polynomial Characterization of the Closed Complex Plane-Wave Jet Locus | 3 | 13/13 | all passed | [`2612.13864-closed-plane-wave-jet-locus`](papers/2612.13864-closed-plane-wave-jet-locus/README.md) |
| [2701.00003v1](https://aixiv.online/abs/2701.00003) | Whole-Space Nonattainment and Strict Spreading for a Positive Curvature Functional | 2 | 12/12 | all passed | [`2701.00003-positive-curvature-nonattainment`](papers/2701.00003-positive-curvature-nonattainment/README.md) |
| [2701.00009v1](https://aixiv.online/abs/2701.00009) | Nonuniqueness of the Regularized Nonlinear Curvature Closure: Two Exact Counterexamples and Their Scope | 2 | 14/14 | all passed | [`2701.00009-curvature-closure-nonuniqueness`](papers/2701.00009-curvature-closure-nonuniqueness/README.md) |
| [2701.00012v2](https://aixiv.online/abs/2701.00012) | Exact Readout Degree for Coherent Clause-Superposition Devices on Tseitin Chain Formulas | 3 | 12/12 | all passed | [`2701.00012-readout-degree-coherent-sat`](papers/2701.00012-readout-degree-coherent-sat/README.md) |
| [2701.00016v2](https://aixiv.online/abs/2701.00016) | A Quadratic First-Answer Time Lower Bound for Dense CNF Satisfiability on Single-Tape Turing Machines | 4 | 14/14 | all passed | [`2701.00016-single-tape-sat-quadratic`](papers/2701.00016-single-tape-sat-quadratic/README.md) |
| [2701.00090v1](https://aixiv.online/abs/2701.00090) | Representation Invariance, Resource Transfer and Confinement: Equivalence Theorems and Unconditional Obstructions for Physical Lower-Bound Programmes | 3 | 15/15 | all passed | [`2701.00090-representation-invariance`](papers/2701.00090-representation-invariance/README.md) |

49 figures in total; 207 of 207 automated checks pass.
