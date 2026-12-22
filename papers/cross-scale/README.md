# Can a common confinement law predict atomic and gravitational log frequencies?

**Richard J. Reyes | WCT research draft | December 22, 2026**

**C at the descriptive level.** Both historical data products admit fitted log harmonics. The calculations do not identify a common physical mechanism or universality class. Unrelated structure (D) remains viable. The measured pair was not derived from first principles. This investigation changes no external protocol, publication number, data product or archived measurement.

[main.pdf](main.pdf) · [main.tex](main.tex) · [OBSTRUCTIONS.md](OBSTRUCTIONS.md) · [PROTOCOL.md](PROTOCOL.md) · [Source revisions and checksums](sources.json) · [Lean proofs](../../lean/MathProofs/CrossScale.lean)

## What was actually tried

1. Derived a radial log-coordinate operator from the fourth-order energy. The physical derivative terms have incompatible dilation weights. Even a deliberately scale-invariant extension leaves a free compression coefficient. The restrictive angular-channel relation fails for the exact central frequencies. A pure saturated mode has constant intensity. A count modulation needs additional physics.
2. Computed finite-interval mode selection under periodic, twisted and hinged conditions. The nearest integer carrier windows on the reported spans are disjoint under equal unit slopes. These spans are diagnostics, not inferred physical boundaries. Allowing free observation slopes makes the model statistically identical to unrestricted frequency pairs.
3. Reconstructed the 9,447 Fe II counts and the primary likelihood gain from the raw line catalogue. Tested the gravitational frequency in those counts with shared level constraints, source splits, multiplet reweighting and conditional correlated-intensity simulations. The secondary peak is sensitive to the background.
4. Derived the twin-remnant step from the chirp mass and numerical relativity, then tested sensitivity to mass ratio, spins and mixing of archival point estimates. The 9.7632 benchmark is an independent gravitational limiting calculation. It is not a WCT derivation or evidence of a repeating merger chain.
5. Applied six comparison frequencies to historical gravitational data with training-only coefficient fits. Reversed the proposed transfers on Fe II. No new sample was scored and no frequency was promoted. The prospective protocol is frozen with its activation gate closed at [89444b4](https://github.com/rickyjreyes/math/commit/89444b411f1ad70b9dcbd48ff7fb4139bac5b1f1).

## Parameter and uncertainty ledger

| Quantity | NIST Fe II | GWTC |
|---|---|---|
| Observable | ln of wavenumber in inverse cm | ln of source-frame chirp mass in solar masses |
| Primary k | 31.3265306122449 | 9.7 fixed |
| Fundamental multiplier | 1.2221000558845319 | 1.911237738099027 |
| Log-tilt amplitude | 0.26130583434919635 | 0.38534801946867075 |
| Phase, radians | −0.7256326815113839 using plus | 1.0982350914698238 using minus |
| Frequency uncertainty | R audit, 60 draws, reported interval [31.1507653061224, 31.4855942376951] | Acceptance band [9.5, 10.0]. No calibrated frequency CI recovered for the frozen point |
| Measured support | 5721.4978 to 49990.73 | 1.186 to 101.0 on training data |
| Effective cycles | 10.739649568878214 | 6.861485025519606 |

**Atomic provenance.** [Canonical output](https://github.com/rickyjreyes/NIST/blob/502e3ea29d0d52e343e840cdbadf97958c2d8a4f/outputs/fe_ion2_160/nist_summary.json), [R audit intervals](https://github.com/rickyjreyes/NIST/blob/502e3ea29d0d52e343e840cdbadf97958c2d8a4f/tables_r/statistical_audit/peak_confidence_intervals.csv), [PR 11](https://github.com/rickyjreyes/NIST/pull/11). The 160-bin fit has deviance gain 315.72766060372885. The R interval for lambda is [1.22086236183153, 1.22348396225495], amplitude [0.235630079281567, 0.284793917665264] and phase [−2.23890790482117, 1.00209819980362]. These are conditional summaries with few draws. The 80 bin choices give a separate stability range. The primary scanner's original 5,000 draws and PR 11's extended 20 million calibrate the same known observation. The latter yields zero exceedances per binning, 5.327 sigma via the add-one estimator. The Poisson assumption fails adequacy checks. No multiplication across binnings is valid. The alternative Cox and completeness results in Section 9 of the manuscript apply to the primary scan. The new simulation in Section 8 asks a different question about the secondary frequency.

**Gravitational provenance.** [V4 parameters](https://github.com/rickyjreyes/GWTC/blob/9b6581ee5ddc3674f77bfa692941c5b0159ec586/tables/gwtc_v4_frozen_structured_null.json), [GWTC-6 report](https://github.com/rickyjreyes/GWTC/blob/9b6581ee5ddc3674f77bfa692941c5b0159ec586/validation/GWTC6_20261217/VALIDATION_REPORT.md), [selection replay](https://github.com/rickyjreyes/GWTC/tree/9b6581ee5ddc3674f77bfa692941c5b0159ec586/research/selection_adjusted_significance). V4 freeze a4dd49d, future protocol 764c0bc. V2 and V3 had already inspected GWTC-5. The 173 training events determined the KDE and tilt. The V4 cosine and sine coefficients are 0.17539820818119706 and 0.34311596388867205. Bandwidth 0.19675997038948742, original normalization 1.051624662201406. Training k estimates around 9.6023 and 9.7941 preceded the adopted value. The full selection path is unrecoverable from the documented deterministic rules.

GWTC-6 has 100 eligible events, 67 valid and 33 missing masses. Frozen twice log likelihood ratio 5.501922928433937, p = 0.008399160083991601, 83/10,000 exceedances, Monte Carlo 95 percent interval [0.0066, 0.0103]. Refit amplitude 0.41654834848216893 and phase 1.078267849988968. The 500-draw descriptive phase difference is −0.019967241480855824 with 68 percent interval [−0.44703669385041134, 0.3762898736632397] and 95 percent interval [−0.9802760948144814, 0.8522992847700948]. No independent significance is attributed to the phase. Removing the five highest contributors moves the reported tail to 0.058. The archived structured zero-selection-exponent scenario gives p = 0.0316.

For 344 events, the coefficient-refit estimate at fixed k and bandwidth is 5.229 sigma, p about 8.54e−8 with approximate Monte Carlo interval [6.8065e−8, 1.0273e−7]. Reselecting bandwidth gives 4.761 sigma. The 5.275 sigma fully frozen reference reuses training observations. None supplies full historical or population calibration. No combined atomic and gravitational sigma is defined.

## Reproduction

Use a clean checkout with CPython 3.12.16 and run from this directory.

```bash
python -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
bash reproduce.sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The downloader uses only pinned historical GitHub paths. It validates SHA-256 after LF normalization. If network access is unavailable, place the ten source blobs from sources.json in inputs/ under their original basenames. Local reproduction used that layout and matched each original Git blob ID. Archival counters and confidence intervals are read from published reports. The 20-million simulation is not rerun. For a lightweight check use `python test.py` with the tracked results and standard library. Figures are vector PDFs. The full run regenerates tables and figures in place. Repeated local runs produced identical numerical tables.

- [compare.py](compare.py) rebuilds Fe II from 9,862 entries. Repeated wavenumbers preferentially retain the dominant reference, then input order. The original bin edges are fixed. Each subset uses Gaussian smoothing of width six bins, nearest boundary, refitted constant and slope. Multiplet weights are reciprocal counts of the ordered configuration and term pair. Parity uses the asterisk in the term, spin uses its multiplicity label. The bipartite graph uses tabulated level energy, J, parity and multiplicity as identity. It balances 59,568 or 15,217 allowed edges to the empirical endpoint counts by iterative proportional fitting. Only the second variant restricts spin. These are stress controls rather than transition probabilities.
- The gravitational normalizer uses Gaussian characteristic functions and a Fourier–Bessel sum through order 32. Relative to the archived quadrature the frozen GWTC-6 discrepancy is under 0.000001. Alternative coefficients maximize the training tilt likelihood. The control labeled factor_two is arithmetic division, not the inverse-square radius hypothesis. Paired errors are the sample SD of per-event twice-log-score differences times the square root of sample size. They omit family search, training, population and observation uncertainty.
- [stress.py](stress.py) imports the comparison calculations. The Cox sensitivity experiment uses 8,192 draws per row with seeds 20261222 through 20261225, a stationary AR(1) sequence at bin centers and a six-bin envelope refit. The fitted primary intensity is the fixed generating mean. This is not the PR 11 fine-grid scan. The response graph, shared lines and selection remain conditional. The three illustrative PDE lengths are dimensionless stress cases chosen to vary boundary behavior. Strang splitting uses exact local cubic damping. The separate finite-difference test diagonalizes a discrete Laplacian and applies the squared dispersion. No observed frequency was used to choose the PDE coefficients.
- [CrossScale.lean](../../lean/MathProofs/CrossScale.lean) formalizes affine phase transfer, the cross-span identity, arbitrary pairs, closure freedom, gap homogeneity, shell ordering, coherence loss and positive slope rigidity. [CI](../../.github/workflows/cross-scale.yml) checks all eight theorem roots with Mathlib, auditing transitive axioms against propext, Classical.choice and Quot.sound. It also runs the archived tests. From the repository lean directory run `lake update && lake exe cache get && lake env lean MathProofs/CrossScale.lean`. No kernel proof is claimed for the field equations, spectral integral or empirical inference.
