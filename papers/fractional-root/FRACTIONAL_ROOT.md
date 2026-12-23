# Fractional-root spectral quantization: atomic and gravitational branch selection

**Verdict: `NOT_ENTAILED` by current WCT.** The flat toroidal spectrum N(a,b) = a² + 2b² does contain
fractional-root ratios close to the Fe II and GWTC recurrences. But no existing WCT result selects which ratio a
system occupies. The observed values do not distinguish this spectrum from an unrestricted set of integer ratios,
and the 17 atomic spectra do not cluster on its branches. The candidate chain 2 → 3 → 11 has no derivation; it is
`NUMERICAL_COINCIDENCE` at the level the data can test.

Everything here is retrospective. The two candidate assignments (Fe II ↔ 3/2, GWTC ↔ 11/3) were proposed after
the data were seen. No frozen protocol, historical result or prediction was changed, and nothing was published.

## 1. The transformation

A recurrence ratio λ and a log-frequency k are related by λ = e^(2π/k). Writing λ as a fractional root of two
eigenvalues,

```
λ_ij = √(N_j / N_i),     k_ij = 2π / ln λ_ij = 4π / ln(N_j / N_i),     e^(4π/k) = λ² = N_j / N_i.
```

These identities are exact, and so is the composition law λ_ij λ_jk = λ_ik. Both are kernel-checked in
[`lean/MathProofs/FractionalRoot.lean`](../../lean/MathProofs/FractionalRoot.lean)
(`exp_four_pi_div_k`, `two_pi_log_sqrt`, `root_ratio_compose`). The map is `EXPLICITLY_PRESENT` in the earlier π
work (`K_A = 4π/ln(3/2)`). It turns any ratio into a frequency, so by itself it selects nothing.

## 2. What existing WCT mathematics says (selection-rule audit)

| Source (commit) | What it establishes | Bearing on branch selection |
|---|---|---|
| `math` TORUS.md (`research/internal-frequency-discovery`) | Λ = R⁻²(a² + b²/η²). The flat Willmore shape η² = 1/2 gives N = a² + 2b². CLE8 has N = 2 and the lowest longitudinal excitation in its sector has N = 3, so √(3/2) is available. Only one upward √(3/2) step is possible from CLE8 (2-adic bound). | Availability, not occupation. The shape choice is conditional, and "CLE8 does not mandate excitation of the second mode". "Existence alone does not single out this ratio." |
| `wct-lean` FORMAL_COVERAGE_INDEX (CLE5/CLE8, `a1e3ab5`) | Exact flat-product torus eigenvalues; for fixed winding n = 1 the m = 0 mode is minimal. | States explicitly that these theorems do not derive the physical winding or selection rule. |
| `geometry_of_resonance` SECTOR_ASSIGNMENT_AUDIT (`9c7664f`) | The sector selector E_lock,min(n) = (2πn − S_σ)²/I_w exists for a declared ansatz. No independent integer sector assignment was recovered for GWTC, CMS, Fe II, Co II or LHCb. | "Element identity and ionization stage alone do not select the log-density winding of thousands of transitions." S_σ and I_w are not supplied for atoms. |
| `geometry_of_resonance` GEOMETRIC_SCALE_OPERATOR_AUDIT | P05's admissible set {√2, √3, √(3/2), √6, 2, 3, 6} is exact algebra in the 2–3–6 construction. | No operator links each norm to a physical observable. Fe II ≈ √(3/2) is classified as a numerical analogy. |
| `math` pi-derivation THEOREM_INVENTORY (PR 123) | T30 norm composition, T31 Weyl count πX/√2, T32 density of {a ln 2 + b ln 3}. | Ratios of the 2–3 lattice are dense, so they can approximate any target. |
| `mass` MASS_VALIDATION_PROTOCOL | Requires state and eigenvalue selection rules to be frozen before comparing spectra. | A procedural requirement, not a rule. |

A search of `math`, `geometry_of_resonance`, `eigen`, `mass`, `dimension`, `wct-lean`, `wct-fem` and `wct-pde`
found no occurrence of 11/3 or √(11/3). Nor did it find any ionization-dependent mode rule, or any result that
restricts which pairs (N_i, N_j) are physical. Every candidate constraint listed in the request (aspect ratio,
curvature and torsion, spin, winding, configuration, ionization, dimensionality, boundary conditions,
finite-wavenumber selection, energy minimization, stability, topology, degeneracy) is either absent or, where it
exists (Willmore shape, fixed-winding minimality, the lock energy), conditional and unapplied to atoms or binaries.

## 3. The 17 atomic spectra

All 17 spectra were measured from the NIST line lists of NIST PR 12 (`9129ce8`) with the unchanged canonical
scanner ([`calc/measure_spectra.py`](calc/measure_spectra.py)). Every best k reproduces PR 12's stored value
exactly. σ_k is the overdispersion-scaled 68% profile half-width; it is limited below by the grid step of 0.032.
The Cox p-value is PR 12's scan-adjusted value at 160 bins (threshold 0.00156 for 32 tests).

| Spectrum | Lines | best k (120 / 160 / 200 bins) | σ_k (160) | λ (160) | Cox p | bin-stable |
|---|---:|---|---:|---:|---:|---|
| Fe II | 9,447 | 31.33 / 31.33 / 31.33 | 0.16 | 1.2221 | 0.055 | yes |
| Fe I | 8,368 | 11.16 / 50.89 / 50.92 | 0.46 | 1.1314 | 0.618 | no |
| Fe III | 1,524 | 18.67 / 35.27 / 52.99 | 0.84 | 1.1950 | 0.736 | no |
| Cr I | 3,892 | 15.42 / 15.52 / 56.68 | 0.67 | 1.4992 | 0.837 | no |
| Ti I | 3,551 | 38.99 / 39.06 / 39.06 | 0.21 | 1.1745 | 0.003 | yes |
| Ti II | 1,578 | 15.99 / 66.26 / 66.23 | 0.43 | 1.0995 | 0.790 | no |
| Cr II | 3,898 | 19.11 / 19.17 / 23.79 | 0.25 | 1.3878 | 0.598 | no |
| Mn II | 2,584 | 14.94 / 15.13 / 23.63 | 0.64 | 1.5146 | 0.638 | no |
| Co II | 2,450 | 30.24 / 30.24 / 30.21 | 0.24 | 1.2309 | 0.237 | yes |
| Sc I | 1,751 | 14.75 / 26.17 / 26.11 | 0.46 | 1.2713 | 0.862 | no |
| V I | 3,663 | 14.94 / 35.56 / 74.75 | 0.72 | 1.1933 | 0.918 | no |
| V II | 2,751 | 16.47 / 16.53 / 45.45 | 0.64 | 1.4623 | 0.884 | no |
| Hf I | 5,102 | 16.82 / 27.67 / 27.70 | 0.60 | 1.2549 | 0.612 | no |
| W I | 6,840 | 16.72 / 73.32 / 73.38 | 0.62 | 1.0895 | 0.311 | no |
| W II | 2,604 | 21.56 / 45.83 / 67.21 | 2.16 | 1.1469 | 0.256 | no |
| Th I | 12,252 | 0.50 / 0.50 / 0.50 | 0.49 | (grid edge) | 0.346 | no |
| Th II | 6,230 | 20.76 / 49.84 / 49.65 | 0.64 | 1.1344 | 0.622 | no |

**Most spectra have no characteristic frequency to assign.** In 14 of 17 the maximum jumps between binnings (Th I
sits on the grid edge), so their "k" is the location of a noise maximum, not a measurement. Only Fe II, Ti I and
Co II give one frequency at all three resolutions. None of the 17 passes the correlated-background threshold;
Ti I comes closest at p = 0.003.

**Ionization.** For every element with more than one stage (Fe I/II/III, Ti I/II, Cr I/II, V I/II, W I/II,
Th I/II), at most one stage has a bin-stable peak. No ionization-to-branch relation can be measured from these
data, and none exists in the mathematics. `INVESTIGATION_INCOMPLETE` for the data, `NOT_ENTAILED` for the theory.

**Phases.** Within a spectrum the fitted phase is stable across binnings for Fe II (circular SD 0.006 rad), less
so for Co II (0.14) and Ti I (0.26). The phase is measured in ℓ = ln(σ/cm⁻¹). Under a change of units σ → cσ it
shifts by k ln c, so phases at different k, or in different coordinates (GWTC uses ln(M_c/M_⊙) and a different
sign convention), are not comparable invariants. No phase relation between branches is defined by WCT, and none
was tested beyond within-spectrum stability (`results/branches.json`).

## 4. Branch assignment

Frozen in [`calc/frozen.py`](calc/frozen.py) before any statistic was computed:

- **Eligibility.** Best k agrees across binnings to within 2 max(σ_k), and k > 5.
- **Branch width.** |ln λ²_obs − ln r| ≤ 2σ(ln λ²), with σ(ln λ²) = 4πσ_k/k².
- **GWTC.** k = 9.7 was published without a scan, so it has no formal uncertainty. σ_k = 0.166 is half the V3 scan
  step. The 11/3 assignment holds for σ_k = 0.094 to 0.332 (z = −0.30 to −0.09).

| System | k | λ | Nearest branch (N ≤ 12) | branch k | z | on √(3/2)? |
|---|---:|---:|---|---:|---:|---|
| Fe II | 31.327 ± 0.16 | 1.22210 | 2 → 3, √(3/2) = 1.22474 | 30.992 | −2.12 | no (just outside 2σ) |
| Co II | 30.245 ± 0.24 | 1.23090 | 2 → 3, √(3/2) | 30.992 | +3.06 | no |
| Ti I | 39.057 ± 0.21 | 1.17453 | 8 → 11, √(11/8) = 1.17260 | 39.461 | +1.93 | no |
| GWTC | 9.70 ± 0.17 | 1.91124 | 3 → 11, √(11/3) = 1.91485 | 9.672 | −0.17 | no |

Fe II and Co II straddle √(3/2) from opposite sides, and each misses it at about 2σ and 3σ. These σ_k are
statistical and grid-limited. Fe II's best k also moves by ±0.05 with the baseline width and to 31.14 for the
dominant reference alone, so a systematic allowance would bring Fe II inside a widened branch. That allowance was
not frozen in advance, so it is not applied.

## 5. Coincidence control

For each frozen branch set, the chance probability is the probability that each eligible system lands within its
own 2σ branch width if its k were drawn log-uniformly from [5, 80] (200,000 draws each). These are combined into
P(≥ observed hits) (`results/calibration.csv`).

| Branch set | ratios | hits | which | P(≥ hits by chance) |
|---|---:|---:|---|---:|
| H_CLE8 (2 → 3 only, TORUS.md) | 1 | 0 | none | 1.00 |
| H_P05 (2–3–6 scale set) | 7 | 0 | none | 1.00 |
| a² + 2b², N ≤ 6 | 6 | 0 | none | 1.00 |
| **a² + 2b², N ≤ 12 (primary)** | 21 | 2 | Ti I, GWTC | **0.46** |
| a² + 2b², N ≤ 27 | 84 | 2 | Ti I, GWTC | 0.88 |
| a² + b², N ≤ 12 | 14 | 0 | none | 1.00 |
| a² + 3b², N ≤ 12 | 11 | 0 | none | 1.00 |
| a² + ab + b², N ≤ 12 | 11 | 0 | none | 1.00 |
| a² + 5b², N ≤ 12 | 9 | 0 | none | 1.00 |
| all integers, N ≤ 12 (unrestricted rationals) | 45 | 2 | Ti I, GWTC | 0.77 |

- **The sets derived from WCT hit nothing.** The rule actually present in the mathematics (CLE8, 2 → 3) and the
  2–3–6 set both miss every eligible system.
- **The open spectrum hits only what chance predicts.** It hits two of four systems, against a chance rate of 32–41%
  per system.
- **No discrimination.** The unrestricted set of all integer ratios up to 12 hits the same two systems with the same
  ratios, so a² + 2b² adds no discrimination. Its only structural feature at this cap is the absence of 5 and 7
  (`five_not_represented`, `seven_not_represented`), and no observation falls near a ratio that needs them.
- **The atomic peaks do not cluster.** Across all 16 in-range atomic peaks, 5 fall within 2σ of an N ≤ 12 branch,
  against 8.9 expected for random frequencies (P(≥ 5) = 0.99). They are, if anything, sparser than chance.

## 6. Transition graph

Nodes are the represented norms ≤ 12: {1, 2, 3, 4, 6, 8, 9, 11, 12}, with degeneracies over ℤ² of
r(2) = 2, r(3) = 4 and r(11) = 4. Edges are all ordered pairs, labelled λ_ij (`results/graph.json`).

- **No edges are excluded.** WCT supplies no result that removes an edge.
- **Composition is trivial.** The composition law holds identically, so the graph generates discrete scale
  invariance only in the trivial sense that ratios compose.
- **Not a multiplication step.** TORUS.md's mechanism (multiplying by one element of norm N(w)) produces integer
  ratios only. Neither 3/2 nor 11/3 is such a step (`candidate_steps_not_integral`); each needs dividing out one
  prime factor and multiplying in another.
- **No route through 3.** 2 → 3 → 11 does not pass through 3 by any rule. 11 is a prime norm, (3, 1), unrelated to
  (1, 1) except that both are norms.
- **A consequence, not a prediction.** If the chain were physical, composition would give λ_{2,11} = √(11/2) =
  2.345 and k = 7.371. This follows from the hypothesis; it is not a prediction derived from WCT.

## 7. Classification

| Relationship | Class |
|---|---|
| λ = e^(2π/k); λ_ij = √(N_j/N_i) ⇔ k_ij = 4π/ln(N_j/N_i); composition λ_ij λ_jk = λ_ik | `EXPLICITLY_PRESENT` (exact; Lean) |
| N(a,b) = a² + 2b² as the flat spectrum at η² = 1/2 | `CONDITIONALLY_IMPLICIT` (shape selection assumed) |
| √(3/2) from CLE8 (N = 2) and its lowest longitudinal excitation (N = 3) | `CONDITIONALLY_IMPLICIT` (available; occupation not mandated) |
| Fe II λ ≈ √(3/2) | `STRUCTURAL_CORRESPONDENCE` at 0.22%; outside the frozen 2σ branch (z = −2.1) |
| Co II λ ≈ √(3/2) | `NUMERICAL_COINCIDENCE` (z = +3.1, not significant against Cox) |
| GWTC λ ≈ √(11/3) | `NUMERICAL_COINCIDENCE` (matched no better than by unrestricted integer ratios) |
| Ti I λ ≈ √(11/8) | `NUMERICAL_COINCIDENCE` (same) |
| The chain 2 → 3 → 11 | `NUMERICAL_COINCIDENCE`; no existing justification |
| A physical selection rule choosing (N_i, N_j) per system | `NOT_ENTAILED` |
| Ionization-dependent branch sectors | `NOT_ENTAILED` (theory); `INVESTIGATION_INCOMPLETE` (data: no stage pair with two measurable peaks) |
| Phase quantization by branch | `NOT_ENTAILED`; phases are coordinate-dependent and only within-spectrum stability is measurable |
| Collective clustering of atomic frequencies on fractional-root branches | not supported (P = 0.99) |

## 8. Prospective validation

No WCT-derived prediction is justified, because no selection rule exists to derive one from. To keep the question
testable without reclassifying any historical match, one conditional test is registered here. It belongs to the
hypothesis, not to WCT.

> **Conditional registration (H_CLE8).** If CLE8 → its lowest longitudinal excitation is the atomic branch, any
> future atomic or ionic NIST spectrum that is (i) bin-stable at 120/160/200 bins, (ii) significant against the
> fitted Cox background at the PR 12 threshold corrected for the number of spectra examined, and (iii) not
> previously scanned, must have k within 2σ_k of 30.992 (λ = √(3/2)). A bin-stable, Cox-significant peak elsewhere
> refutes H_CLE8 as a universal atomic branch.

The Fe II and GWTC frozen protocols are untouched. An independent test of k = 30.992 against k = 31.327 needs an
independently compiled Fe II list; on the current list the two are not distinguishable once overdispersion is
included.

## 9. What would change the verdict

1. A derivation, from WCT's action or boundary conditions, that selects (N_i, N_j) for a physical system before
   looking at data, and gives 3/2 for Fe II and 11/3 for GWTC (or other values) from the same rule.
2. More eligible systems. With only four bin-stable recurrences, and chance hit rates of 30–40% per system for any
   cap of 12 or more, no branch structure can be detected. Each additional Cox-significant, bin-stable recurrence
   tightens the test.

## Reproduction

See [README.md](README.md). Lean: 10 theorems, axiom-audited in CI. Python: `test.py` (23 checks) and
`calc/branches.py` regenerates every result file, compared with tolerance 1e-9.
