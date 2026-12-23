# Fractional-root spectral quantization

Investigation of whether atomic and gravitational log-frequencies occupy fractional-root branches
λ = √(N_j/N_i) of the conditional flat toroidal spectrum N(a,b) = a² + 2b². The full report is in
[FRACTIONAL_ROOT.md](FRACTIONAL_ROOT.md). The verdict is `NOT_ENTAILED` by current WCT.

| Path | Content |
|---|---|
| `calc/frozen.py` | every admissible set, cap, eligibility rule, branch width and null, fixed before analysis |
| `calc/measure_spectra.py` | measures the 17 spectra from the NIST line lists (needs a NIST checkout; not run in CI) |
| `calc/branches.py` | branch assignment, calibration against chance and alternative forms, clustering, transition graph |
| `calc/compare.py` | compares regenerated results with the archive |
| `results/` | `spectra_inventory.csv`, `assignments.csv`, `calibration.csv`, `branches.json`, `graph.json`, checks |
| `test.py` | 23 regression checks on the archived results |
| `../../lean/MathProofs/FractionalRoot.lean` | 10 kernel-checked theorems (composition, scale-winding inverse, norm identity, non-representation of 5 and 7, candidate steps not integral) |

## Regenerating

From `papers/fractional-root`:

```bash
python3 test.py
```

```bash
cd calc && python3 branches.py
```

To re-measure the spectra, check out `rickyjreyes/NIST` at the PR 12 head (`9129ce8`) and run:

```bash
NIST_REPO=/path/to/NIST NIST_EXPANDED=/path/to/NIST/validation/expanded_spectra python3 calc/measure_spectra.py
```

The script asserts that every best k equals PR 12's stored value. The CI workflow
`.github/workflows/fractional-root.yml` runs the Lean kernel check with an axiom audit, the regression tests, and
the regeneration comparison.
