# Harmonic–subharmonic map and double-cover sectors

Reconstruction of the original WCT harmonic–subharmonic mass map (h = n/k, k ≤ 6), its relation to the
conditional torus spectrum N = a² + 2b², and the double-cover (spin-structure) sectors of that torus. Report:
[HARMONIC_MAP.md](HARMONIC_MAP.md). Classification: `RIGOROUS_OBSTRUCTION`, with one retrospective
`PARTIAL_STRUCTURAL_CORRESPONDENCE`; selection `NOT_ENTAILED`.

| Path | Content |
|---|---|
| `calc/vendor_map_functions.py` | lines 1–66 of `geometry_of_resonance/SM_Spectrum/_map.py`, byte for byte (sha256 checked) |
| `data/harmonic_subharmonic_mass_map.csv` | CSV from Zenodo 10.5281/zenodo.15644222 (CC BY 4.0; sha256 checked) |
| `calc/reconstruct.py` | reproduces the archived map; redundancy, routing, Table 13, depth diagnostic, Δ_topo, dynamic range |
| `calc/sectors.py` | spin-structure sector spectra; retrospective target comparison; chance levels; ratio test |
| `calc/make_figures.py` | figures 1–3 |
| `calc/compare.py` | compares regenerated results with the archive (relative tolerance 1e-9) |
| `test.py` | 34 regression checks |
| `../../lean/MathProofs/HarmonicMap.lean` | 17 kernel-checked theorems |

`sectors.py` reads the frozen GWTC widths from `../fractional-root/calc/frozen.py` (PR 124), unchanged.
