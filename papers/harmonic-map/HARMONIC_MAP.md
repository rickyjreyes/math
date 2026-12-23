# The WCT harmonic–subharmonic map, the torus spectrum and the double cover

**Final classification: `RIGOROUS_OBSTRUCTION`.** The original harmonic–subharmonic map is not a representation
of the conditional torus spectrum N = a² + 2b², exactly or approximately. Four exact obstructions are proved:

- the map's harmonic content spans less than a factor of 2;
- its depth of six is not a rotational symmetry set;
- its one sixfold structure does not extend to subharmonics;
- no rational relation k = (n/j)k₀ joins the candidate branches.

Separately, the double-cover (spin-structure) sectors of the torus give a
`PARTIAL_STRUCTURAL_CORRESPONDENCE`: the lowest transition of the doubly antiperiodic sector is exactly 3 → 11,
the GWTC branch of PR 124. This was found knowing the GWTC branch, it explains neither Fe II nor CMS, and nothing
in WCT selects that sector. **Physical branch selection remains `NOT_ENTAILED`**, and PR 124's negative result
stands.

No coefficient was refitted, no particle was relabelled, no frozen protocol or prediction was changed, and nothing
was published.

## 1. The original harmonic map, reconstructed

**Sources**
- `geometry_of_resonance/SM_Spectrum/_map.py`: its function block is byte-identical to `mass/_map.py`. It is
  vendored here as `calc/vendor_map_functions.py`, sha256 `032c0d76…`.
- *The Geometry of Resonance*, Zenodo 10.5281/zenodo.15644222 (2025-04-22, version 35 of concept 15266727), §73,
  eqs. (393)–(402), Table 13.
- The CSV archived with that record, `harmonic_subharmonic_mass_map.csv` (sha256 `a115ba98…`). All 885 rows
  reproduce from the GitHub functions, with a maximum relative difference of 2×10⁻¹³.

Git history in both repositories is squashed into single merge commits, so the commit that introduced the depth
is not recoverable. The manuscript is the earliest dated source.

**Equation and provenance inventory** (`results/reconstruction.json`):

| Element | Source | What it is |
|---|---|---|
| h = n/k, k ∈ {1,…,k_max} | eq. (401); `subharmonic_depth = 6` | a stated range; the manuscript gives "k ∈ [1, 6]" with no derivation |
| refined ratio n/(n+k) | eq. (402) | equals h/(h+1), the base factor evaluated at h |
| m_harmonic = m₀ h/(h+1) | eq. (393) | index interpolation; m₀ = 0.3877 MeV is a stored coefficient |
| Δ_topo = β((n mod 3) − 1)(−1)ⁿ | eq. (394) | a ℤ/6 function on integers (§3); β fitted |
| Δ_entropy, Δ_curv, Δ_inertia, Δ_hierarchy, Δ_chiral | eqs. (395)–(399) | chosen index functions with fitted coefficients |
| n = 3 neutrino multiplier ε_ν | code | target-specific branch |
| middle sector (7 coefficients) | code | applied only at h ∈ {12, 19, 53, 73, 91}, five hand-listed indices |
| heavy sector (13 coefficients) | code | index windows 19–73 and 91–123, W/Z sine break at 95, 96, Higgs term at 123 |
| particle labels | code | nearest observed mass (`argmin`), not a pre-observational assignment |

The SM v18 spectral-bridge audit (geometry_of_resonance, `docs/SM_V18_SPECTRAL_BRIDGE_AUDIT.md`) classifies all
of these as empirical, and its classification stands. What this reconstruction adds about the subharmonic part:

- **Most of the grid is redundant or empty.** The mass depends only on h = n/k, so (n, k) and (2n, 2k) are the same
  mode: 885 archived rows hold 559 distinct modes. Of the 723 modes at n ≤ 123, 343 sit at the 10⁻⁶ MeV clipping
  floor.
- **Subharmonics never reach the fitted light or middle sectors.** Routing is by exact float membership, so every
  non-integer h falls through to the light function with no correction, or to the heavy corrections.
- **Subharmonics are used once.** Of the 12 Table 13 entries, only the down quark, (n, k) = (5, 3), uses k > 1.
  The manuscript's statement that subharmonics reproduce the muon refers to n = 12, k = 1.
- **The depth was not set by the matches.** With the code's own nearest-mass rule, depth 3 is the smallest that
  produces the (5, 3) label. Depths 3–6 give identical labels for all 12 particles. Depths 8 and 11 would fit the
  down quark better (−2.9% and −1.2%, against +3.2%).
- **Origin of the six:** it was not derived from topology, boundary conditions or rotational symmetry (§2–3), and
  not optimized against the targets. The most specific supported reading is **numerical convenience**: a
  contiguous range that contains the one subharmonic the table uses.

## 2. Harmonic map versus fractional-root spectrum: obstructions

The torus spectrum gives masses m ∝ √N (the separated-field identity m = (ħ/c)√λ of DERIVATION_CLOSURE.md).
The ratio of two such masses is exactly the fractional-root recurrence λ_ij = √(N_j/N_i). This is the one exact
bridge between "mass map" and "recurrence". The original map cannot use it:

1. **Bounded harmonic content.** For h ≥ 1, h/(h+1) ∈ [1/2, 1) (`harmonic_base_bounded`). The harmonic term spans
   less than a factor of 2 (0.19–0.39 MeV), and all 12 target masses exceed m₀. Every mass ratio among the targets
   (0.511 to 173,000 MeV) is produced by fitted corrections. Torus mass ratios √(N_j/N_i) grow without bound, so
   no reparametrization of h maps base-term ratios onto torus ratios.
2. **The depth set is not a symmetry set.** A plane lattice admits rotation orders {1, 2, 3, 4, 6}
   (crystallographic restriction), and the hexagonal/A₂ rotation group ℤ/6 has element orders {1, 2, 3, 6}
   (`zmod_six_no_order_four_or_five`). The depth set {1,…,6} contains 5, which no lattice symmetry has, and 4,
   which ℤ/6 does not have. It is a contiguous range, not the orders of the 2–3–6 or A₂ geometry.
3. **The sixfold structure does not reach the subharmonics** (§3).
4. **No harmonic family in k joins the candidate branches.** With k = 4π/ln r, a relation k₁/k₂ = n/j requires
   r₁ʲ = r₂ⁿ. The candidate ratios 3/2 (Fe II, CLE8), 11/3 (GWTC) and 6 (CMS ≈ √6 in P05) are pairwise
   multiplicatively independent (`gwtc_fe_branches_independent`, `cms_fe_branches_independent`,
   `gwtc_cms_branches_independent`). So k_{n,j} = (n/j)k₀ cannot follow from the norm-ratio map for these
   branches, and it does not follow from any governing equation in the sources. As a check, the historical
   frequency ratios Fe II/GWTC = 3.2295, Fe II/CMS = 4.4588 and GWTC/CMS = 1.3806 lie no closer to rationals with
   denominator ≤ 6 than 45–79% of random ratios.

Of the routes the request lists:
- **Covering spaces:** they do relate to the torus (§3), but not to the harmonic map.
- **Spectral normalization, harmonic projection, curvature partition, rational phase locking:** each would need a
  forward map that none of the sources supplies.
- **Nonlinear corrections:** these are exactly the fitted Δ terms.

## 3. Möbius and double-cover closure

**What the original mathematics contains.** On integers, Δ_topo/β is −1, 0, 1, 1, 0, −1, repeating. It is
antiperiodic under n → n + 3 and periodic under n → n + 6 (`topo_antiperiodic`, `topo_period_six`), and equals
(2/√3) sin(π(n − 1)/3), a ℤ/6 character. So the original map does contain a sign double cover, but of the
**A₂ order-3 structure**: ℤ/3 lifted to ℤ/6, with shift-by-3 acting as −1. This is the pattern J³ = −1, J⁶ = 1,
not the requested J̃⁶ = −1, J̃¹² = 1. At a subharmonic index the code evaluates (h mod 3 − 1)(−1)^⌊h⌋, which takes
values outside {−1, 0, 1} at all 71 non-integer indices tested (fig. 3). The ℤ/6 structure is therefore not
connected to the subharmonic depth.

**The lifts as algebra.** ω = e^{2πi/3} has ω³ = 1; ζ = e^{iπ/3} has ζ³ = −1 and ζ⁶ = 1; its lift ζ̃ = e^{iπ/6} has
ζ̃⁶ = −1 and ζ̃¹² = 1 (`cyclic_lifts`). The lift always exists. It acts on a field only if the field carries
half-integer rotation charge.

**Three mechanisms that are not equivalent:**

| Mechanism | What makes ψ(θ+2π) = −ψ(θ) | Status in WCT |
|---|---|---|
| Scalar phase winding | impossible: integer winding is 2π-periodic (`integer_winding_periodic`) | the WCT field is a scalar |
| Spinorial rotation | half-integer angular momentum (`half_integer_antiperiodic`) | postulated (the "optional" spinor extension, eq. 24, §8; the Dirac-like equation of §16), not derived |
| Möbius orientation holonomy | ψ is a section of a twisted line bundle, or carries a π gauge holonomy | not present: WCT sets A = ∇φ (eqs. 309, 319), so F = 0 and the holonomy is e^{2πin} = 1 |

The manuscript's derivations of spin-½ do not close:
- §57.3 and §59.2 embed S¹ in S², which is simply connected and gives a scalar no double-valuedness.
- §61.4's two-layer field (A e^{i(mθ−ωt)}, A e^{i((m+1)θ−ωt+π)}) has integer windings m and m + 1. Both
  components return to themselves after 2π (`two_layer_periodic`). The constant offset π does not make the field
  antiperiodic.

So the double cover is **mathematically available but not entailed** by the WCT field equations.

**What the double cover does to the torus.** Take the double cover as given and let the field be antiperiodic in
none, one or both torus cycles (the four spin structures). In units of N/4,

4N = (2a + s_a)² + 2(2b + s_b)²,    s = 0 periodic, 1 antiperiodic.

The doubly covered torus contains all four sectors at once (A² + 2B², split by the parities of A and B). Their
spectra lie in fixed residue classes (`aa_residue`, `ap_residue`, `pa_residue`), and the gaps
(`antiperiodic_sector_gaps`, `sector_levels_attained`) fix each sector's lowest transition:

| Sector | Levels (4N) | Lowest transition | λ² | k = 4π/ln λ² |
|---|---|---|---:|---:|
| PP (periodic) | 0, 4, 8, 12, … | 4 → 8 (first nonzero pair) | 2 | 18.129 |
| AP | 1, 9, 17, 25, … (≡ 1 mod 8) | 1 → 9 | 9 | 5.719 |
| PA | 2, 6, 18, 22, … (≡ 2 mod 4) | 2 → 6 | 3 | 11.438 |
| AA (both antiperiodic) | 3, 11, 19, 27, … (≡ 3 mod 8) | **3 → 11** | **11/3** | **9.672** |

This corrects a remark in PR 124's report (§6) without changing its frozen results. There, 11 was called
"unrelated to (1, 1) except that both are norms". In fact 3 = N(1, 1) and 11 = N(3, 1) are the two lowest
odd–odd representations: the ground and first excited states of the AA sector.

**Restrictions the topology imposes.** Within a sector, the residue class removes levels: AA allows only 4N ≡ 3
(mod 8), so 5, 7 and 9 are forbidden there. Transitions between sectors would change the spin structure, which no
continuous evolution of the field can do (the same conservation as W2 in WINDING_SELECTION_ANALYSIS.md). None of
this restricts the harmonic indices or subharmonic denominators of the original map, which has no torus in it.

## 4. Physical selection

Target-blind candidates for selecting a branch, each checked against the sources:

| Mechanism | Result |
|---|---|
| Energy minimization | Selects PP, the zero-mode sector (sector ground energies 0 < 1 < 2 < 3). It excludes AA, so it cannot select the GWTC branch. |
| Topological sector conservation | Keeps whatever sector a system starts in. It does not choose one (cf. W2). |
| The manuscript's spin identification (antiperiodic ⇔ spin-½) | Puts fermionic atomic transitions in A sectors and the bosonic gravitational-wave signal in P. The retrospective matches need the opposite: GWTC in AA, Fe II nowhere. This identification cannot be the rule. |
| Phase locking W1, lock energy (geometry_of_resonance) | Selects a winding n for a given curve and weight. It supplies no torus sector, and no atomic or binary inputs. |
| Curvature confinement, spectral gaps, mode competition, boundary conditions, matrix elements, observable projection | No derivation in any source maps a physical system to a sector or to a transition. |

No selection mechanism was omitted by the simplified fractional-root investigation. The original equations do not
contain one, and the double-cover structure adds sectors without choosing between them.

## 5. Observable frequencies

For a selected recurrence k = 2π/ln λ = 4π/ln λ² (FractionalRoot.lean). The π is the 2π of that definition,
doubled by the square root. It is not a geometric closure, and PR 123's verdict
(`PI_TRANSFORMATION_EXCLUDED_UNDER_EXISTING_ASSUMPTIONS`) is unchanged. The original harmonic map has no frequency
observable at all. Its output is a mass, so it generates no logarithmic frequency family. The relation
k_{n,j} = (n/j)k₀ is obstructed for the candidate branches (§2.4).

## 6. Cross-domain comparison (retrospective, after the mathematics)

The four sector values were compared once with the historical targets. LHCb's 3.512912913 is exactly CMS/2 and
is excluded as dependent. CMS has no frequency uncertainty in the source records.

| Target | k | Nearest sector | Relative distance | z | Within 2σ |
|---|---:|---|---:|---:|---|
| GWTC | 9.700 | AA (9.672) | +0.29% | +0.17 | yes, for every frozen σ (z = 0.09–0.30) |
| Fe II | 31.327 | PP (18.13) | +73% | +83 | no |
| CMS | 7.026 | AP (5.719) | +23% | — | no |

- **Chance.** A log-uniform k on [5, 80] falls within 2σ of one of the four sector values with probability 0.10
  (0.06–0.20 across the frozen GWTC σ). If any transition among each sector's lowest three levels counts, the
  probability is 0.17 (0.09–0.32).
- **Not a prediction.** The 11/3 assignment was known from PR 124 before the sectors were computed, so the AA
  agreement is not a prediction. The wider rule includes 30.992 (PP 8 → 12, the CLE8 √(3/2)), which Fe II misses
  at 2.1σ as before.
- **No new prediction.** The sector values are fixed mathematics, but without a rule that assigns systems to
  sectors they do not predict any frequency.

## 7. Lean verification

`lean/MathProofs/HarmonicMap.lean` contains 17 theorems in `ReyesMath.HarmonicMap`. All were kernel-checked in CI
using only `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`, `admit` or new axioms:

- **Original map:** `topo_values`, `topo_antiperiodic`, `topo_period_six`, `zmod_six_no_order_four_or_five`,
  `harmonic_base_bounded`.
- **Double cover:** `integer_winding_periodic`, `two_layer_periodic`, `half_integer_antiperiodic`,
  `cyclic_lifts`.
- **Sectors:** `aa_residue`, `ap_residue`, `pa_residue`, `antiperiodic_sector_gaps`, `sector_levels_attained`.
- **Nonuniqueness and independence:** `gwtc_fe_branches_independent`, `cms_fe_branches_independent`,
  `gwtc_cms_branches_independent`.

## 8. Classification of each relationship

| Relationship | Class |
|---|---|
| Original map ≡ torus spectrum (any normalization or reparametrization of h) | `RIGOROUS_OBSTRUCTION` (bounded base term; depth set not a symmetry set) |
| Subharmonic depth 6 from topology, symmetry or boundary conditions | `RIGOROUS_OBSTRUCTION` (contains 5; not ℤ/6 orders); origin: numerical convenience |
| Δ_topo as a ℤ/3 → ℤ/6 sign double cover | exact on integers (Lean); not extended to subharmonics |
| Torus mass ratio = fractional-root recurrence, m ∝ √N | exact identity, conditional on m = (ħ/c)√λ and on N = a² + 2b² |
| Double-cover lift J̃⁶ = −1, J̃¹² = 1 | mathematically available; not entailed for the scalar WCT field |
| Manuscript spin-½ constructions (§57.3, §61.4) | `RIGOROUS_OBSTRUCTION` (2π-periodic as written) |
| AA sector ground transition = 11/3 = GWTC branch | `PARTIAL_STRUCTURAL_CORRESPONDENCE` (exact mathematics; retrospective match; 10% chance level) |
| k_{n,j} = (n/j)k₀ between the candidate branches | `RIGOROUS_OBSTRUCTION` (multiplicative independence) |
| Physical selection of sector or branch | `NOT_ENTAILED` |

## 9. Unresolved obligations

1. A derivation that the WCT field is a section of a twisted bundle or a spinor, from the action rather than as
   the "optional" extension of eq. 24, with a rule that assigns each physical system's spin structure before data.
2. A forward map from torus eigenvalues to line-density or chirp-mass recurrences. Without one, a sector
   transition is not an observable.
3. A physical reason the flat η² = 1/2 torus applies at all (TORUS.md, conditional).
4. A mass spectrum with harmonic content: a confinement operator whose eigenvalue ratios produce the hierarchy
   without the fitted Δ terms (the open gate 3 of the SM v18 audit).
5. If such a rule were derived, a prospective test on systems not yet examined, with sectors frozen beforehand.

**Manuscript.** Not drafted. The contributions are a reconstruction, a set of obstructions and one retrospective
structural correspondence. On their own they do not support a publishable positive claim. The report and the Lean
file are the record.

## Figures

- `figures/fig1_original_map.png`: the original map; repeated modes, the clipping floor and the Table 13 entries
  marked.
- `figures/fig2_sectors.png`: the four sector spectra with their lowest transitions, and the retrospective target
  comparison.
- `figures/fig3_topo_z6.png`: Δ_topo as a ℤ/6 character on integers, and its values at subharmonic indices.

## Reproduction

From `papers/harmonic-map`: `python3 test.py` (34 checks), then `cd calc && python3 reconstruct.py && python3
sectors.py`. Both scripts regenerate `results/` and verify the vendored sources' hashes. `make_figures.py` redraws
the figures. CI: `.github/workflows/harmonic-map.yml`.
