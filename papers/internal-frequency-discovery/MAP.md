# Equation map and discovery ledger

[Derivations](README.md) · [Angular spectrum](TORUS.md) · [Machine-readable graph](graph.json) · [File index](index.tsv) · [Repository revisions](revisions.tsv) · [Historical sample](history.tsv)

## Scope

The 38 B edges retain the dependencies, assumptions and statuses of the [October cross-paper graph](https://github.com/rickyjreyes/geometry_of_resonance/blob/9c7664fe468c5081e7028a4b94bcacff35cee5e0/audit/cross_paper/DERIVATION_GRAPH.json). Its [source ledger](https://github.com/rickyjreyes/geometry_of_resonance/blob/9c7664fe468c5081e7028a4b94bcacff35cee5e0/audit/cross_paper/SOURCE_LEDGER.json) reports 22 paper extractions. Those are prior work. I1–I13 are the additional tests. Edges include failed implications. Reading the graph as a chain of unconditional theorems would be incorrect.

All 1,630 Markdown, Lean, TeX and publications.json paths in the pinned trees were text-scanned. The index gives up to eight matching line numbers per theme per file. Themes are torus/helix, Koide, logarithmic scale, winding, carrier, curvature and target strings. They are retrieval aids, not proof classifications. The target scan includes unrelated occurrences such as a solver residual. The historical sample covers 33 file-revision records, including repeated or renamed files. Review included the archived and revised R10, the original R14 and R16 PDFs, R21, and historical equation ledgers. The [publication index](https://github.com/rickyjreyes/rickyjreyes.github.io/blob/bbd681924963089ead574ffcf3b98ffc765dd8d4/data/publications.json) supplies chronology. Repository record dates can differ from paper dates.

This is not a complete line-by-line review of all historical branches, deleted material or external PDFs. Some large binary originals including R07 were unavailable through file retrieval. Corresponding Lean and equation sources were used where available. No claim of historical priority is made. No new physical inputs or data fits were used. [PR 121](https://github.com/rickyjreyes/math/pull/121) and [PR 122](https://github.com/rickyjreyes/math/pull/122) are antecedents, not empirical validation.

## Dependency paths

| Sources by Richard J. Reyes | Quantity entering the next step | Result and remaining freedom |
|---|---|---|
| [R01](https://doi.org/10.5281/zenodo.15644222), 22 Apr 2025, [R02](https://doi.org/10.5281/zenodo.15596159), 26 Apr 2025, B01–10 | Background, action and spatial dispersion | Background and coefficients precede band selection. The damped reduction is conditional. Independent scales do not cancel merely by using natural units. |
| [R06](https://doi.org/10.5281/zenodo.17081283), 13 Aug 2025, [dimension](https://github.com/rickyjreyes/dimension/tree/06104ec432000830b614c553f6ed36c422902797/lean/ReleaseProofs) | Dimension and regularity | A threshold for pointwise control supplies neither a saturation fraction nor a winding integer. |
| [R07](https://doi.org/10.5281/zenodo.17578766), 8 Sep 2025, [R08](https://doi.org/10.5281/zenodo.17732648), 16 Sep 2025, [E61](../e61-pattern-formation-threshold/main.tex) | Finite band, energy projection, carrier | A preferred spatial squared magnitude and band width. Angular projection in TORUS gives a tie condition, not a sequence selector. |
| [R09](https://doi.org/10.5281/zenodo.17459463), 27 Oct 2025, [R10](https://doi.org/10.5281/zenodo.20533537), 11 Nov 2025 and 3 Jun 2026 revision | Spectral square root and density-weighted curvature | [R54](https://github.com/rickyjreyes/geometry_of_resonance/blob/9c7664fe468c5081e7028a4b94bcacff35cee5e0/lean/ReleaseProofs/R54_SpectralGeometricBridge.lean) needs geometric matching. Solenoidal support does not determine the domain length. |
| R14, 10 Dec 2025, CLE5 and CLE8, Dec 2025, R16, 10 Mar 2026 | Spin, aspect, pitch and angular eigenvalue | I1–I9. See README and TORUS for normalization conflict, reciprocal log shifts and exclusions. |
| [Geometric audit](https://github.com/rickyjreyes/geometry_of_resonance/blob/9c7664fe468c5081e7028a4b94bcacff35cee5e0/docs/GEOMETRIC_SCALE_OPERATOR_AUDIT.md), B32–34 | Three samples, two-dimensional centered plane, six directed differences | Centered cosine norm squared 3/2 and Cartan eigenvalues 1, 3 are representation invariants. For a coefficient map with specified gain, physical scale transfer still requires the observable action. |
| [Dilation](https://github.com/rickyjreyes/eigen/blob/fc6e6eb46e9ef3d1d274dbb13547b7952d98e9a7/docs/phase_ii/COVARIANT_DILATION_THEOREM.md), [binding](../strict-subadditivity-fourth-order-cubic-quintic/main.tex), B11–22, B36 | Shape, fixed mass and radius | The positive covariant functional and competing-sign binding functionals have different dilation signs. Their virial equations cannot be imposed on a single state by name alone. |
| [PDE](https://github.com/rickyjreyes/wct-pde/tree/36b03a753811f1cc080b6e8c59c523438e2ac5cf/formal), [FEM](https://github.com/rickyjreyes/wct-fem/tree/961a3023db3e5b1cf85c35649a44de268f9d34fc/lean), [Lean](https://github.com/rickyjreyes/wct-lean/blob/a1e3ab515589332b5a1fb62a77f0faddef5f4378/WCTLean/Models/D4Binding.lean) | Discretization, mass and binding certificates | Fixed numerical parameters and periodic box scales are inputs. No conversion of their units to catalogue log intervals was found. |
| [R25](https://doi.org/10.5281/zenodo.22665914), [R26](https://doi.org/10.5281/zenodo.22666758), [R27](https://doi.org/10.5281/zenodo.22666935), 8 Sep 2026 | Closure, filament phase flux and nonlinear transfer | B23–31. Quantized loop circulation, dissipative estimates and a specified log interval are distinct. R27's positive modal energy and quartic loss are insufficient to equate the three. |
| [Fe II](https://github.com/rickyjreyes/NIST/blob/502e3ea29d0d52e343e840cdbadf97958c2d8a4f/README.md), 28 May 2026, [GWTC](https://github.com/rickyjreyes/GWTC/blob/9b6581ee5ddc3674f77bfa692941c5b0159ec586/README.md), 26 Aug 2026 and later freezes | Frequency estimator and phase | Empirical values are EXPLICITLY_PRESENT. They cannot close an upstream equation in an independent derivation. |

## Two additional eliminations

**Loop closure.** R10 Example B uses pitch per turn. R16 uses pitch per radian. With $p$ per radian, $x=(p/R)^2$ and positive pitch, one helix turn has length $S=2\pi R\sqrt{1+x}$. Its integrated curvature, torsion and combined magnitude are respectively

$$
\int\kappa\,ds=\frac{2\pi}{\sqrt{1+x}},\quad
\int\tau\,ds=2\pi\sqrt{\frac{x}{1+x}},\quad
J=\int\sqrt{\kappa^2+\tau^2}\,ds=2\pi.
$$

The last identity is EXPLICITLY_PRESENT in both R10 versions. Any positive density weight leaves the average of the constant magnitude unchanged. A pitch variation changes mass while preserving J. The [fixed-sector minimum](https://github.com/rickyjreyes/geometry_of_resonance/blob/9c7664fe468c5081e7028a4b94bcacff35cee5e0/docs/WINDING_SELECTION_ANALYSIS.md) is $(2\pi n-m\Phi_\Omega-J)^2/I$ for $I=\int ds/w$. One turn of a nonzero-pitch helix is open. Equating its torsion integral to a closed-frame holonomy silently drops a seam. At x = 1/2 the torsion integral is $2\pi/\sqrt3$. If it were the entire holonomy, exact lock would require $n=1+m/\sqrt3$, impossible for nonzero integer m. Thus even that proposed identification fails to select the near-match.

**Carrier and radius.** Combine [L1–L3](https://github.com/rickyjreyes/geometry_of_resonance/blob/9c7664fe468c5081e7028a4b94bcacff35cee5e0/docs/cross_paper/LOCALIZATION_AND_DOMAIN_SELECTION.md) and B36 within the same closure convention. Put $D=a_4+\kappa_r/\delta_r^2$, $C=\beta Q/2$, with $G,H,Q$ the gradient, Laplacian and quartic integrals. The weak-field symbol selects $k_*^2=a_2/(2D)$. The leading dilation energy at dimensionless dilation t is $DH/t^4-a_2G/t^2+C/t^3$. Stationarity eliminates the common coefficient.

$$
2a_2Gt^2=4DH+3Ct,\qquad
k_*^2 t^2 G/H=1+\frac{3Ct}{4DH}.
$$

Thus in the negligible quartic limit the carrier times the dilated gradient-to-Laplacian length tends to unity, independently of the coefficients. This is an asymptotic statement under the weak-density expansion, not an identity with a torus radius. For the exact L2 stationarity equation the right side acquires the correction

$$
-\frac{\kappa_r}{4D\delta_r^2 H}
\int |\Delta\psi|^2\left[4-\frac{4+y}{(1+y)^2}\right],\quad
y=\frac{|\psi|^2}{t^3\delta_r^2}.
$$

This follows by differentiating the quotient term. The correction is nonpositive. The carrier here is still the weak-field reference. The residual shape and density terms explain why a bare coefficient cancellation need not select the angular tie or a log period.

## Minimal missing inputs and verdicts

- **IMPLICITLY_DERIVABLE** under stated mathematical hypotheses. Reciprocal contrasts, the divisibility bound, the exact toroidal triple test, the Koide incompatibility and the carrier-radius elimination. These are audit deductions. Priority beyond the inspected sources is unassessed.
- **CONDITIONALLY_IMPLICIT** for the mass contrast at normalized spin one-half or the specified flat shape. **NUMERICAL_COINCIDENCE** describes the evidentiary status of its proximity to Fe II. Targets were visible during exploration. No independent uncertainty band justifies calling it a hit.
- **STRUCTURAL_CORRESPONDENCE** for a shared log harmonic. For a single spatial phase $q$ along arclength and a positive observable X, constant log frequency requires $q=k\,d\ln X/ds$ wherever the derivative exists, with matching endpoint changes. A constant spatial carrier on a radius gives a log derivative proportional to radius. A positive single-valued X on a closed loop has zero net log increment. It cannot lift a nonzero winding by this real log alone.
- **NOT_ENTAILED** for both observed k values by the composed equations. At the closure level the minimum missing scalar per domain is the physical log length per turn $L_i/n_i$. Its ratio alone would fix the frequency ratio. Holding every spatial solution fixed, rescaling either unspecified log interval by any positive factor and inversely rescaling its frequency preserves closure and all spatial constraints. This freedom applies to the tested equations before imposing observed endpoints. A common interval would give a rational winding ratio but no selected pair. For a physical prediction one also needs a state and measurement map that carries a period to a line-count or chirp-mass density. An energy-level difference and a binary chirp mass are distinct maps.
- Phase requires its own reference. In $\theta=k\ln(X/X_0)+\phi$, changing $X_0$ to $aX_0$ adds $k\ln a$ to the compensating phase. Even after fixing units the phase-only minimizer admits a constant shift. Neither 1.0982350914698238 nor the frequency ratio 3.229539238375763 was independently selected.
- **INVESTIGATION_INCOMPLETE** for a universal statement across all historical versions. No missing physical endpoint law was recovered in the inspected revisions. Existing frozen protocols are unchanged.
