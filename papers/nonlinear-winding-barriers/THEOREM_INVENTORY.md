# Theorem and dependency inventory

Statements called PROVED have written proofs in [main.tex](main.tex) and [PROOFS.md](PROOFS.md). FORMALLY VERIFIED applies only to the reductions specified in [LEAN_VERIFICATION.md](LEAN_VERIFICATION.md). A classification by prior art is independent of proof status.

| Target | Verdict | Exact scope and location |
|---|---|---|
| T1 | PROVED · KNOWN RESULT for underlying estimates | Section 2, Theorem 1. Exact normalization, sharp mass envelope, equality trajectories. Global $H^2$ theory in $d\le3$. Higher-dimensional dynamics CONDITIONAL on regularity. |
| T2 | PROVED | Section 2. All ground waves for arbitrary shell multiplicity. Phase rotations leave distinct frequencies distinct. Known pair selection, general finite-support proof elementary. |
| T3 | PROVED | Sections 2–3. Square completion, quantitative distance and boundedness. Uniform compactness below dimension four. Strong compactness of whole sublevels in $H^2$ REFUTED. |
| T4 | PROVED | Section 3, Theorem 2. Positive attained point cost and all-time margin below it. The topology input is a KNOWN RESULT. |
| T5 | PROVED · optimality of the segment REFUTED | Section 5. Exact segment peak $3/16$, restricted minimax $1/6$, strict improvement using third harmonics. Sections 6–7 distinguish the two costs. |
| T6 | PROVED · NOVELTY UNRESOLVED | Sections 3, 5–7. Effective lower bound, fixed-box sharp power two, general leading shell problem, pair expansion, exact low-dimensional equality near onset and certified separation at finite parameter. |
| T7 | PROVED · KNOWN RESULT for the capacity threshold | Section 4. Smooth defect cost zero in $d\ge4$. Reversal stays positive on fixed tori. A universal dimension law does not follow. |
| Numerical stationary branches | NUMERICALLY SUPPORTED | Sections 11–12. Full minimax value away from onset and location of the equality boundary remain OPEN. |
| Lean | FORMALLY VERIFIED | 21 algebraic, topological and conditional declarations including the integer witness. The entire continuum package remains OPEN for formalization. |

## Extensions in requested order

1. **Infinite volume, PROVED in specified settings.** Section 8 gives a whole-space relative-energy inequality about a nonzero background. Global winding needs an appropriate loop or boundary class.
2. **Localized costs, PROVED with restrictions.** Theorem 7 gives uniform total point costs on expanding boxes and uniform total reversal cost in 1D. The cost per volume tends to zero in those cases. A higher-dimensional transition scaling law remains OPEN.
3. **Conservative flow, PROVED variationally and CONDITIONAL dynamically.** Section 9 establishes a fixed-mass barrier for mean intensity $m\ge3\beta_H/(4\gamma)$ in low dimension. The lower-density classification remains OPEN.
4. **Localized zero background, REFUTED as a global point criterion.** Orbital tracking on a prescribed moving contour is CONDITIONAL.
5. **Reconnection, REFUTED for positive excess in scoped GC204.** Fourth-order constrained reconnection remains OPEN.
6. **Discrete metastable levels, PROVED by example.** Section 10 supplies a sideband test and an explicit excited local minimum modulo phase. A unique energy level for each topological sector is unsupported.
7. **Escape rates, CONDITIONAL.** Section 10 gives the exact finite-dimensional action identity. No universal noise law or infinite-dimensional prefactor was established.
8. **RCA, CONDITIONAL.** The spectral gain correspondence holds after a positive scalar identification. A general nonlinear equivalence remains OPEN.

## Dependency inspection

Snapshots precede this work. The table records relevant material inspected, not a line-by-line audit of every repository. All repository links refer to Richard J. Reyes.

| Repository | Snapshot and relevance |
|---|---|
| [math](https://github.com/rickyjreyes/math/tree/b59519cbaa8936bee3f3184973503e2cf151aff9) | E13 already proves the gradient factor and dissipation. E61 already derives the periodic linear threshold and distinguishes the continuum. Existing fixed-mass minimizers and orbital stability in the separate conservative model do not imply a point margin. |
| [wct-pde](https://github.com/rickyjreyes/wct-pde/tree/36b03a753811f1cc080b6e8c59c523438e2ac5cf) | Real scalar gradient baseline, independent complex conservative equation and spectral tools. The real energy convention differs by a factor of two on real fields. |
| [wct-fem](https://github.com/rickyjreyes/wct-fem/tree/961a3023db3e5b1cf85c35649a44de268f9d34fc) | Used the actual triangular and tetrahedral mesh and matrix routines. The new point constraint and potential quadrature are documented separately. |
| [wct-lean](https://github.com/rickyjreyes/wct-lean/tree/a1e3ab515589332b5a1fb62a77f0faddef5f4378) | Canonical proof inventory and version context. Existing declarations do not discharge the new compactness and Fourier obligations by citation. |
| [geometry_of_resonance](https://github.com/rickyjreyes/geometry_of_resonance/tree/9c7664fe468c5081e7028a4b94bcacff35cee5e0) | Winding selection analysis and active log-domain map distinguish a declared nonvanishing contour from selection of a physical integer. An energy condition here can supply nonvanishing in the periodic model only. |
| [eigen](https://github.com/rickyjreyes/eigen/tree/fc6e6eb46e9ef3d1d274dbb13547b7952d98e9a7) | Fixed-norm spreading obstruction in the positive spatial model. Different signs, domain and constraints prohibit direct transfer. |
| [mass](https://github.com/rickyjreyes/mass/tree/d2598396de81bb013fff05dc4fdedb5a725913cb) | Independent mass-scale validation remains open. Neither $M$ nor a barrier height supplies a particle mass. |
| RCA | The requested repository returned 404 and was absent from the accessible inventory. Checked the [author's release description](https://rickyjreyes.github.io/publications/recursive-ai-propagation-correction-criticality.html) and [R28 scalar Lean source](https://github.com/rickyjreyes/cryptography/blob/c368f51c81b5c21f9490478d906f767cc77b2de2/lean/ReleaseProofs/R28_RecursiveInstability.lean). No inference about inaccessible content. |

### Scope of prior proofs

- [E13](../band-pass-amplitude-negative-gradient-flow/main.tex) uses $r=\mu-b k_0^4$, $a=2bk_0^2$. The expansion of the squared operator gives exactly those coefficients. The case $k_0=0$ has $a=0$ and follows directly.
- [E61](../e61-pattern-formation-threshold/main.tex) supplies the dispersion symbol. [Finite Fourier subspace noninvariance](../finite-fourier-coordinate-subspace-noninvariance/main.tex) explains why a two-mode truncation can miss an energy reduction. [E18](../wct-e18-exact-gradient-lyapunov/main.tex) is a related Lyapunov calculation.
- The scoped statements [GC200](../../reyes-problem-repository/scoped/GC200.md), [GC204](../../reyes-problem-repository/scoped/GC204.md), [GC209](../../reyes-problem-repository/scoped/GC209.md), [GC248](../../reyes-problem-repository/scoped/GC248.md) and [GC268](../../reyes-problem-repository/scoped/GC268.md) are problem specifications. GC200 fixes modulus and sector. GC209 has trivial $\pi_3(S^1)$ by the real lift. GC248 assumes an $S^1$ homotopy. GC268 assumes a positive sampling margin. The present result supplies such a margin in a restricted low-energy regime. GC204 has the exact zero-excess resolution in Section 9.
- [Whole-space minimizers](../whole-space-fourth-order-cubic-quintic-minimizers/main.tex), [orbital stability](../orbital-stability-fourth-order-cubic-quintic/main.tex) and [weighted phase locking](../weighted-closed-loop-phase-locking/main.tex) address different constraints. None licenses treating a torus plane wave as a self-bound particle.
