# Geometric transfer: closed loops, curvature, torsion and holonomy

Mechanisms A and B of the request. Calculations: [geometry.py](calc/geometry.py) (20 checks), [a2_braid.py](calc/a2_braid.py) (11 checks). Output: [geometry.json](results/geometry.json).

## 1. What a geometric π can and cannot do

The proposed relation is $P_G=\pi P_A$ between two log periods ([PI_DERIVATION.md](PI_DERIVATION.md) §1). A geometric mechanism must supply a physical log increment equal to π times another. Geometry offers π in three forms:

1. **Path-length ratios.** Circumference to diameter and semicircle to radius both equal π. Semicircle to diameter is π/2, and circumference to radius is 2π.
2. **Angles.** Swept angles, curvature integrals, holonomy and Gauss–Bonnet totals are rational multiples of π.
3. **Conformal and spectral constants.** Examples are the Weyl constant and lattice volumes ([MONODROMY_ANALYSIS.md](MONODROMY_ANALYSIS.md) §5).

A ratio of two quantities of the same form is π-free: two angles, two lengths, or two spectral logs. π survives only in a ratio of mixed form. This is the geometric statement of the π-degree ledger.

## 2. Closed loop versus radial path (mechanism A)

Suppose an atomic observable integrates a log rate along a radius ρ and a gravitational one integrates the same rate along a semicircle of that radius. The log increments then differ by exactly π. The construction needs:

- **(A1)** a common log rate $d\ln X/ds$ along both paths;
- **(A2)** a law assigning the radius to the atomic domain and the semicircle to the gravitational domain;
- **(A3)** for a full circle, a multivalued X, since for single-valued positive X on a closed loop $\oint d\ln X = 0$ (Lean `closed_loop_log_increment`).

The inspected sources contain none of A1–A3. R14 and R16 assign a helical filament to each charged lepton. They do not assign different paths of one filament to atomic and gravitational observables. The semicircle–radius pairing is **permitted** by Euclidean geometry and **selected** by nothing in WCT. Choosing semicircle/radius rather than semicircle/diameter (π/2) or circle/radius (2π) would be a retrospective choice.

## 3. Helix curvature and torsion (mechanism B)

For a helix of radius R and pitch p per radian, $\kappa=R/(R^2+p^2)$, $\tau=p/(R^2+p^2)$ and $\sigma=\sqrt{\kappa^2+\tau^2}=1/\sqrt{R^2+p^2}$. Over swept angle Θ, with arclength $\sqrt{R^2+p^2}\,\Theta$:

| Integral | Full turn | Half turn |
|---|---|---|
| $\int\kappa\,ds$ | $2\pi R/\sqrt{R^2+p^2}$ | $\pi R/\sqrt{R^2+p^2}$ |
| $\int\tau\,ds$ | $2\pi p/\sqrt{R^2+p^2}$ | $\pi p/\sqrt{R^2+p^2}$ |
| $J=\int\sigma\,ds$ | $2\pi$ | $\pi$ |

J equals the swept angle **for every pitch**. It is an angle-counting invariant: J/π measures half-turns. An open helix of n half-turns has J = nπ. A seam at angle Θ gives J = Θ. The ratio of the J values of two helices is a ratio of swept angles, a rational number when both close on the torus.

J would supply the π of the hypothesis only if the gravitational log period were J times a spectral log, $P_G = J\cdot\ln\sqrt{3/2}/(\text{one half-turn})$. That is an identification of a geometric angle with a number of atomic log periods. It is the mixed-type law of [PI_DERIVATION.md](PI_DERIVATION.md) §5, not a consequence of the helix.

### Pitch convention

R10 measures pitch per turn and R16 per radian, so $x_{\rm turn}=4\pi^2x_{\rm rad}$. The factor enters x inside a square root, $\lambda=\sqrt{1+x}$, not as an exponent of the step. Swapping the conventions gives log frequencies 998.47 or 4.1445 ([normalization.py](calc/normalization.py)), neither near either target. The 2π of the convention cannot become a factor π between log periods.

## 4. Total curvature, Fenchel and Fáry–Milnor

| Theorem | Statement | Equality value |
|---|---|---|
| Fenchel | closed curve: $\int\kappa\,ds\ge2\pi$ | 2π (planar convex) |
| Fáry–Milnor | knotted closed curve: $\int\kappa\,ds>4\pi$ | strict (no equality) |
| Planar winding | $\int\kappa\,ds=2\pi n$ | rational multiple of 2π |

The equality cases produce rational ratios. Torus knots on the Willmore torus ($\eta^2=1/2$) give total curvature and torsion that vary continuously with the knot type. Values from geometry.py in units of 2π:

| (p, q) | $\int\kappa/2\pi$ | $\int\tau/2\pi$ | $J/2\pi$ |
|---|---|---|---|
| (1, 0) | 1 | 0 | 1 |
| (0, 1) | 1 | 0 | 1 |
| (1, 1) | 1.24845 | −0.87451 | 1.86673 |
| (2, 3) | 3.33909 | −2.08972 | 4.57324 |
| (3, 2) | 3.08295 | −2.08972 | 4.75992 |
| (2, 5) | 5.20432 | −2.43816 | 6.27724 |
| (3, 4) | 4.56945 | −2.99189 | 6.44001 |

The two planar circles give the Fenchel value exactly. No pair of curves has a J ratio of π. These are transcendental-looking numbers that change with η. With a continuous family of values, some curve approximates any target. That is availability, not selection.

## 5. Gauss–Bonnet and holonomy on the torus

The torus of revolution has total Gaussian curvature 0. The outer half ($K>0$) carries $+4\pi$ and the inner half $-4\pi$. Their ratio is −1. Parallel transport around a meridian or a latitude produces holonomy angles that are integrals of K over a region, again angles. Any ratio of two holonomies is a ratio of angles. Holonomy cannot turn a spectral log into π times itself without a mixed-type identification.

## 6. Conformal structure of the Willmore torus

A torus of revolution with aspect $\eta=r/R$ is conformal to a flat torus with period ratio $\eta/\sqrt{1-\eta^2}$. The π in both conformal periods cancels.

| η² | period ratio |
|---|---|
| 0.1 | 1/3 |
| 0.5 | 1 |
| 0.8 | 2 |

The Willmore shape is conformally square. Its flat Laplacian spectrum is the norm form $a^2+2b^2$ only in the coordinates of [TORUS.md](../internal-frequency-discovery/TORUS.md). Its conformal invariants contain no π.

## 7. A₂, SU(3), braids and the (2, 3, 6) triangle group (mechanism E)

| Structure | Invariant | π content |
|---|---|---|
| A₂ weights | $\lVert\mu\rVert^2=2/3$ | none |
| A₂ roots | six, squared length 2 | none |
| Cartan matrix | eigenvalues 1, 3 | none |
| Coxeter element | rotation 2π/3 | rational angle |
| Reduced Burau, full twist | $(\sigma_1\sigma_2)^3=t^3I$ | a phase at $\lvert t\rvert=1$, a gain at real t |
| Manuscript operator T | $T^\dagger T=6$, singular value √6 | none |
| (2, 3, 6) | angles π/2 + π/3 + π/6 = π; reciprocals sum to 1 | ratio π by definition of the angle π/p |
| Fibonacci anyons | log ratio → $(1+\sqrt5)/2$ | none |

The (2, 3, 6) ratio of angle sum to reciprocal sum is π for **every** triangle group, because the vertex angle is π/p by definition. It converts "fraction of a half turn" into radians. Using it between two physical domains would need one domain counted in half-turn fractions and the other in radians. That is the same unit mismatch as reading $k_G\ln\lambda_A=2$ as radians.

The 2/9 phase lock: $\delta_{\rm lock}=f_p\lVert\mu\rVert^2$ is a pure number read in radians, and the manuscript says so after Eq. 114. With the poloidal fraction from consistent saturation, $f_p=1/2$ and $\delta_{\rm lock}=1/3$ ([NORMALIZATION_AUDIT.md](NORMALIZATION_AUDIT.md) §2). Neither value is a rational multiple of π.

## 8. Result

| Mechanism | Produces π? | Selected by WCT? |
|---|---|---|
| Path ratios | yes (permitted) | no |
| Helix J | angles, π per half turn | no identification with a log period |
| Fenchel and Fáry–Milnor | rational multiples of 2π | n/a |
| Torus knots | continuous values | no |
| Gauss–Bonnet and holonomy | angles | n/a |
| Conformal modulus | π cancels | n/a |
| A₂, braids, triangle groups | rational angles, algebraic gains | n/a |

Geometry supplies π only as an angle or a length ratio. Turning that π into a ratio of log periods needs a law that converts angle into a multiple of the atomic log step. WCT contains no such law.
