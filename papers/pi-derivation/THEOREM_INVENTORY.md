# Theorem inventory

Each result has a status:

- **Lean**: kernel-checked in [PiTransfer.lean](../../lean/MathProofs/PiTransfer.lean). No `sorry` or `admit`, and no new axioms. The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`.
- **Symbolic**: verified by exact computer algebra in a named script, which raises on failure.
- **Numeric**: checked at 50-digit or double precision against a stated tolerance.
- **Cited**: a classical theorem used without formal proof.

Mathematical results are kept separate from physical premises. A premise is never upgraded to a theorem by being used inside one.

## A. Mathematical results

| # | Statement | Status | Location |
|---|---|---|---|
| T1 | $2\pi/P_A=\pi\cdot2\pi/P_G\iff P_G=\pi P_A$ for nonzero periods | Lean | `freq_eq_pi_mul_iff` |
| T2 | With $\lambda_A=\sqrt{3/2}$: $k_G\ln\lambda_A=2$, $k_A\ln\lambda_A=2\pi$, $k_A=\pi k_G$ | Lean | `chain_constants` |
| T3 | Active-domain closure $k_iL_i=2\pi n_i$ gives $k_An_GL_A=k_Gn_AL_G$ | Lean | `closure_cross` |
| T4 | $\pi a\ne b$ for rational $a\ne0$, b | Lean | `pi_mul_rat_ne` |
| T5 | Rung domains (widths $D_iP$, integer windings) never give $k_A=\pi k_G$ | Lean | `not_pi_of_rung_domains` |
| T6 | Periods $q_A\ln r_A$, $q_G\ln r_G$ with rational q and $r_G^m=r_A^n$ never differ by a factor π | Lean | `not_pi_of_dependent_bases` |
| T7 | Fixed-offset transitions of a geometric ladder are geometric with the same ratio | Lean, Symbolic | `transitions_geometric`; observable_map.py |
| T8 | Chirp mass is homogeneous of degree one | Lean | `chirp_homogeneous` |
| T9 | A degree-d observable divides the log frequency by d | Symbolic | observable_map.py |
| T10 | Positive periodic X has zero net log increment over a period | Lean | `closed_loop_log_increment` |
| T11 | $\lvert e^{(s+i\nu)(L+i\theta)}\rvert=e^{sL-\nu\theta}$ | Lean | `monodromy_modulus` |
| T12 | A half turn multiplies that modulus by $e^{-\nu\pi}$ | Lean | `half_turn_factor` |
| T13 | d = 3 phase indicial polynomial factors as $(p+2)(p-3)(p^2-p+4)$; the quadratic has no real root | Lean | `indicial_d3_phase`, `indicial_d3_quadratic_pos` |
| T14 | $4/\ln(3/2)\ge8$ | Lean | `kG_ge_eight` |
| T15 | No exponent below 3, including $\sqrt{15}/2$, equals $4/\ln(3/2)$ | Lean | `exponent_ne_kG`, `sqrt15_half_lt_three` |
| T16 | Triangle-group identity: angles π/2 + π/3 + π/6 = π, reciprocals sum to 1 | Lean | `triangle_236` |
| T17 | Cole–Hopf $\nabla^2e^u=e^u(\nabla^2u+(\nabla u)^2)$ exactly; differs from $\lvert\nabla u\rvert^2$ for complex u | Symbolic | log_domain.py |
| T18 | $r^p\cos n\theta$ is harmonic iff $p=\pm n$ | Symbolic | log_domain.py |
| T19 | $z^{s+i\nu}$ is harmonic, with $\ln\lvert z^{s+i\nu}\rvert=s\ln r-\nu\theta$ | Symbolic | log_domain.py |
| T20 | Helix: $\int\sigma\,ds$ equals the swept angle for every pitch | Symbolic | geometry.py |
| T21 | Torus of revolution: Gauss–Bonnet total 0, outer half 4π, inner half −4π | Symbolic | geometry.py |
| T22 | Conformal modulus of a torus of revolution is $\eta/\sqrt{1-\eta^2}$ | Symbolic | geometry.py |
| T23 | The printed R16 Eq. 22 has first integral $d(e^f)/dr=Ce^{\kappa r}/r$ | Symbolic | geometry.py |
| T24 | Bilaplacian indicial roots are 0, 2, 2−d, 4−d, all real (d = 1…6) | Symbolic | monodromy.py |
| T25 | Singular profile $Ar^{-2}$: $A^2=-8a_4(d-4)(d-6)/\beta$, real for β > 0 only when 4 < d < 6 | Symbolic | monodromy.py |
| T26 | d = 5 linearization roots $-\tfrac12\pm\tfrac12\sqrt{13\pm4\sqrt{15}i}$ (amplitude), real (phase) | Symbolic | monodromy.py |
| T27 | Mellin transform of a log cosine has poles at $2\pm ik$ | Symbolic | monodromy.py |
| T28 | $r(N)=2\sum_{d\mid N}\chi_{-8}(d)$ for $N=a^2+2b^2$ | Numeric (N < 200), Cited (genus theory) | monodromy.py |
| T29 | $2L(1,\chi_{-8})=\pi/\sqrt2$ | Numeric (10⁻⁵), Cited (class number formula) | monodromy.py |
| T30 | Norm composition $N(ac-2bd,ad+bc)=N(a,b)N(c,d)$ | Symbolic | torus_spectrum.py |
| T31 | Weyl count of $a^2+2b^2\le X$ approaches $\pi X/\sqrt2$ (relative error 1.1 × 10⁻⁵ at X = 10⁶) | Numeric | torus_spectrum.py |
| T32 | $\{a\ln2+b\ln3\}$ approximates $\pi\ln(3/2)$ to 9.1 × 10⁻⁶ with $\lvert a\rvert,\lvert b\rvert\le1786$ | Numeric | torus_spectrum.py |
| T33 | R14 (12) and (115) give x = 1 at s = ½; printed (13), (116) give ½ | Symbolic | normalization.py |
| T34 | R14 (6) and R16 (31) agree only where $x(x+2)^2=0$ | Symbolic | normalization.py |
| T35 | R16 (53) with + sign has no real solution; with − sign $\sigma_*=1/4$ | Symbolic | normalization.py |
| C1 | Hermite–Lindemann: $\ln(3/2)$, $4/\ln(3/2)$, $\tfrac12\ln(3/2)$ are transcendental | Cited | not in Mathlib v4.23 |
| C2 | Irrationality of π | Cited, and used in Lean via Mathlib `irrational_pi` | Mathlib |
| C3 | Fenchel and Fáry–Milnor inequalities | Cited | geometry.py |
| C4 | Hardy and Rellich thresholds for complex exponents | Cited | monodromy.py |

## B. Premises (not theorems)

| # | Premise | Source | Used where |
|---|---|---|---|
| P1 | Log-periodic observables are modeled as $\cos(k\ln X+\varphi)$ | Fe II and GWTC scans | throughout |
| P2 | Active-domain closure $k_iL_i=2\pi n_i$ | request §3 | T3, T5 |
| P3 | Atomic ladder ratio $\sqrt{3/2}$ (flat torus N = 2 → 3, or printed R14 x = ½) | TORUS.md, R14, R16 | T2, recovery table |
| P4 | WCT functional P09 Eq. 8 with positive coefficients | LOCALIZATION_AND_DOMAIN_SELECTION.md | T24–T26 |
| P5 | Mass from the curvature scale $\sigma=mc/\hbar$ | R16 Eq. 25 | LOG_DOMAIN_ANALYSIS.md §4 |
| P6 | Mass from the spectral eigenvalue $M\propto\sqrt\Lambda$ | R09 | TORUS.md |

## C. Exclusions proved, conditional on stated premises

| # | Excluded class | Depends on |
|---|---|---|
| E1 | Both domains bounded by rungs of one ladder | T5, P2 |
| E2 | Both log periods rational multiples of logs of multiplicatively dependent ratios (includes rational-degree observables of one ladder) | T6 |
| E3 | Gravitational frequency an algebraic imaginary exponent | T1, C1 (and T14, T15 for the WCT exponents explicitly) |
| E4 | Gravitational log period a log-spiral monodromy with algebraic pitch | T11, T12, C1 |
| E5 | π from a ratio of two angles (curvature, holonomy, Gauss–Bonnet, A₂, triangle groups) | T20, T21, T16, rationality of the angles |
| E6 | π from the observable map | T7–T9 |
| E7 | π from the toroidal spectral density | T27–T29 |
| E8 | π from a normalization or pitch-convention choice | T33, normalization.py |

## D. What is not proved

- That WCT **selects** √(3/2). TORUS.md shows it is available on the flat Willmore torus, not occupied.
- That no future WCT law could couple a gravitational exponent to $\ln\lambda_A$. That would be a new law, which the request forbids introducing.
- Exclusion of two spectral ladders with multiplicatively **independent** algebraic ratios satisfying $r_G=r_A^{\pi q}$. The Gelfond–Schneider theorem forbids $r_G=r_A^{\beta}$ for algebraic irrational β. It does not apply to the exponent π, and current transcendence theory cannot exclude this case. No WCT mechanism produces such a pair.
