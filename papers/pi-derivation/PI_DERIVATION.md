# Does WCT force π between the atomic and gravitational log frequencies?

**Richard J. Reyes, Wave Confinement Theory research program. Investigation of 22 December 2026.**

**Verdict: `PI_TRANSFORMATION_EXCLUDED_UNDER_EXISTING_ASSUMPTIONS`.** Under every mechanism the current WCT equations supply, the ratio of the two log periods is rational or algebraic, never π. Section 5 states exactly what a new law would have to provide and why even that law cannot make the relation exact with algebraic coefficients. The investigation recovers neither observed frequency, nor their ratio, nor the gravitational recurrence.

[Geometric transfer](GEOMETRIC_TRANSFER.md) · [Log domain](LOG_DOMAIN_ANALYSIS.md) · [Monodromy](MONODROMY_ANALYSIS.md) · [Normalization audit](NORMALIZATION_AUDIT.md) · [Theorems](THEOREM_INVENTORY.md) · [Obstructions](OBSTRUCTION_LEDGER.md) · [Calculations](calc/) · [Lean](../../lean/MathProofs/PiTransfer.lean) · [Figures](figures/)

## 1. What the proposed chain says

Write a log-periodic mode as $\cos(k\ell+\varphi)$ with $\ell=\ln X$. Its log period is $P=2\pi/k$. The chain

$$
\sqrt{3/2}\;\longrightarrow\;k_A=\frac{4\pi}{\ln(3/2)}=30.9924833557\;\longrightarrow\;k_G=\frac{4}{\ln(3/2)}=9.8652138495
$$

is equivalent to each of the following exact statements ([convention.py](calc/convention.py), [Lean](../../lean/MathProofs/PiTransfer.lean) `freq_eq_pi_mul_iff`, `chain_constants`):

| Form | Statement |
|---|---|
| Log periods | $P_A=\ln\sqrt{3/2}=0.2027326$, $P_G=\pi P_A=0.6369031$ |
| Recurrence factors | $\lambda_G=\lambda_A^{\pi}=(3/2)^{\pi/2}=1.8906168$ |
| Phase per atomic step | the atomic phase advances $2\pi$ rad, the gravitational phase exactly $2$ rad |
| Coordinate exponent | $k_G$ is the atomic frequency read in the coordinate $\ln(M^{\pi})$ |
| Cyclic frequency | $k_G$ is twice the atomic cyclic frequency $k_A/2\pi$ |
| Active domains | $n_A L_G/(n_G L_A)=\pi$ under $k_iL_i=2\pi n_i$ |

The first arrow contains no physics: $k=2\pi/\ln\lambda$ is the definition of a log frequency, and its π is the 2π of the Fourier convention. The second arrow is the whole claim. Because $k_A$ carries one factor of π and $k_G$ none, $P_G$ must carry one more factor of π than $P_A$.

## 2. Where π can enter: the π-degree ledger

Count the power of π in a log period when every other factor is an algebraic number or the logarithm of one.

| Source of log periodicity | Log period | π degree of P | Frequency k | π degree of k |
|---|---|---|---|---|
| Spectral ladder with algebraic ratio λ | $\ln\lambda$ | 0 | $2\pi/\ln\lambda$ | 1 |
| Closure angle $2\pi q$ times a log pitch c | $2\pi qc$ | 1 | $1/(qc)$ | 0 |
| Imaginary scaling exponent ν | $2\pi/\nu$ | 1 | ν | 0 |
| Observable of rational homogeneity degree d | multiplies P by d | 0 | divides k by d | 0 |

The atomic candidate is a spectral ladder (degree 1 in k). The hypothesized gravitational frequency has degree 0. So the transformation requires the two domains to be **of different type**. One must be spectral and the other angle-generated or exponent-generated. Two spectral ladders give a ratio $\ln\lambda_G/\ln\lambda_A$ with no π. Two angle-generated domains give a ratio of pitches with no π.

This is the mechanism by which π would emerge. It is also where it fails, as Section 4 shows.

## 3. The observable maps cannot supply π

Transition wavenumbers $E_{j+\Delta}-E_j=E_0\lambda^j(\lambda^\Delta-1)$ and chirp masses of pairs $(\lambda^j,\lambda^{j+\Delta})$ are geometric in j with the **same** ratio λ ([observable_map.py](calc/observable_map.py), Lean `transitions_geometric`, `chirp_homogeneous`). Each fixed offset Δ only shifts the phase by $k\ln g(\Delta)$. Degree-one homogeneity carries the ladder's log period unchanged into both observables. A π cannot originate in either observable map unless one map had homogeneity degree π relative to the other. No WCT mass or energy law has an irrational exponent: R09 uses $M\propto\sqrt\Lambda$, and R16 uses $m\propto\sigma$.

So π would have to be present already in the ladders or the domains themselves.

## 4. Every mechanism in current WCT, tested

| Route | What the existing equations give | Obstruction |
|---|---|---|
| A. Circumference versus diameter | Ratios π, π/2 and 2π for path pairs | A log increment proportional to arclength around a closed loop needs a multivalued field. For single-valued positive X, $\oint d\ln X=0$ (Lean `closed_loop_log_increment`). Open semicircle against radius gives π only if two observables integrate a common log rate over different paths. No WCT law assigns those paths. |
| B. Curvature, torsion, holonomy | Helix $J=$ angle swept (2π per turn, π per half turn, any pitch). Gauss–Bonnet on the torus gives 0, and the outer half gives 4π. The Fenchel and Fáry–Milnor equality cases are rational multiples of 2π. Torus-knot integrals on the Willmore torus vary continuously. | Ratios of angular invariants are rational. π survives only when an angle is divided by a non-angular quantity: the mixed type of Section 2. |
| C. Log curvature flow (R16) | Stationary states are harmonic. Single-valued harmonic functions have integer exponents $r^{\pm n}$. Analytic $z^{s+i\nu}$ has $d\ln\lvert\psi\rvert/d\theta=-\nu$. The printed filament reduction (R16 Eq. 22) has a radial log rate $\kappa-1/r$. | A real log increment from an angle needs $\nu\ne0$, which is not single-valued. A filament increment of π needs a radial extent $\pi/\kappa=\pi R$, outside the thin-filament regime. R16 also writes $\lvert\nabla u\rvert^2$ where complex u requires $(\nabla u)^2$. |
| D. Toroidal spectrum, Willmore shape | Weyl count $\sim(\pi/\sqrt2)X$. Dirichlet series $2\zeta(s)L(s,\chi_{-8})$ with a single pole at $s=1$. Conformal modulus $\eta/\sqrt{1-\eta^2}$, which is 1 (square) at $\eta^2=1/2$. | π enters the density of states as a constant, so in log coordinates it is the additive phase $\ln(\pi/\sqrt2)$. The spectral measure has no complex poles and hence no intrinsic log frequency. Conformal periods carry π on both sides, so it cancels. |
| E. A₂, SU(3), braids, (2,3,6) | Cartan eigenvalues 1 and 3, singular value √6, Coxeter rotation 2π/3, Burau full twist $t^3I$, (2,3,6) angles summing to π, Fibonacci log ratio → golden ratio | Angles are rational multiples of π and gains are algebraic. No operator here maps a spectral log period to π times itself. |
| F. Complex scaling, monodromy | Linear WCT operators have real indicial roots in every dimension. A singular self-similar profile of the L1 functional exists only for $4<d<6$ when β > 0, which is P09's sign. Linearizing about it gives $\nu=0.95025$ (d = 5). With β < 0 in d = 3 it would give $\nu=\sqrt{15}/2$ and $\sqrt{4\sqrt{73}-5}/2$. | These ν are algebraic. $4/\ln(3/2)$ is transcendental by Hermite–Lindemann, so no algebraic exponent equals it (Lean proves the explicit cases: `exponent_ne_kG`, `kG_ge_eight`). |

Two theorems close the spectral routes outright.

**Theorem 1 (rung domains).** If both active domains end on rungs of one log step P, with integer windings, then $k_A/k_G=n_AD_G/(n_GD_A)\in\mathbb Q$, which is never π (Lean `not_pi_of_rung_domains`). This includes every domain bounded by members of the finite ladders $N_j=2^{D-j}3^j$.

**Theorem 2 (dependent bases).** If $P_A=q_A\ln r_A$ and $P_G=q_G\ln r_G$ with rational $q_A,q_G$ and $r_G^m=r_A^n$, then $P_G\ne\pi P_A$ (Lean `not_pi_of_dependent_bases`). This covers every rational-degree observable of one geometric ladder.

## 5. What a successful mechanism would need, and why exactness still fails

The only open configuration is the mixed type: the atomic log period is spectral, $P_A=\ln\sqrt{3/2}$, while the gravitational one is generated by an angle or an imaginary exponent. Then

$$
\frac{k_A}{k_G}=\frac{2\pi}{\nu\,\ln\sqrt{3/2}}\qquad\text{or}\qquad \frac{k_A}{k_G}=\frac{2\pi\,q\,c}{\ln\sqrt{3/2}} .
$$

π appears naturally. Equality with π requires $\nu=2/\ln\sqrt{3/2}=4/\ln(3/2)$, or a log pitch $c=\ln\sqrt{3/2}/(2q)$. The required exponent is a transcendental number. Any exponent fixed by a polynomial indicial equation with algebraic coefficients is algebraic. So exact equality needs an equation whose coefficients already contain $\ln(3/2)$. That would be a law coupling the gravitational exponent to the atomic spectral ratio. No such law exists in the inspected WCT sources, and inserting one would put the answer in by hand.

The manuscript's own caveat after Eq. 114 identifies the same issue for the 2/9 phase lock: a product of two dimensionless invariants is read as radians. The hypothesis $k_G\ln\lambda_A=2$ is a statement of that kind. It equates a gravitational phase in radians with twice an atomic step count.

## 6. Normalization audit (summary)

Full details are in [NORMALIZATION_AUDIT.md](NORMALIZATION_AUDIT.md).

- R14 saturation, Eqs. (12) and (115), forces $x=1$ at spin one-half. The printed $x=1/2$ in Eqs. (13), (69) and (116) contradicts it. With consistent saturation the R16 step is √2 ($k=18.129$), not √(3/2).
- The manuscript's phase lock uses $f_p=1/3$ (Eq. 112), which is the value at the printed $x=1/2$. With $f_p=x/(2s+x)$, saturation ($x=1$) gives $f_p=1/2$. Under that normalization $f_p\lVert\mu\rVert^2=1/3$, not 2/9.
- R16 Eq. (53) needs a minus sign: $\sigma\approx\sigma_*-(a+b\cos\phi)^2$. Absorbing the offset changes Koide Q.
- CLE4 treats $\sigma_*$ as an inverse squared length, while CLE7, CLE9 and CLE10 treat it as an inverse length. The CLE8 mode is poloidal, with eigenvalue $1/r^2$, so CLE9 should read $r=1/\sigma_*$.
- Per-turn and per-radian pitch differ by $4\pi^2$ inside $\sqrt{1+x}$, giving $k=998$ or $4.14$. No reading puts π into a log period.

√(3/2) survives only through the flat Willmore torus transition $N=2\to3$ ([TORUS.md](../internal-frequency-discovery/TORUS.md)). Even there, availability is not selection.

## 7. Empirical context (retrospective diagnostics only)

| Quantity | Value | Note |
|---|---|---|
| Observed ratio | 3.229539 | 2.799% above π |
| $k_A$ against Fe II 31.32653 | −1.08% | 10.5 grid steps |
| $k_G$ against GWTC 9.7 | +1.70% | inside the frozen acceptance band [9.5, 10.0] |
| π-free pair: $k_A$ against the GR equal-mass twin-remnant 9.763204 (PR 121) | ratio 3.17442 | within 1.04% of π with no π in either mechanism |
| Fe II alone, primary/secondary peak, frozen width 6 bins | 3.20007 | secondary k = 9.7893 |
| Fe II alone, widths 9–10 bins | 3.22830 | secondary k = 9.6939, λ = 1.91202 |
| Fe II alone, widths 3–14 bins | 3.165 to 3.239 | moves with smoothing |

The near-π ratio, and even the frozen GWTC frequency, can be reproduced inside the Fe II catalogue by changing one smoothing choice ([nist_secondary.py](calc/nist_secondary.py), [figure 2](figures/fig2_diagnostics.pdf)). This does not show that the gravitational signal is an artifact. It shows that a ratio near π does not need two physical domains. Proximity to π is therefore not evidence for a π law.

## 8. Separate recovery report

| Target | Recovered? | Status |
|---|---|---|
| Atomic frequency 31.3265 | No | $4\pi/\ln(3/2)$ is conditional on selecting the N = 2 → 3 transition. It misses by 1.08%. |
| Gravitational frequency 9.7 | No | No WCT gravitational ladder or exponent produces it. $4/\ln(3/2)$ was not derived. |
| Ratio 3.2295 | No | π is excluded under existing assumptions. The observed value varies with smoothing inside Fe II alone. |
| Atomic recurrence 1.2221 | Conditionally available | √(3/2) is permitted by the flat torus spectrum but not selected. It is 0.216% above. |
| Gravitational recurrence 1.9112 | No | $(3/2)^{\pi/2}=1.8906$ was not derived. The torus norms approximate any step arbitrarily well (figure 2b), so approximation proves nothing. |

## 9. Nonlinear corrections

Section 6 of the request applies only after a leading-order transformation has been derived independently. None was derived, so no correction was computed and the 2.799% gap was not modelled. Fitting it would violate the protocol.

## 10. Scope and limits

- Targets were known throughout. This is retrospective model inspection, and no frozen prediction or protocol was changed.
- The exclusion covers the mechanisms the inspected WCT equations supply. Two configurations remain open, and both need a new law: two spectral ladders with multiplicatively independent algebraic ratios, where transcendence theory cannot exclude $r_G=r_A^{\pi q}$; and a mixed-type coupling whose coefficients contain $\ln(3/2)$.
- Hermite–Lindemann is not in Mathlib v4.23. The transcendence step is a cited classical theorem. Lean proves the explicit numerical exclusions and the rational cases.
- "Permitted by the mathematics" and "selected by it" are kept distinct throughout. The torus spectrum permits √(3/2), and also permits $(3/2)^{\pi/2}$ to any accuracy. It selects neither.
