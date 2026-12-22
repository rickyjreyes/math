# Complex scaling, monodromy and spectral measure

Mechanisms D and F of the request. Calculations: [monodromy.py](calc/monodromy.py) (29 checks), [torus_spectrum.py](calc/torus_spectrum.py) (10 checks). Output: [monodromy.json](results/monodromy.json), [torus_spectrum.json](results/torus_spectrum.json). Lean: `monodromy_modulus`, `half_turn_factor`, `indicial_d3_phase`, `indicial_d3_quadratic_pos`, `kG_ge_eight`, `exponent_ne_kG`.

## 1. Why complex scaling is the natural source of a π-free gravitational frequency

A field behaving as $r^{s+i\nu}$ has $\mathrm{Re}\,r^{s+i\nu}=r^s\cos(\nu\ln r)$. Its log frequency is ν itself, with no 2π. That is the π-degree-0 frequency the hypothesis assigns to the gravitational domain ([PI_DERIVATION.md](PI_DERIVATION.md) §2). If an atomic spectral ladder has $k_A=2\pi/\ln\lambda_A$ and a gravitational complex exponent has $k_G=\nu$, then

$$
\frac{k_A}{k_G}=\frac{2\pi}{\nu\ln\lambda_A}.
$$

The π appears with no artificial insertion. **This is the strongest candidate mechanism found.** The relation $k_A=\pi k_G$ then requires $\nu=2/\ln\lambda_A=4/\ln(3/2)$.

## 2. Indicial roots of the WCT operators

The WCT functional (P09 Eq. 8, L1 in [LOCALIZATION_AND_DOMAIN_SELECTION.md](https://github.com/rickyjreyes/geometry_of_resonance/blob/9c7664fe468c5081e7028a4b94bcacff35cee5e0/docs/cross_paper/LOCALIZATION_AND_DOMAIN_SELECTION.md)) is

$$
F=a_4\lVert\Delta\psi\rVert^2-a_2\lVert\nabla\psi\rVert^2+\frac\beta2\lVert\psi\rVert_4^4+\kappa_rJ,\qquad a_4,a_2,\beta,\kappa_r>0 .
$$

**Linear operators.** For radial $r^p$ in dimension d:

| Operator | Roots | Real? |
|---|---|---|
| Laplacian | $0,\;2-d$ | yes |
| Bilaplacian | $0,\;2,\;2-d,\;4-d$ | yes, d = 1…6 verified |

Complex exponents would need an inverse-square potential above the Hardy constant $(d-2)^2/4$, or an inverse-quartic one above the Rellich constant $d^2(d-4)^2/16$. L1 contains neither.

**Singular self-similar profile.** Balancing $a_4\Delta^2\psi$ against $\beta\psi^3$ gives $\psi_s=Ar^{-2}$ with

$$
A^2=-\frac{8a_4(d-4)(d-6)}{\beta}.
$$

With β > 0 (P09) a real profile exists only for $4<d<6$. In the integer case d = 5 it is $A^2=8a_4/\beta$.

**Linearization about the profile.** $L_4(p)-8c\,(d-4)(d-6)=0$, where c = 3 for the amplitude mode and c = 1 for the phase mode, and $L_4(p)=p(p-2)(p+d-2)(p+d-4)$:

| Case | Polynomial | Roots | Imaginary part ν |
|---|---|---|---|
| d = 5, amplitude | $p^4+2p^3-5p^2-6p+24$ | $-\tfrac12\pm\tfrac12\sqrt{13\pm4\sqrt{15}\,i}$ | 0.950246574 |
| d = 5, phase | $p^4+2p^3-5p^2-6p+8$ | $-2,\;1,\;-\tfrac12\pm\tfrac{\sqrt{17}}2$ | none (real) |
| d = 3, β < 0, amplitude (outside WCT) | $p^4-2p^3-p^2+2p-72$ | $\tfrac12\pm\tfrac12\sqrt{5\pm4\sqrt{73}}$ | $\tfrac12\sqrt{4\sqrt{73}-5}=2.700741$ |
| d = 3, β < 0, phase (outside WCT) | $(p+2)(p-3)(p^2-p+4)$ | $-2,\;3,\;\tfrac12\pm\tfrac{\sqrt{15}}2i$ | $\sqrt{15}/2=1.936492$ |

The hypothetical d = 3 rows use the opposite sign of β, which P09 forbids. They are listed to show that even with the sign reversed the exponents are algebraic and far below $k_G=9.8652$. Lean proves $4/\ln(3/2)\ge8$ and excludes every exponent below 3.

## 3. The transcendence obstruction

**Hermite–Lindemann.** If $\alpha\ne0$ is algebraic, $e^\alpha$ is transcendental. Since $e^{\ln(3/2)}=3/2$ is algebraic, $\ln(3/2)$ is transcendental. So are $4/\ln(3/2)$, $\tfrac12\ln(3/2)$ and $\tfrac14\ln(3/2)$.

Every scaling exponent fixed by a polynomial indicial equation with algebraic coefficients is algebraic. Therefore:

> No WCT operator with algebraic coefficients has an imaginary scaling exponent equal to $k_G=4/\ln(3/2)$. No such exponent makes a half-turn or full-turn monodromy equal to π times the atomic log step.

To realize the relation exactly, the gravitational exponent's equation must contain $\ln(3/2)$ as a coefficient. That means the atomic spectral ratio must enter the gravitational operator. No such coupling exists in WCT. Building one would encode the target.

Mathlib v4.23 provides only the analytic half of Lindemann–Weierstrass, so the transcendence step is a cited theorem, not a kernel-checked one. The explicit exclusions above are kernel-checked.

## 4. Monodromy identities

For $\psi=e^{(s+i\nu)(L+i\theta)}$ with $L=\ln r$ (Lean `monodromy_modulus`):

$$
\lvert\psi\rvert=e^{sL-\nu\theta}.
$$

Rotation by π multiplies the modulus by $e^{-\pi\nu}$ (Lean `half_turn_factor`). A full turn multiplies it by $e^{-2\pi\nu}$. These are the only routes by which an angle enters a real log scale. Each comes with its factor π or 2π and an exponent ν that must be supplied separately.

**Efimov-type structure.** The zeros of $\cos(\nu\ln r)$ are spaced $\pi/\nu$ in $\ln r$ and the crests $2\pi/\nu$. Counting zeros instead of crests changes the frequency by a factor 2, not π. The half-period ambiguity cannot produce the hypothesis.

## 5. The spectral measure of the toroidal spectrum (mechanism D)

The flat Willmore torus has the squared spectrum $N(a,b)=a^2+2b^2$ ([TORUS.md](../internal-frequency-discovery/TORUS.md)). Its representation numbers $r(N)$ have the Dirichlet series

$$
\sum_{N\ge1}\frac{r(N)}{N^s}=2\,\zeta(s)\,L(s,\chi_{-8}),\qquad \chi_{-8}(n)=\begin{cases}+1&n\equiv1,3\pmod8\\-1&n\equiv5,7\pmod8\end{cases}
$$

Checks: $r(N)=2\sum_{d\mid N}\chi_{-8}(d)$ verified for $N<200$. At s = 3 the truncated series gives 2.47076193 and the Euler product 2.47076206. $L(s,\chi_{-8})$ is entire, so the only pole is at s = 1, with residue $2L(1,\chi_{-8})=\pi/\sqrt2$.

**Consequence.** A log-periodic component of a counting function corresponds to complex poles of its Mellin transform. For $\cos(k\ell)$ the poles sit at $2\pm ik$ (verified for the Mellin transform of the log cosine). The toroidal spectral measure has no complex poles, so it carries **no intrinsic log frequency**. π enters the Weyl law

$$
\#\{N\le X\}=\frac{\pi}{\sqrt2}X+O(X^{\theta}),\qquad \ln\#\{N\le e^\ell\}=\ell+\ln\frac{\pi}{\sqrt2}+o(1)
$$

| X | count | $\pi X/\sqrt2$ | relative error |
|---|---|---|---|
| 10³ | 2 222 | 2 221.44 | 2.5 × 10⁻⁴ |
| 10⁴ | 22 212 | 22 214.41 | −1.1 × 10⁻⁴ |
| 10⁵ | 222 146 | 222 144.15 | 8.3 × 10⁻⁶ |
| 10⁶ | 2 221 418 | 2 221 441.47 | −1.1 × 10⁻⁵ |

as the additive log shift $\ln(\pi/\sqrt2)=0.798156$. That shift is a phase, not a frequency. The normalization constant cannot become a factor π between log periods. The $4\pi/\ln(3/2)$ frequency belongs to a **selected** sub-ladder $2^{D-j}3^j$, not to the spectrum as a whole.

## 6. Density: why approximation is not selection

The lattice $\{a\ln2+b\ln3\}$ is dense in the reals, so torus norm ratios approximate the gravitational step $\lambda_G^2=(3/2)^\pi$ arbitrarily well:

| Norm ratio | $\lvert a\ln2+b\ln3-\pi\ln(3/2)\rvert$ |
|---|---|
| $2^{-3}3^{3}$ | 0.0574 |
| $2^{5}3^{-2}$ | 0.00530 |
| $2^{-79}3^{51}$ | 0.00321 |
| $2^{322}3^{-202}$ | 9.6 × 10⁻⁵ |
| $2^{-1786}3^{1128}$ | 9.1 × 10⁻⁶ |

$2^5/3^2=32/9$ gives a step $\sqrt{32/9}$ with $k=2\pi/\ln\sqrt{32/9}=9.906$, within 0.42% of $k_G$. It is a coincidence of exactly the kind the request warns against. Every real number has such approximants. No closure, growth or selection rule in WCT picks $2^5/3^2$, and choosing it after seeing the target would be retrospective selection ([figure 2b](figures/fig2_diagnostics.pdf)).

## 7. Result

| Mechanism | Produces a π-free frequency? | Equals $4/\ln(3/2)$? |
|---|---|---|
| Linear WCT operators | no (real exponents) | — |
| d = 5 singular profile, amplitude | yes, ν = 0.9502 | no (algebraic) |
| d = 3 profile with β < 0 (outside WCT) | yes, ν = 1.9365, 2.7007 | no (algebraic) |
| Any algebraic indicial equation | possibly | never (Hermite–Lindemann) |
| Toroidal spectral measure | no (no complex poles) | — |
| Weyl constant π/√2 | gives a phase shift | — |

Complex scaling is the one route on which π would emerge **naturally** in the ratio. It is also the route on which exactness is provably impossible with algebraic coefficients. The best available outcome on this route is approximate agreement. That would need an operator whose imaginary exponent happens to lie near 9.87, and no such operator exists in WCT.
