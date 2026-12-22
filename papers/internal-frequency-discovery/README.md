# Does WCT already select the Fe II and GWTC frequencies?

**[Reciprocal spectrum and finite geometric sequences](TORUS.md)** derives the second route to the candidate ratio and the exact limit on its repetition.

Internal mathematical audit of Richard J. Reyes's WCT. [Equation dependency map and verdicts](MAP.md) · [Symbolic checks](check.py) · [Output](checks.txt) · [Revision ledger](history.tsv)

**Result.** Releases 14 and 16 contain a conditional contrast close to the Fe II ratio. A contrast between two masses is insufficient to generate a recurring density modulation. Neither observed frequency follows from the tested equations. Several stronger restrictions result from eliminating parameters across the papers.

## 1. Eliminating the spin harmonic

Use [Release 14](https://doi.org/10.5281/zenodo.17887562) (10 Dec 2025), equations 7, 13–16 and 69, and [Release 16](https://doi.org/10.5281/zenodo.18936949) (10 Mar 2026), equations 27–32 and 63–69. Write $x=\eta^2 n^2$ for squared dimensionless pitch. R16 uses a thin-torus pitch identification. At fixed major radius $R$, its helix branch gives

$$
m_n=\frac{\hbar}{cR\sqrt{1+x}},\qquad
\frac{m_0}{m_n}=\sqrt{1+x}.
$$

Identify R14's poloidal parameter with this pitch and use its normalized prescription $x=K^2=2s/(2s+1)$. If its Koide angle identification also holds, $3QK^2=1$. Thus

$$
\left(\frac{m_0}{m_n}\right)^2=1+\frac{1}{3Q}=\frac{4s+1}{2s+1}.
$$

At spin one-half this gives $\sqrt{3/2}=1.22474487139$. If this were one fundamental log period under [R25](https://doi.org/10.5281/zenodo.22665914) (8 Sep 2026), the equivalent frequency would be

$$
k=\frac{4\pi}{\ln(3/2)}=30.9924833557.
$$

R16 singles out the zero-pitch reference, but it does not itself satisfy nonzero saturation. At fixed spin and aspect ratio saturation fixes a single absolute winding. At varying aspect ratio with the same R it fixes a single mass. Neither produces a repeated ladder. The same number also occurs as the norm of the three-sample cosine vector. This equality does not supply a physical transfer.

**Normalization check.** R14 (12) gives $x/(2s+x)=1/(2s+1)$, hence $x=1$ for $s>0$. Its (115) instead gives $x/(2s+x)=2s/(2s+1)$, hence $x=4s^2$. Both give 1 at spin one-half. Neither implies the printed $x=1/2$ in (13) and (116). Equation (65) retains the $4s^2$ bound before the normalization change in (66). Equation (117) fixes both total and spin budgets, hence also their difference. A variation preserving both cannot vary that difference to establish saturation. A separate normalized coordinate would need a conversion back to physical pitch.

**Geometry check.** R14 (6) uses $R^2\sigma^2=1+3x+x^2$. R16 uses $1/(1+x)$. Equating them requires $x(x+2)^2=0$, so the only common nonnegative pitch is zero. Distinct curve approximations can coexist, but they cannot supply two simultaneous equations for the same nonzero curvature. The R14 column below uses the larger over smaller mass, reversing the R16 ordering.

| Spin-half reading | R16 step and equivalent k | R14 (6) step and equivalent k |
|---|---|---|
| Normalized x = 1/2 | 1.224745, 30.99248 | 1.658312, 12.42226 |
| Fraction equations x = 1 | 1.414214, 18.12944 | 2.236068, 7.80793 |

For finite positive spin the normalized R16 step is below $\sqrt2$. Even varying spin does not reach the GWTC step. The formal spin-half pitch can be realized with arbitrarily small aspect ratio by taking large winding, but uniform accuracy of the helix approximation in that limit is unproved.

## 2. Eliminating geometry for repeated steps

R16 §8 explicitly asks about evaluating Koide geometry on the toroidal branch. For three distinct absolute windings $a<b<c$, put $F_j=1+u j^2$, $u=\eta^2>0$. Assume the same R and u. If consecutive mass ratios both equal $r>1$, then $F_b/F_a=F_c/F_b=r^2$. Subtract consecutive terms to eliminate the intercept and scale.

$$
r^2=\frac{F_c-F_b}{F_b-F_a}=\frac{c^2-b^2}{b^2-a^2},\qquad
u=\frac{r^2-1}{b^2-r^2a^2}.
$$

This is necessary and sufficient in the formula when the denominator is positive, with thinness a further physical restriction. **The squared step must be rational.** No observed numbers or selected integer fits enter.

For arithmetic windings $n-h,n,n+h$ with $n\ge h>0$, the second difference condition is

$$
F_{n-h}F_{n+h}-F_n^2=uh^2[2+u(h^2-2n^2)].
$$

Thus $u=2/(2n^2-h^2)$ and $r^2=(2n+h)/(2n-h)$. A fourth equally spaced winding with the same step would require the same u at center $n+h$, impossible. For adjacent windings and $0<\eta<1$, $n=1$ is excluded. The first two possible triple frequencies are 24.60012 and 37.34742, increasing thereafter. Neither target belongs to this list. These are formal values, with no claim that moderately thick tori are accurate thin tori.

Even a single adjacent step has a bound. Differentiating its log with respect to continuous n gives $u[1-un(n+1)]/(F_nF_{n+1})$. At the maximum, $\ln r=\operatorname{arsinh}(\eta/2)$. Each fixed adjacent ratio increases with u. At $u=1$ the discrete maximum is at $n=1$, giving $r<\sqrt{5/2}$ for $\eta<1$. GWTC fails. Fe II would require at least $\eta=0.40383645$, outside an asymptotically thin regime. Skipped or unrelated modes evade the adjacent test.

## 3. Koide and scale closure cannot both hold on that triple

Let the positive masses in increasing order be proportional to $1,r,r^2$. Set $t=\sqrt r>1$. The physical positive-root Koide quotient reduces exactly to

$$
Q=\frac{1+t^2+t^4}{(1+t+t^2)^2}=\frac{t^2-t+1}{t^2+t+1}.
$$

At $Q=2/3$, $t^2-5t+1=0$, giving $r=(23+5\sqrt{21})/2$ and equivalent frequency 2.00510224. Its square is irrational, contradicting §2 for **every** integer triple. This incompatibility is IMPLICITLY_DERIVABLE under the stated common-geometry and exact-progression hypotheses. It does not preclude approximate relations, other branches, or distributions whose densities recur without any individual geometric triplet.

Without imposing a progression, the lowest absolute windings 0,1,2 give

$$
Q(u)=\frac{\sum_{j=0}^2 (1+uj^2)^{-1/2}}{[\sum_{j=0}^2(1+uj^2)^{-1/4}]^2}.
$$

Write $p_j$ for normalized root weights and $d_j=-j^2/[4(1+uj^2)]$. Then $Q'=2\operatorname{Cov}_p(p_j,d_j)>0$ for positive u because both sequences strictly decrease. At $\eta=1$, Q is only 0.34204919. The formal crossing at aspect ratio 49.24155 is far outside the geometry. R14 (82) uses a different radial index. Its leading $1:4:9$ masses give $Q=7/18$, also short of exact Koide.

## 4. Does the filament envelope remove the ambiguity?

R16 (45–54) sets $z=\cos\varphi$ and $e=B/A$ with $0<|e|<1$. Its feedback is $ez/(1+ez)$. Its second-order polynomial is $ez-e^2z^2$. A constant plus a real square $(a+bz)^2$ requires $b^2=-e^2$, impossible. A constant **minus** a square works, $1/4-(ez-1/2)^2$. A background shift cannot flip the sign. This concerns the full profile, not interpolating just three samples.

Even granting (58) independently, positive mass roots are proportional to $|a+b\cos\varphi_j|$. For all three unsquared values nonnegative and $a>0$, the three-sample identities give $Q=1/3+b^2/(6a^2)$. Thus (62) needs $|b/a|=\sqrt2$. Sampling alone does not impose it. Mixed signs require the absolute values. The separate angle premise in (66) remains conditional. The log field in (37–44) is the log of amplitude, not log mass or log wavenumber.

## 5. Comparison

The targets were known. This is retrospective model inspection. The normalized step exceeds the [Fe II](https://doi.org/10.5281/zenodo.20435463) ratio 1.2221000558845319 by 0.2164%. The frequency misses 31.3265306122449 by about 1.07%, or 10.50 scan increments using R21 (18). Grid spacing is not uncertainty. Interpreting that step backwards requires $x=0.4935285466$. [GWTC](https://github.com/rickyjreyes/GWTC) requires $x=2.6528296915$ for its step 1.911237738099027. These inversions are diagnostics only.

Run **python check.py** with SymPy installed. It verifies algebra and numerical substitutions, not physical premises. The initial test on the Koide quotient compared expression trees and failed on equivalent forms. The committed check reduces their difference instead.
