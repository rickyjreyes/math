# Normalization audit: R14, R16, the CLE ledger and the A₂ phase lock

Section 5 of the request. Sources are left unchanged. Each correction below is recorded separately from the source it corrects. Every reading is reported, including readings that move results away from the targets. Calculation: [normalization.py](calc/normalization.py) (12 checks). Output: [normalization.json](results/normalization.json).

Sources:

- **R14**: Reyes (2025), *Wave Confinement Theory Predicts the Koide Mass Relation …*
- **R16**: Reyes (2026), *Logarithmic Curvature Flow, Filament Localization …*
- **Manuscript**: *koide_236_A2_SU3_braid_phase_window_covariance_upgrade*
- **CLE**: [EQUATIONS.md](https://github.com/rickyjreyes/geometry_of_resonance/blob/9c7664fe468c5081e7028a4b94bcacff35cee5e0/EQUATIONS.md) CLE1–CLE10

## 1. R14: spin-curvature saturation (Eqs. 6, 11–14, 60–69, 115–117)

Let $x:=\eta^2m^2$, with $C_s=2s$ and $C_p=x$, so the poloidal fraction is $f_p=x/(2s+x)$ (R14 Eqs. 7–10, 61).

| R14 equation | As printed | What it implies for x | At s = ½ |
|---|---|---|---|
| (11) | $f_p\le1/(2s+1)$ | $x\le1$ | $x\le1$ |
| (12) | saturation of (11) | $x(2s+1)=2s+x\Rightarrow x=1$ | **1** |
| (13), (14) | $x=2s/(2s+1)$ | — | **½** |
| (60), (62), (63) | $f_p\le2s/(2s+1)$ | — | — |
| (64), (65) | cross-multiplication of (63) | $x\le4s^2$ | $x\le1$ |
| (66) | "normalized" to $x\le2s/(2s+1)$ | replaces (65) without derivation | $x\le½$ |
| (68), (69) | $x_{\max}=2s/(2s+1)$, $K^2:=x$ | — | **½** |
| (115) | $f_p=2s/(2s+1)$ | $x=4s^2$ | **1** |
| (116) | $x=2s/(2s+1)$ | — | **½** |

**Finding N1.** The saturation conditions R14 states, (12) and (115), force $x=1$ at $s=½$. The printed solutions (13), (69) and (116) give $x=½$. That value solves neither (12) nor (115). Eq. (66) replaces the derived bound $x\le4s^2$ with $x\le2s/(2s+1)$ by "normalization", without an equation. Eqs. (11) and (115) also disagree with each other except at $s=½$: $1/(2s+1)$ versus $2s/(2s+1)$.

**Finding N2.** R14 Eq. (6), $\sigma^2=R^{-2}(1+3x+x^2)$, and R16 Eq. (31), $\sigma_n^2=R^{-2}(1+x)^{-1}$, are incompatible curvature laws. They agree only where $x(x+2)^2=0$. R14 has curvature increasing with poloidal winding, R16 decreasing.

### Consequences at s = ½

| Reading | x | $f_p$ | $f_p\lVert\mu\rVert^2$ | R16 step $\sqrt{1+x}$ | k | R14 step $\sqrt{1+3x+x^2}$ | k |
|---|---|---|---|---|---|---|---|
| (12) or (115), consistent saturation | 1 | ½ | **1/3** | √2 | 18.12944 | √5 | 7.80793 |
| (13), (69), (116), printed | ½ | 1/3 | **2/9** | √(3/2) | 30.99248 | √11/2 | 12.42226 |

Here $k=2\pi/\ln(\text{step})$. The atomic candidate $k_A=4\pi/\ln(3/2)$ requires the printed value $x=½$. Under the saturation conditions R14 actually derives, the R16 branch gives √2, not √(3/2). √(3/2) survives independently only through the flat Willmore-torus transition $N=2\to3$ ([TORUS.md](../internal-frequency-discovery/TORUS.md)). There it is available but not selected.

## 2. The A₂ phase lock (manuscript Eqs. 112–114)

The manuscript uses $f_p=1/3$ (Eq. 112) and $\lVert\mu\rVert^2=2/3$ (Eq. 113) to propose $\delta_{\rm lock}=2/9$ (Eq. 114, Conjecture 2).

**Finding N3.** $f_p=1/3$ is $x/(1+x)$ at the printed $x=½$, so it inherits Finding N1. Consistent saturation gives $f_p=½$ and $\delta_{\rm lock}=1/3$. The cubic invariant changes from $C_3=\cos(3\cdot2/9)=0.785887$ to $\cos(3\cdot1/3)=\cos1=0.540302$ ([a2_braid.py](calc/a2_braid.py)).

The manuscript already flags that reading a product of dimensionless invariants as radians "uses the radian convention" and "must be derived from the field dynamics or rejected". The π hypothesis has the same structure: $k_G\ln\lambda_A=2$ reads a pure number as radians. Neither 2/9 nor 1/3 is a rational multiple of π, since that would make π rational.

## 3. Pitch convention (R10 versus R16)

R10 measures pitch per turn and R16 per radian: $x_{\rm turn}=4\pi^2x_{\rm rad}$.

| Misreading | effective x | step | k |
|---|---|---|---|
| $x_{\rm rad}=½$ read as per turn | 0.0126651 | 1.006313 | 998.4709 |
| $x_{\rm turn}=½$ read as per radian | 19.7392 | 4.554032 | 4.144546 |

**Finding N4.** The 2π of the convention enters x inside a square root, not the exponent of the step. No pitch misreading produces $k_G$ or a factor π between log periods.

## 4. R16 Koide sector (Eqs. 45–62)

| Equation | Finding |
|---|---|
| (51) | $\sigma=e\cos\phi-e^2\cos^2\phi+O(e^3)$: verified |
| (53), as printed with + | $\sigma\approx\sigma_*+(a+b\cos\phi)^2$ needs $b^2=-e^2$: **no real solution** (Finding N5) |
| (53) with − | $\sigma_*=1/4$, $(a,b)=(-½,e)$ or $(½,-e)$ |
| (54) | Koide Q is not invariant under a common shift of the masses, so absorbing $\sigma_*$ changes Q (Finding N6) |
| (61) | $b/a=\sqrt2$ is the Koide condition, imposed by "suitable normalization", not derived (Finding N7) |
| (66)–(68) style | $\cos\theta=K(s)$: with $K^2=2s/(2s+1)$, $\theta=\pi/4$; with $K^2:=x=1$ (saturated), $\theta=0$ and $Q=1/3$ |

## 5. CLE ledger

| Item | Statement | Dimension of $\sigma_*$ |
|---|---|---|
| CLE4 | $-\Delta\psi=\sigma_*\psi$ | $L^{-2}$ |
| CLE7, CLE9, CLE10 | $f''+\sigma_*^2f=0$, $R=1/\sigma_*$, $W=\sigma_*^2$ | $L^{-1}$ |
| CLE8 | $\psi=Ae^{i\phi}$, poloidal angle at radius r | $-\Delta\psi=\psi/r^2$ |

**Finding N8.** CLE4 and CLE7/9/10 assign $\sigma_*$ different dimensions. The consistent reading is $\sigma_*=1/r$ with CLE4 as $-\Delta\psi=\sigma_*^2\psi$. Since the CLE8 mode is poloidal, CLE9 should then read $r=1/\sigma_*$, not R.

**Finding N9.** In CLE7 a constant f solves $f''+\sigma_*^2f=0$ only if $\sigma_*=0$.

Every reading is algebraic in R and r. None puts π into a log period.

## 6. Summary of corrections

| # | Source | Correction | Effect on the π question |
|---|---|---|---|
| N1 | R14 (12)–(13), (66), (69), (115)–(116) | saturation gives x = 1 at s = ½, not ½ | removes √(3/2) from the R14/R16 branch; step √2 |
| N2 | R14 (6) vs R16 (31) | incompatible curvature laws | the two papers give different ladders |
| N3 | Manuscript (112)–(114) | $f_p=½$, $\delta_{\rm lock}=1/3$ under N1 | phase lock changes; still not a π law |
| N4 | R10/R16 pitch | per-turn vs per-radian factor 4π² | no π in a log period |
| N5 | R16 (53) | sign must be − | $\sigma_*=1/4$ |
| N6 | R16 (54) | offset absorption changes Q | Koide fit not shift-invariant |
| N7 | R16 (61) | b/a = √2 is imposed | Koide input, not output |
| N8 | CLE4 vs CLE7/9/10 | dimensions of $\sigma_*$; CLE9 radius | algebraic |
| N9 | CLE7 | constant solution needs $\sigma_*=0$ | algebraic |
| N10 | R16 (6)–(8), (12), (22) | $(\nabla u)^2$, not $\lvert\nabla u\rvert^2$, for complex u ([LOG_DOMAIN_ANALYSIS.md](LOG_DOMAIN_ANALYSIS.md) §2) | filament rate becomes axial, Bessel |

No normalization choice was selected for closeness to a target. Under the internally consistent reading (N1), the R14/R16 atomic frequency moves **away** from Fe II, to 18.13. That result is reported as found.
