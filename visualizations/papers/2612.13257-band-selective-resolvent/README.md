# Figures for aiXiv:2612.13257

**Formalizing Band-Selective Fourth-Order Resolvents and Green Functions in Lean 4** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2612.13257> (version 2 read on 2027-01-01; PDF SHA-256 `3cecc93707c83234…`, source SHA-256 `1d3ac4c4ca97bfde…`)
- Source used: [`rickyjreyes/math` @ `35a12ab8290c` : `papers/band-selective-green-kernel-bound/main.tex`](https://github.com/rickyjreyes/math/blob/35a12ab8290c88ead5e1b5903bee79e8f671ba4a/papers/band-selective-green-kernel-bound/main.tex); comparison with the published file: identical (after CRLF normalisation).
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

A Lean 4/Mathlib formalisation, with explicit normalisations and hypotheses, of classical facts about $L=r+a(\Delta+k_\star^2)^2$ on $\mathbb R^d$ with $r>0$, $a\ge0$, $k_\star\ge0$: $0<G(k)\le1/r$ with equality exactly on $|k|=k_\star$ (Theorem 1); $\|L^{-1}\|_{L^2\to L^2}=1/r$, approached by near-shell inputs but not attained when $a>0$ (Proposition 1, Remark 1); the coercivity proof (16); band selectivity (18)-(19); the periodic-box norm (20); and the classical $d=1$, $k_\star=0$ Green function (22) showing that multiplier positivity is not kernel positivity, with the fixed-unit comparison (23).

## Assumptions and domain

- $r>0$, $a\ge0$, $k_\star\ge0$, $d\ge1$; Fourier convention $\hat u(k)=\int e^{-ik\cdot x}u\,dx$.
- Kernel formula (22): $d=1$, $k_\star=0$, $r>0$, $a>0$. Comparison (23) is in fixed units only.
- Periodic box: $\mathbb T^d_L$, $\Lambda=(2\pi/L)\mathbb Z^d$, $L>0$.
- Figures use illustrative units $r=1$, $k_\star=1$ (F1, F2) and $r=a=1$ (F3); the statements hold for all admissible parameters.

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2612.13257-F1](figures/fig1-reciprocal-symbol.svg) | Theorem 1 (4)-(5); band selectivity (18)-(19) | analytical | passed |
| [2612.13257-F2](figures/fig2-norm-approach-and-periodic-box.svg) | Proposition 1 (10), (12)-(14); Remark 1 (non-attainment); periodic box (20) | analytical, numerical | passed |
| [2612.13257-F3](figures/fig3-green-function.svg) | Section 5, equations (21)-(23); Lean E58Green.sign_change, not_pointwise_bound | analytical, numerical | passed |
| [2612.13257-F4](figures/fig4-lean-declaration-map.svg) | Section 6.6 summary of exported statements (namespaces ReyesMath.E58Cert, ReyesMath.E58Green) | formalized | passed |

### 2612.13257-F1: Reciprocal symbol: sharp bound, shell equality and band selectivity

![Reciprocal symbol: sharp bound, shell equality and band selectivity](figures/fig1-reciprocal-symbol.png)

Files: [`fig1-reciprocal-symbol.svg`](figures/fig1-reciprocal-symbol.svg) · [`fig1-reciprocal-symbol.pdf`](figures/fig1-reciprocal-symbol.pdf) · [`fig1-reciprocal-symbol.png`](figures/fig1-reciprocal-symbol.png)

- **Statement depicted:** Theorem 1 (4)-(5); band selectivity (18)-(19)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript
- **Parameters:** `r = 1.0`, `kstar = 1.0`, `a_values = [0.0, 0.5, 2.0, 8.0]`, `a_heatmap = 2.0`
- **Automated checks:**
  - PASS: 0 < G ≤ 1/r on a dense radial grid (a = 0.5, 2, 8) ()
  - PASS: argmax of G lies on the shell (to grid resolution 1e-5) (|argmax − k⋆| = 0.0e+00)
  - PASS: dG/dδ matches −2aδ/(r+aδ²)² (18), central differences (max rel err 3.6e-10)
  - PASS: G(δ)·aδ² → 1 (19), value at δ = 1e4 (0.999999995000)

**Caption.** Reciprocal symbol $G(k)=1/(r+a(|k|^2-k_\star^2)^2)$ of $L=r+a(\Delta+k_\star^2)^2$ in units $r=1$, $k_\star=1$. (a) Radial profiles for $a\in\{0,0.5,2,8\}$: $0<G\le1/r$, with equality exactly on the shell $|k|=k_\star$ when $a>0$ and $G\equiv1/r$ when $a=0$ (Theorem 1). (b) The same functions against the detuning $\delta=||k|^2-k_\star^2|$ on logarithmic axes: $G$ decreases strictly in $\delta$ (18) and $G(\delta)\sim1/(a\delta^2)$ as $\delta\to\infty$ (19, dotted). (c) $G$ on the plane $(k_1,k_2)$ for $a=2$; the maximum $1/r$ is attained only on the circle $|k|=k_\star$ (dashed), a set of Lebesgue measure zero. All curves are evaluated from the closed-form symbol; no approximation is involved.

### 2612.13257-F2: Operator norm 1/r: approached by near-shell inputs on R^d, attained on the torus only at resonant periods

![Operator norm 1/r: approached by near-shell inputs on R^d, attained on the torus only at resonant periods](figures/fig2-norm-approach-and-periodic-box.png)

Files: [`fig2-norm-approach-and-periodic-box.svg`](figures/fig2-norm-approach-and-periodic-box.svg) · [`fig2-norm-approach-and-periodic-box.pdf`](figures/fig2-norm-approach-and-periodic-box.pdf) · [`fig2-norm-approach-and-periodic-box.png`](figures/fig2-norm-approach-and-periodic-box.png)

- **Statement depicted:** Proposition 1 (10), (12)-(14); Remark 1 (non-attainment); periodic box (20)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Numerical: computation illustrating a stated result; not part of any proof
- **Parameters:** `r = 1.0`, `a = 1.0`, `kstar = 1.0`, `d_continuum = 2`, `L_range = [2, 20]`, `d_torus = [1, 2]`
- **Automated checks:**
  - PASS: ratio in [1/(r+aε²), 1/r) for all ε on the grid (max ratio·r = 0.999999666667)
  - PASS: quadrature agrees with closed form (ε ≤ k⋆²) (max rel dev 2.5e-16)
  - PASS: lattice max equals 1/r at resonant periods (10 resonant periods, max |max G − 1/r| = 0.0e+00)
  - PASS: lattice max strictly below 1/r away from resonant periods (d = 2) (7145 periods, max r·maxG = 0.999999)

**Caption.** (a) Norm ratio $\|L^{-1}f_\varepsilon\|_2/\|f_\varepsilon\|_2$ for the near-shell inputs of Proposition 1 with $\hat f_\varepsilon=\mathbf 1_{E_\varepsilon}$, $E_\varepsilon=\{||k|^2-k_\star^2|<\varepsilon\}$, in $d=2$ ($r=a=k_\star=1$), computed by adaptive quadrature of $\int_{E_\varepsilon}G^2/|E_\varepsilon|$ (and, for $\varepsilon\le k_\star^2$, in closed form). It lies between the lower bound $1/(r+a\varepsilon^2)$ of (14) and $1/r$, tends to $1/r$ as $\varepsilon\downarrow0$, and is strictly below $1/r$ for every $\varepsilon>0$, consistent with Remark 1: the norm is approached but not attained. The kink at $\varepsilon=k_\star^2$ is where $E_\varepsilon$ changes from an annulus to a disc. (b) On the periodic box $\mathbb T^d_L$ the norm is $\max_{k\in\Lambda}G(k)$ with $\Lambda=(2\pi/L)\mathbb Z^d$ (20). It equals $1/r$ exactly at the periods where a lattice vector lies on the shell, $L=2\pi|n|/k_\star$ with $|n|^2$ an integer (d=1) or a sum of two squares (d=2) (markers), and is strictly smaller otherwise.

### 2612.13257-F3: Positive multiplier, sign-changing kernel: the d = 1, k⋆ = 0 Green function

![Positive multiplier, sign-changing kernel: the d = 1, k⋆ = 0 Green function](figures/fig3-green-function.png)

Files: [`fig3-green-function.svg`](figures/fig3-green-function.svg) · [`fig3-green-function.pdf`](figures/fig3-green-function.pdf) · [`fig3-green-function.png`](figures/fig3-green-function.png)

- **Statement depicted:** Section 5, equations (21)-(23); Lean E58Green.sign_change, not_pointwise_bound
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Numerical: computation illustrating a stated result; not part of any proof
- **Parameters:** `d = 1`, `kstar = 0`, `r = 1.0`, `a = 1.0`, `fft_box = 400.0`, `fft_N = 32768`
- **Automated checks:**
  - PASS: closed form (22) equals the inverse FFT of 1/(r+ak⁴) within the truncation estimate k_max⁻³/(3πa) (box 400, N = 2^15) (max |Δg| = 6.22e-09, truncation estimate 6.22e-09)
  - PASS: g(π/c) = −(2√2 a^{1/4} r^{3/4})^{-1} e^{-π} < 0 (g = -0.015278)
  - PASS: sympy: a h'''' + r h = 0 for x > 0, h'(0+) = 0, h'''(0+) = 4c³, a·C·8c³ = 1 ()
  - PASS: r g(0) = 1 exactly at r/a = 64 (solution [64])

**Caption.** Classical Green function of $L=r+a\,d^4/dx^4$ on $\mathbb R$ ($d=1$, $k_\star=0$), $g(x)=(2\sqrt2a^{1/4}r^{3/4})^{-1}e^{-t}(\cos t+\sin t)$, $t=b|x|/\sqrt2$, $b=(r/a)^{1/4}$ (22). (a) $r\,g$ for $r=a=1$ (line) and the inverse discrete Fourier transform of $1/(r+ak^4)$ on a periodic box of length 400 (markers, every 40th point). Although $\hat g(k)=1/(r+ak^4)>0$ for all $k$, $g$ changes sign; at $t=\pi$, $g=-(2\sqrt2a^{1/4}r^{3/4})^{-1}e^{-\pi}<0$. (b) $r\,g(0)=(r/a)^{1/4}/(2\sqrt2)$ against $r/a$: the Fourier bound $G\le1/r$ gives no pointwise bound, since $g(0)>1/r$ exactly when $r>64a$ (23). As the manuscript notes, this comparison is between quantities of different physical dimension and holds only in fixed units or nondimensional variables. The manuscript's formal kernel results cover $k_\star=0$ only.

### 2612.13257-F4: Correspondence between manuscript statements and Lean 4 declarations

![Correspondence between manuscript statements and Lean 4 declarations](figures/fig4-lean-declaration-map.png)

Files: [`fig4-lean-declaration-map.svg`](figures/fig4-lean-declaration-map.svg) · [`fig4-lean-declaration-map.pdf`](figures/fig4-lean-declaration-map.pdf) · [`fig4-lean-declaration-map.png`](figures/fig4-lean-declaration-map.png)

- **Statement depicted:** Section 6.6 summary of exported statements (namespaces ReyesMath.E58Cert, ReyesMath.E58Green)
- **Evidence class:** Formalized: structure of Lean 4 declarations cited by the manuscript
- **Parameters:** `lean_files = ['lean/MathProofs/FourierMultiplierL2.lean', 'lean/MathProofs/E16TorusRemark.lean', 'lean/MathProofs/E58Certification.lean', 'lean/MathProofs/E58GreenFunction.lean']`, `repo_revision = 35a12ab8290c`, `certified_revision_cited = a9a5c32f86c6`
- **Automated checks:**
  - PASS: all 26 declarations exist in the pinned Lean source (26/26 found)
  - PASS: reference edges extracted from Lean bodies (19 edges)
  - PASS: Lean modules unchanged between certified a9a5c32 and pinned 35a12ab (git diff empty)

**Caption.** Lean 4 declarations named in Section 6 (namespaces `ReyesMath.E58Cert` and `ReyesMath.E58Green`, modules `E58Certification.lean` and `E58GreenFunction.lean`), grouped under the statements they correspond to; a few supporting declarations discussed in Sections 6.2-6.5 are included. Arrows mean that the body of the target refers to the source, extracted from the Lean source; grey arrows cross groups. The four modules are byte-identical at the cited certified revision a9a5c32 and at the pinned revision 35a12ab. Kernel checking is the manuscript's cited historical build and was not rerun here. The formal kernel results cover $d=1$, $k_\star=0$ only; no nonzero-shell kernel theorem, nonlinear PDE theorem or physical claim is formalized.

## Scope and limitations

- The manuscript states that the bounded linear response does not by itself establish nonlinear pattern stability, spatial localisation or physical wavelength selection; the figures make no such claim.
- F2(a) plots an exactly defined ratio evaluated by quadrature; it illustrates, and does not replace, the proof of non-attainment.
- F3 illustrates only the $k_\star=0$ kernel; no statement about nonzero-shell kernels is implied.

## Formal verification status

Section 6 cites Lean v4.23.0 / Mathlib builds at revision a9a5c32 for `FourierMultiplierL2.lean`, `E16TorusRemark.lean`, `E58Certification.lean` and `E58GreenFunction.lean`. F4 checks that the named declarations exist at the pinned revision, that the four modules are unchanged since a9a5c32, and extracts references between declarations; it does not rerun the kernel. Lean verification concerns the mathematical statements only and implies no physical validation.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2612.13257-band-selective-resolvent/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

