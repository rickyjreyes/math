# Figures for aiXiv:2612.13264

**Non-invariance of finite Fourier coordinate subspaces under cubic–quintic Schrödinger evolution** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2612.13264> (version 1 read on 2027-01-01; PDF SHA-256 `8b88e07ec5f2d831…`, source SHA-256 `f75556bba5d1b90c…`)
- Source used: [`rickyjreyes/math` @ `35a12ab8290c` : `papers/finite-fourier-coordinate-subspace-noninvariance/main.tex`](https://github.com/rickyjreyes/math/blob/35a12ab8290c88ead5e1b5903bee79e8f671ba4a/papers/finite-fourier-coordinate-subspace-noninvariance/main.tex); comparison with the published file: identical apart from two added PDF-metadata lines (\hypersetup).
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

For the unprojected fourth-order cubic-quintic Schrödinger equation $i\partial_tu=(\Delta+\kappa^2)^2u-\beta|u|^2u+\gamma|u|^4u$ on $\mathbb T^d$ ($\gamma\ne0$), no finite Fourier coordinate subspace with at least two frequencies is invariant; every trigonometric polynomial with at least two nonzero coefficients has an initially absent mode $r=3p-2q$ with nonzero time derivative $-i\gamma c_p^3\bar c_q^{\,2}$, coming from a single extremal quintic interaction. Invariant finite coordinate subspaces are exactly those with $|S|\le1$.

## Assumptions and domain

- $d\ge1$, $\kappa>0$, $\beta\in\mathbb R$, $\gamma\in\mathbb R\setminus\{0\}$; smooth local solutions from trigonometric-polynomial data.
- Theorem 2: $T$ finite, $|T|\ge2$, all $c_n\ne0$; $\ell$ any linear functional with distinct values on $T$.
- Figures: $d=2$ example support for F1; $d=1$, $\kappa=\beta=\gamma=1$ for F2.

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2612.13264-F1](figures/fig1-extremal-quintic-mode.svg) | Theorem 2 (10)-(12), with Theorem 1's choice r = 3p − 2q | analytical, finite-check | passed |
| [2612.13264-F2](figures/fig2-fifth-harmonic-and-galerkin.svg) | Proposition 4; Corollary 3 (single-mode invariance); Remark 5 (Galerkin versus unprojected) | analytical, numerical | passed |

### 2612.13264-F1: Lattice geometry of the extremal quintic interaction

![Lattice geometry of the extremal quintic interaction](figures/fig1-extremal-quintic-mode.png)

Files: [`fig1-extremal-quintic-mode.svg`](figures/fig1-extremal-quintic-mode.svg) · [`fig1-extremal-quintic-mode.pdf`](figures/fig1-extremal-quintic-mode.pdf) · [`fig1-extremal-quintic-mode.png`](figures/fig1-extremal-quintic-mode.png) · interactive: [`interactive/quintic-leak-explorer.html`](interactive/quintic-leak-explorer.html)

- **Statement depicted:** Theorem 2 (10)-(12), with Theorem 1's choice r = 3p − 2q
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Finite check: exhaustive computation on small instances; not a proof
- **Parameters:** `d = 2`, `T = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (1, 2)]`, `ell = [1.0, 0.37]`, `p = [2, 1]`, `q = [0, 0]`, `r = [6, 3]`, `coefficient_seed = 20270104`
- **Automated checks:**
  - PASS: ℓ takes distinct values on T ()
  - PASS: r ∉ T (r = (np.int64(6), np.int64(3)))
  - PASS: r is the unique ℓ-maximiser on the quintic support ()
  - PASS: exactly one quintic tuple hits r, and the sum equals c_p³ conj(c_q)² (1 tuple(s))
  - PASS: cubic coefficient at r vanishes (r ∉ cubic support) ()
  - PASS: max ℓ on cubic support = 2ℓ(p) − ℓ(q) < ℓ(r) ()
  - PASS: interactive page loads without script errors or network requests ()
  - PASS: interactive page reproduces cubic/quintic supports, r = 3p - 2q and the single quintic tuple at r (25 supports, 25 with separating ℓ) ()

**Caption.** Theorem 2 for the example support $T=\{(0,0),(1,0),(0,1),(1,1),(2,1),(1,2)\}\subset\mathbb Z^2$ (filled blue; convex hull shaded) and the linear functional $\ell(v)=v_1+0.37\,v_2$, which takes distinct values on $T$ (level lines dotted). Its maximiser $p=(2,1)$ and minimiser $q=(0,0)$ give $r=3p-2q=(6,3)\notin T$. Grey crosses: the Fourier support of the cubic term $u_0^2\bar u_0$, where $\ell\le2\ell(p)-\ell(q)<\ell(r)$; open circles: the support of the quintic term $u_0^3\bar u_0^2$. The point $r$ is the unique maximiser of $\ell$ on the quintic support, so the convolution (10) at $r$ has exactly one term, $c_p^3\bar c_q^{\,2}$ (11). All supports and the term count are computed by exhaustive enumeration; with random nonzero coefficients the exact sum at $r$ equals $c_p^3\bar c_q^{\,2}$ and the cubic coefficient at $r$ is zero.

### 2612.13264-F2: Fifth-harmonic generation from cos x and the Galerkin contrast

![Fifth-harmonic generation from cos x and the Galerkin contrast](figures/fig2-fifth-harmonic-and-galerkin.png)

Files: [`fig2-fifth-harmonic-and-galerkin.svg`](figures/fig2-fifth-harmonic-and-galerkin.svg) · [`fig2-fifth-harmonic-and-galerkin.pdf`](figures/fig2-fifth-harmonic-and-galerkin.pdf) · [`fig2-fifth-harmonic-and-galerkin.png`](figures/fig2-fifth-harmonic-and-galerkin.png)

- **Statement depicted:** Proposition 4; Corollary 3 (single-mode invariance); Remark 5 (Galerkin versus unprojected)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Numerical: computation illustrating a stated result; not part of any proof
- **Parameters:** `d = 1`, `kappa = 1.0`, `beta = 1.0`, `gamma = 1.0`, `N = 64`, `dt_small = 1e-05`, `T_small = 0.002`, `dt_long = 0.0001`, `T_long = 1.0`, `scheme = Fourier pseudo-spectral ETDRK4 (complex linear symbol)`
- **Automated checks:**
  - PASS: initial slope of û(5,t) = −iγ/32 (cubic fit, Δt = 1e-7, t ≤ 2e-5) (slope +5.65e-10-0.03125000i vs −0.03125i)
  - PASS: û(5,0) = 0 exactly ()
  - PASS: cos³x, cos⁵x coefficients at ±3, ±5: 1/8 and 1/32 ()
  - PASS: unprojected cos x datum leaves E_S (mass outside S > 1e-4 at t = 1) (9.01e-04)
  - PASS: Galerkin flow stays in E_S exactly ()
  - PASS: single-mode datum stays in E_S up to rounding (Corollary 3) (max 2.3e-16)

**Caption.** (a) Exact Fourier coefficients of $u_0=\cos x$ and of the nonlinear terms at $t=0$: $|u_0|^2u_0=\cos^3x$ has support $\{\pm1,\pm3\}$ and $|u_0|^4u_0=\cos^5x$ has support $\{\pm1,\pm3,\pm5\}$ with coefficient $1/32$ at $\pm5$; hence only the quintic term feeds mode 5. (b) Numerical solution of (1) in $d=1$ ($\kappa=\beta=\gamma=1$, $64$ modes, ETDRK4): $|\hat u(5,t)|$ against $\gamma t/32$ from Proposition 4. (c) Norm of the part of the solution outside $S$ for the unprojected flow from $\cos x$ ($S=\{\pm1\}$), for the Galerkin-projected flow of Remark 5 from the same datum (identically zero by construction; exact zeros are drawn at $10^{-17}$), and for the single-mode datum $e^{ix}$ ($S=\{1\}$), which stays in $E_S$ up to rounding (Corollary 3). The Galerkin model staying in $E_S$ says nothing about the unprojected equation (Remark 5). Computations illustrate the proved statements and are not part of their proofs.

## Scope and limitations

- The theorems concern Fourier coordinate subspaces only; they do not exclude other finite-dimensional invariant manifolds, do not rule out useful Galerkin or envelope approximations, and do not show that every solution populates infinitely many modes (Remark 6).
- F1 is one example support; the theorem's proof covers every finite $T$ with $|T|\ge2$.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2612.13264-fourier-subspace-noninvariance/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

