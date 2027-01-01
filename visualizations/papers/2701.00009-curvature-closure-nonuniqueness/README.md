# Figures for aiXiv:2701.00009

**Nonuniqueness of the Regularized Nonlinear Curvature Closure: Two Exact Counterexamples and Their Scope** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2701.00009> (version 1 read on 2027-01-01; PDF SHA-256 `f899d1b24bb3b8dd…`, source SHA-256 `8025226a4e445ce9…`)
- Source used: [`rickyjreyes/math` @ `35a12ab8290c` : `papers/m6b-nonlinear-curvature-nonuniqueness/main.tex`](https://github.com/rickyjreyes/math/blob/35a12ab8290c88ead5e1b5903bee79e8f671ba4a/papers/m6b-nonlinear-curvature-nonuniqueness/main.tex); comparison with the published file: identical.
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

Two exact counterexamples for the regularized nonlinear curvature closure $N_\varepsilon[\psi]=-(\Delta\psi)\bar\psi/(|\psi|^2+\varepsilon^2e^{-2\alpha|\psi|^2})$: an infinite family of pairwise distinct operators sharing positivity, smoothness, node safety, global phase invariance and the unregularized limit (Theorem 2.1), and two smooth Dirichlet fields on $(0,\pi)^2$ with the same mass and curvature image that are not related by a constant phase (Theorem 3.1).

## Assumptions and domain

- $\varepsilon>0$, $\alpha\in\mathbb R$; Theorem 2.1 additionally fixes $S_0>0$; Theorem 3.1 uses $\Omega=(0,\pi)^2$, homogeneous Dirichlet data and mass $m>0$.
- Figures: $\varepsilon=0.5$, $\alpha=1$, $S_0=1$, $m=1$.

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2701.00009-F1](figures/fig1-closure-family.svg) | Theorem 2.1, (5)-(8) | analytical | passed |
| [2701.00009-F2](figures/fig2-dirichlet-counterexample.svg) | Theorem 3.1, (10)-(14) | analytical, numerical | passed |

### 2701.00009-F1: An infinite family of admissible closures: distinct denominators, distinct curvature values, same limit

![An infinite family of admissible closures: distinct denominators, distinct curvature values, same limit](figures/fig1-closure-family.png)

Files: [`fig1-closure-family.svg`](figures/fig1-closure-family.svg) · [`fig1-closure-family.pdf`](figures/fig1-closure-family.pdf) · [`fig1-closure-family.png`](figures/fig1-closure-family.png)

- **Statement depicted:** Theorem 2.1, (5)-(8)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript
- **Parameters:** `eps = 0.5`, `alpha = 1.0`, `S0 = 1.0`, `lambda_values = [0, 0.5, 1, 2, 5]`, `d_test = 1`
- **Automated checks:**
  - PASS: D_{ε,λ}(0) = ε² for all λ ()
  - PASS: D_{ε,λ}(s) ≥ ε²e^{−2αs} > 0 ()
  - PASS: (7): denominators pairwise distinct for s ∈ (0, 5] ()
  - PASS: (7): difference equals (λ₁ − λ₂)ε²e^{−2αs}s/(S₀ + s) ()
  - PASS: (8) strictly increasing in λ (hence injective) ()
  - PASS: sympy: (8) from definition (6) with ψ = 1 + x², d = 1 ()
  - PASS: ε → 0 limit is −2d ()

**Caption.** (a) Denominators $D_{\varepsilon,\lambda}(s)=s+\varepsilon^2e^{-2\alpha s}\bigl(1+\lambda s/(S_0+s)\bigr)$ of (5) for $\varepsilon=0.5$, $\alpha=1$, $S_0=1$ and $\lambda\in\{0,0.5,1,2,5\}$; $\lambda=0$ is the canonical M6B denominator (1). All equal $\varepsilon^2$ at $s=0$, stay above $\varepsilon^2e^{-2\alpha s}$ (dotted) and differ for every $s>0$ (7). (b) The value (8) of $N_{\varepsilon,\lambda}[1+|x|^2]$ at $x=0$ in $d=1$ as a function of $\lambda$, for several $\varepsilon$: strictly increasing in $\lambda$, so the operators are pairwise distinct. (c) The same value against $\varepsilon$: for each $\lambda$ it tends to the unregularized quotient $-\Delta\psi/\psi=-2d$ (colours as in (a)) as $\varepsilon\downarrow0$, property 4 of Theorem 2.1. The listed properties therefore do not select a unique closure (Remark 2.2: an additional principle could).

### 2701.00009-F2: Two fields on (0, π)² with equal mass, Dirichlet data and curvature image, not related by a phase

![Two fields on (0, π)² with equal mass, Dirichlet data and curvature image, not related by a phase](figures/fig2-dirichlet-counterexample.png)

Files: [`fig2-dirichlet-counterexample.svg`](figures/fig2-dirichlet-counterexample.svg) · [`fig2-dirichlet-counterexample.pdf`](figures/fig2-dirichlet-counterexample.pdf) · [`fig2-dirichlet-counterexample.png`](figures/fig2-dirichlet-counterexample.png)

- **Statement depicted:** Theorem 3.1, (10)-(14)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Numerical: computation illustrating a stated result; not part of any proof
- **Parameters:** `eps = 0.5`, `alpha = 1.0`, `m = 1.0`, `domain = (0, pi)^2`, `fd_grids = [16, 32, 64, 128, 256, 512]`
- **Automated checks:**
  - PASS: sympy: Δf = −5f and Δg = −5g (10) ()
  - PASS: sympy: ‖ψ±‖² = m (14) ()
  - PASS: sympy: f, g vanish on ∂Ω ()
  - PASS: ψ−/ψ+ = 1 at P and −1 at Q (no constant phase) (1-1.73e-16j, -1-1.73e-16j)
  - PASS: finite-difference N_ε[ψ+] converges to F_m at second order (observed order 2.000)
  - PASS: discrete images of ψ+ and ψ− agree to roundoff (max 3.9e-11)
  - PASS: F_m is real (imaginary part of N_ε[ψ+] from the exact Laplacian vanishes) ()

**Caption.** Theorem 3.1 with $\varepsilon=0.5$, $\alpha=1$, $m=1$. (a, b) Phase $\arg\psi_\pm$ of $\psi_\pm=c(f\pm ig)$, $f=\sin x\sin2y$, $g=\sin2x\sin y$, $c=\sqrt{2m}/\pi$ (cyclic colour map, lightness scaled by $|\psi_\pm|$). At $P=(\pi/2,\pi/4)$ both equal $c$, while at $Q=(\pi/4,\pi/2)$ they are $\pm ic$, so no constant phase maps one to the other. (c) The common curvature image $F_m=5A_m/(A_m+\varepsilon^2e^{-2\alpha A_m})$, $A_m=|\psi_\pm|^2$, of (13). (d) Independent check: $N_\varepsilon[\psi_\pm]$ computed with a second-order five-point Laplacian on $n\times n$ grids agrees with $F_m$ at rate $h^2$; the two discrete images differ from each other only at roundoff level, because the discrete Laplacian maps $\psi_-$ to the conjugate of its image of $\psi_+$.

## Scope and limitations

- The counterexamples concern closure uniqueness and injectivity of the stationary map only; they do not imply nonuniqueness for any time-dependent initial-value problem (Remark 4.2).
- Existence for an arbitrary prescribed forcing is not established; uniqueness could follow from an additional principle (Remark 2.2).

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2701.00009-curvature-closure-nonuniqueness/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

