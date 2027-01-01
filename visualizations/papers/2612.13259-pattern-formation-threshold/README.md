# Figures for aiXiv:2612.13259

**Exact Pattern-Formation Threshold in the Continuum** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2612.13259> (version 2 read on 2027-01-01; PDF SHA-256 `fe5efb018c2e9c40…`, source SHA-256 `7637e41644b49801…`)
- Source used: [`rickyjreyes/math` @ `35a12ab8290c` : `papers/e61-pattern-formation-threshold/main.tex`](https://github.com/rickyjreyes/math/blob/35a12ab8290c88ead5e1b5903bee79e8f671ba4a/papers/e61-pattern-formation-threshold/main.tex); comparison with the published file: identical.
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

For $L_r=rI-a(\Delta+k_\star^2)^2$ on $L^2(\mathbb R^d)$ ($a,k_\star>0$): $\sigma(L_r)=(-\infty,r]$ and $\|e^{tL_r}\|=e^{rt}$, so the critical centered parameter is exactly $r_c=0$; at $r=0$ solutions decay strongly but not uniformly; for $r>0$ there are exponentially growing data. The unstable set is the annulus (8)-(9), collapsing onto $|k|=k_\star$ as $r\downarrow0$; on the torus the threshold is $r_c(L)\ge0$ with $r_c(L)\to0$; and the uncentered threshold is $r_{0,c}=-\alpha^2/(4b)$.

## Assumptions and domain

- $d\ge1$, $a>0$, $k_\star>0$, $r\in\mathbb R$, domain $H^4(\mathbb R^d)$; unitary Fourier transform.
- Proposition 2: flat torus $\mathbb T^d_L$, lattice $2\pi\mathbb Z^d/L$. Proposition 3: $\alpha,b>0$.
- Figures use $a=1$, $k_\star=1$ (F1-F3a) and $\alpha=2$, $b=1$ (F3b); F2 uses illustrative Gaussian spectral data in $d=1$.

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2612.13259-F1](figures/fig1-stability-diagram.svg) | Theorem 1 (r_c = 0); Proposition 1 (8)-(9); Remark 1 (near-onset half-width) | analytical | passed |
| [2612.13259-F2](figures/fig2-critical-strong-not-uniform.svg) | Theorem 1, cases 1-3; ‖e^{tL_r}‖ = e^{rt} (2); Plancherel identity (7) | analytical, numerical, illustrative | passed |
| [2612.13259-F3](figures/fig3-periodic-threshold-and-translation.svg) | Proposition 2 (10)-(11); Proposition 3 (12)-(13) | analytical, numerical | passed |

### 2612.13259-F1: Linear stability diagram: unstable annulus opening at r = 0

![Linear stability diagram: unstable annulus opening at r = 0](figures/fig1-stability-diagram.png)

Files: [`fig1-stability-diagram.svg`](figures/fig1-stability-diagram.svg) · [`fig1-stability-diagram.pdf`](figures/fig1-stability-diagram.pdf) · [`fig1-stability-diagram.png`](figures/fig1-stability-diagram.png) · interactive: [`interactive/threshold-explorer.html`](interactive/threshold-explorer.html)

- **Statement depicted:** Theorem 1 (r_c = 0); Proposition 1 (8)-(9); Remark 1 (near-onset half-width)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript
- **Parameters:** `a = 1.0`, `kstar = 1.0`, `r_values_b = [-0.3, 0.0, 0.3]`
- **Automated checks:**
  - PASS: λ_r = 0 on both boundary radii of (9) (max |λ| = 7.8e-16)
  - PASS: exact half-width / (2k⋆)⁻¹√(r/a) → 1 as r ↓ 0 (Remark 1) (ratios 1.00125550, 1.00001250, 1.00000013, 1.00000000)
  - PASS: sup_k λ_r = r attained at |k| = k⋆ (r = 0.3) ()
  - PASS: interactive page loads without script errors or network requests ()
  - PASS: interactive page reproduces r_c(L) (d = 1, 2, 3), annulus radii and box instability of the Python build (30 parameter sets) (max deviation 0.0e+00)

**Caption.** (a) Sign of the growth rate $\lambda_r(k)=r-a(|k|^2-k_\star^2)^2$ in the $(|k|,r)$ plane ($a=1$, $k_\star=1$). The unstable set (8) is shaded; its boundary is $|k|^2=k_\star^2\pm\sqrt{r/a}$. It is empty for $r\le0$ and opens at $r=0$ from the shell $|k|=k_\star$, so $r_c=0$ (3). For $0<r<ak_\star^4$ it is the annulus (9); for $r\ge ak_\star^4$ the inner radius reaches zero. The dashed curves show the near-onset half-width $\sqrt{r/a}/(2k_\star)$ of Remark 1, which is asymptotic as $r\downarrow0$ only. (b) $\lambda_r$ for $r=-0.3,0,0.3$: the maximum $r$ is attained exactly on $|k|=k_\star$ (wavelength $2\pi/k_\star$), and the essential range is $(-\infty,r]=\sigma(L_r)$.

### 2612.13259-F2: At r = 0 every solution decays, but the semigroup norm stays 1

![At r = 0 every solution decays, but the semigroup norm stays 1](figures/fig2-critical-strong-not-uniform.png)

Files: [`fig2-critical-strong-not-uniform.svg`](figures/fig2-critical-strong-not-uniform.svg) · [`fig2-critical-strong-not-uniform.pdf`](figures/fig2-critical-strong-not-uniform.pdf) · [`fig2-critical-strong-not-uniform.png`](figures/fig2-critical-strong-not-uniform.png)

- **Statement depicted:** Theorem 1, cases 1-3; ‖e^{tL_r}‖ = e^{rt} (2); Plancherel identity (7)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Numerical: computation illustrating a stated result; not part of any proof; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `a = 1.0`, `kstar = 1.0`, `d = 1`, `widths = [0.3, 0.1, 0.03, 0.01]`, `r_values = [-0.05, 0, 0.05]`
- **Automated checks:**
  - PASS: r = 0: every plotted solution norm strictly decreasing ()
  - PASS: r = 0: norms < 1 = ‖e^{tL_0}‖ for t > 0 ()
  - PASS: at each t, data closer to the shell decay more slowly (sup over data approaches 1) (at t = 1e4: 0.091, 0.158, 0.288, 0.492)
  - PASS: observed late-time slope for w = 0.3 is −1/4 (reference curve) (slope -0.2500)
  - PASS: r > 0 growth stays below e^{rt} and grows ()

**Caption.** Exact solution norms in $d=1$ ($a=1$, $k_\star=1$) for even data with $|\hat u_0|^2$ a pair of Gaussian bumps of width $w$ centred at $\pm k_\star$, computed from the Plancherel formula (7) by adaptive quadrature. (a) At $r=0$, each solution norm decreases to zero (strong stability), more slowly for data concentrated closer to the shell; for these data the decay follows $t^{-1/4}$ (dotted), a Laplace-type rate specific to data with $\hat u_0(\pm k_\star)\ne0$ in $d=1$. The semigroup norm $\|e^{tL_0}\|=1$ (dashed) is the supremum over all data and is never attained, so the decay is not uniform. (b) The three regimes of Theorem 1 for the datum $w=0.03$: exponential decay for $r<0$, strong but non-uniform decay at $r=0$, and exponential growth for $r>0$, each below the semigroup norm $e^{rt}$ (dashed). The data are illustrative.

### 2612.13259-F3: Periodic-box threshold r_c(L) and centered versus uncentered control parameters

![Periodic-box threshold r_c(L) and centered versus uncentered control parameters](figures/fig3-periodic-threshold-and-translation.png)

Files: [`fig3-periodic-threshold-and-translation.svg`](figures/fig3-periodic-threshold-and-translation.svg) · [`fig3-periodic-threshold-and-translation.pdf`](figures/fig3-periodic-threshold-and-translation.pdf) · [`fig3-periodic-threshold-and-translation.png`](figures/fig3-periodic-threshold-and-translation.png)

- **Statement depicted:** Proposition 2 (10)-(11); Proposition 3 (12)-(13)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Numerical: computation illustrating a stated result; not part of any proof
- **Parameters:** `a = 1.0`, `kstar = 1.0`, `L_range = [2, 40]`, `d = [1, 2, 3]`, `alpha = 2.0`, `b = 1.0`
- **Automated checks:**
  - PASS: d = 1: r_c(L) = 0 at L = 2πn/k⋆ ()
  - PASS: r_c(L) ≥ 0 for d = 1, 2, 3 (10) ()
  - PASS: r_c(L) ≤ proof's squeeze bound for d = 1, 2, 3 ()
  - PASS: squeeze bound small for large L (→ 0) (max for L > 30: 0.036)
  - PASS: min of neutral curve = −α²/(4b) (-1.0000000000)
  - PASS: sympy: r₀ + α|k|² − b|k|⁴ ≡ μ − b(|k|² − k⋆²)² (12) ()

**Caption.** (a) Threshold $r_c(L)=a\min_{n\in\mathbb Z^d}(|2\pi n/L|^2-k_\star^2)^2$ on the torus $\mathbb T^d_L$ (10), $a=1$, $k_\star=1$, computed by exhaustive minimisation over the lattice, for $d=1,2,3$. It vanishes exactly when an admissible wavevector lies on the shell (these zeros fall off the logarithmic axis) and tends to zero as $L\to\infty$ (11); the set of zeros is larger for larger $d$. (b) Neutral curve $r_0=bk^4-\alpha k^2$ of the uncentered dispersion relation $\lambda(k)=r_0+\alpha k^2-bk^4$ ($\alpha=2$, $b=1$): instability first occurs at $r_{0,c}=-\alpha^2/(4b)=-1$ (13), at $k_\star^2=\alpha/(2b)$, which is $\mu_c=0$ in centered coordinates $\mu=r_0+\alpha^2/(4b)$ (12) (right axis).

## Scope and limitations

- Linear instability only: no nonlinear saturation, pattern existence or uniqueness, orbital stability, or localised bound states (Section 5).
- The $t^{-1/4}$ reference in F2(a) describes the chosen data, not a general decay rate.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2612.13259-pattern-formation-threshold/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

