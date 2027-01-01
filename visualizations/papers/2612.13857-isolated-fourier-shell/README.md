# Figures for aiXiv:2612.13857

**An Isolated Fourier Shell Cannot Support a Nonzero L² Bound State** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2612.13857> (version 1 read on 2027-01-01; PDF SHA-256 `80a20b5dce09a16f…`, source SHA-256 `41893545b21b834a…`)
- Source used: [`rickyjreyes/math` @ `35a12ab8290c` : `papers/isolated-fourier-shell-no-l2-bound-state/main.tex`](https://github.com/rickyjreyes/math/blob/35a12ab8290c88ead5e1b5903bee79e8f671ba4a/papers/isolated-fourier-shell-no-l2-bound-state/main.tex); comparison with the published file: identical.
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

If $u\in L^2(\mathbb R^d)$ and $\operatorname{supp}\hat u\subseteq\{|\xi|=k_0\}$ then $u=0$, because the shell is Lebesgue-null and Plancherel holds (Theorem 1). Consequently the free Helmholtz equation and $P(-\Delta)u=\lambda u$ with nonconstant polynomial $P$ have no nonzero $L^2$ solutions (Corollaries 2-3). Modulated wave packets $u_R$ show that a fixed carrier wavenumber leaves the envelope scale free (Proposition 5).

## Assumptions and domain

- $d\ge1$, $k_0\ge0$, $u\in L^2(\mathbb R^d;\mathbb C)$, unitary Fourier transform (1); support in the distributional or essential sense.
- Proposition 5: $k_0>0$, $f\in\mathcal S$ nonzero with $\operatorname{supp}\hat f\subset B(0,\rho)$.
- Figures: $d=1$, $k_0=8$, $\rho=1$ (F1); $d=2$ illustrative polynomial and Gaussian (F2).

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2612.13857-F1](figures/fig1-carrier-versus-envelope.svg) | Proposition 5, (14)-(19) | analytical, numerical, illustrative | passed |
| [2612.13857-F2](figures/fig2-null-shells.svg) | Theorem 1 proof (6)-(8); Corollary 3 (13) | analytical, numerical, illustrative | passed |

### 2612.13857-F1: Fixed carrier k₀, free envelope scale R: the wave-packet family of Proposition 5

![Fixed carrier k₀, free envelope scale R: the wave-packet family of Proposition 5](figures/fig1-carrier-versus-envelope.png)

Files: [`fig1-carrier-versus-envelope.svg`](figures/fig1-carrier-versus-envelope.svg) · [`fig1-carrier-versus-envelope.pdf`](figures/fig1-carrier-versus-envelope.pdf) · [`fig1-carrier-versus-envelope.png`](figures/fig1-carrier-versus-envelope.png)

- **Statement depicted:** Proposition 5, (14)-(19)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Numerical: computation illustrating a stated result; not part of any proof; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `d = 1`, `k0 = 8.0`, `rho = 1.0`, `R_values = [1.0, 2.0, 4.0]`, `fhat = exp(-1/(1-(xi/rho)^2)) on |xi| < rho`
- **Automated checks:**
  - PASS: (15) ‖u_R‖₂ = ‖f‖₂ (quadrature, 12 values of R) (max rel dev 3.8e-08)
  - PASS: (18) ‖|x|u_R‖₂ = R‖|x|f‖₂ (max rel dev 4.1e-05)
  - PASS: (17) û_R vanishes outside B(k₀, ρ/R) ()
  - PASS: Plancherel ‖f‖₂ = ‖f̂‖₂ (unitary convention) (rel dev 1.1e-12)

**Caption.** Proposition 5 in $d=1$ with carrier $k_0=8$, $\omega_0=+1$, and $f$ the inverse Fourier transform of the smooth bump $\hat f(\xi)=e^{-1/(1-\xi^2)}$ on $|\xi|<\rho=1$ ($f$ is Schwartz). (a) $\mathrm{Re}\,u_R$ and the envelope $|u_R|=R^{-1/2}|f(x/R)|$ for $R=1,2,4$ (offset vertically). (b) $|\hat u_R(\xi)|=R^{1/2}|\hat f(R(\xi-k_0))|$, supported in $B(k_0,\rho/R)$ (17), so every component satisfies $||\xi|-k_0|<\rho/R$ (19). (c) Over a range of $R$, $\|u_R\|_2$ stays equal to $\|f\|_2$ (15) while $\||x|u_R\|_2=R\,\||x|f\|_2$ grows linearly (18) and the bandwidth $\rho/R$ shrinks. The packets are kinematic constructions and are not claimed to solve any equation; each has spectral content off the exact shell, consistent with Theorem 1.

### 2612.13857-F2: Why shells carry no L² mass, and the shells of a polynomial dispersion relation

![Why shells carry no L² mass, and the shells of a polynomial dispersion relation](figures/fig2-null-shells.png)

Files: [`fig2-null-shells.svg`](figures/fig2-null-shells.svg) · [`fig2-null-shells.pdf`](figures/fig2-null-shells.pdf) · [`fig2-null-shells.png`](figures/fig2-null-shells.png)

- **Statement depicted:** Theorem 1 proof (6)-(8); Corollary 3 (13)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Numerical: computation illustrating a stated result; not part of any proof; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `d = 2`, `k0 = 2.0`, `sigma = 0.6`, `P = t^3 - 11.25 t^2 + 35.25 t`, `lam = 25.0`
- **Automated checks:**
  - PASS: sympy: P(t) − 25 = (t − 1)(t − 4)(t − 6.25) ()
  - PASS: tube mass → 0 monotonically as δ → 0 (mass at δ = 1e-4: 1.89e-04)
  - PASS: small-δ slope of tube mass is 1 (slope 1.0000)

**Caption.** (a) Corollary 3 with the illustrative nonconstant polynomial $P(t)=t^3-11.25t^2+35.25t$ and $\lambda=25$, so $P(t)-\lambda=(t-1)(t-4)(t-6.25)$: the symbol $P(|\xi|^2)-\lambda$ on $\mathbb R^2$ (diverging colours) vanishes exactly on the three shells $|\xi|=1,2,2.5$ (white), which contain the Fourier support of any distributional solution (13). (b) For a fixed $L^2$ function on $\mathbb R^2$ ($\hat u$ a Gaussian of width $\sigma=0.6$ centred at $(2,0)$), the $L^2$ mass in the tube $\{||\xi|-k_0|<\delta\}$ around $k_0=2$ and the tube's area $4\pi k_0\delta$ both tend to zero linearly as $\delta\to0$, computed by quadrature; the shell itself has measure zero, which is the mechanism of (6)-(8). The function and polynomial are illustrative.

## Scope and limitations

- Whole-space, linear, homogeneous statements only: no conclusion about nonlinear localised states, trapped states, or bounded/periodic-domain modes (Section 4).
- The wave packets are kinematic constructions, not solutions of a stated equation.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2612.13857-isolated-fourier-shell/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

