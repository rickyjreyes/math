# Figures for aiXiv:2612.13258

**Linear Spectral Concentration and Convergence of the Dominant Fourier Wavenumber** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2612.13258> (version 2 read on 2027-01-01; PDF SHA-256 `9acbe7c0779dc7a5…`, source SHA-256 `d07c02aa00ed5825…`)
- Source used: [`rickyjreyes/math` @ `35a12ab8290c` : `papers/e16-linear-spectral-concentration/main.tex`](https://github.com/rickyjreyes/math/blob/35a12ab8290c88ead5e1b5903bee79e8f671ba4a/papers/e16-linear-spectral-concentration/main.tex); comparison with the published file: identical.
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

For $\partial_tA=(r-a\Delta-b\Delta^2)A$ on $\mathbb R^d$ with $a,b>0$: the exact modal power law $P(\xi,t)=P(\xi,0)e^{2\lambda(\xi)t}$; exponential concentration of the normalised spectral measure in every tube around $|\xi|=k_\star=\sqrt{a/2b}$ under the essential-support hypothesis (H); radial convergence of every spectral maximiser under an additional $C_0$ hypothesis, with an $O(t^{-1/2})$ bound when a shell frequency is populated; the radial formulation; a counterexample showing (H) is needed; and a torus qualification. The manuscript stresses that this is linear spectral selection, not nonlinear localisation or confinement.

## Assumptions and domain

- $d\ge1$, $a,b>0$, $r\in\mathbb R$, $A_0\in L^2(\mathbb R^d)$, $A_0\ne0$; unitary Fourier transform (2).
- Theorem 3.1 requires (H): positive initial spectral mass in every tube around $|\xi|=k_\star$.
- Theorem 4.1 additionally requires a nonnegative $C_0$ representative of $|\hat A_0|^2$; Corollary 4.2 requires $f(\eta_\star)>0$ at a shell point.
- Figures: $a=2$, $b=1$, $r=-1$ ($k_\star=1$, $\mu=0$); radial ($d=2$) initial spectra chosen for illustration.

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2612.13258-F1](figures/fig1-radial-spectrum-evolution.svg) | Proposition 2.1 (6); radial law (20); Theorem 3.1 / Corollary 5.1 (21); Remark 3.2 | analytical, illustrative | passed |
| [2612.13258-F2](figures/fig2-concentration-and-argmax.svg) | Theorem 3.1 (ν_t(E_δ) ≤ C_δ e^{-b k⋆² δ² t}); Corollary 4.2 (18) in the radial form of Corollary 5.1 | analytical, numerical, illustrative | passed |
| [2612.13258-F3](figures/fig3-counterexample-and-torus.svg) | Proposition 6.1 (failure without spectral access); Remark 6.2 (flat tori) | analytical, illustrative | passed |

### 2612.13258-F1: Normalised radial spectral density concentrates on k = k⋆ while the total power decays

![Normalised radial spectral density concentrates on k = k⋆ while the total power decays](figures/fig1-radial-spectrum-evolution.png)

Files: [`fig1-radial-spectrum-evolution.svg`](figures/fig1-radial-spectrum-evolution.svg) · [`fig1-radial-spectrum-evolution.pdf`](figures/fig1-radial-spectrum-evolution.pdf) · [`fig1-radial-spectrum-evolution.png`](figures/fig1-radial-spectrum-evolution.png)

- **Statement depicted:** Proposition 2.1 (6); radial law (20); Theorem 3.1 / Corollary 5.1 (21); Remark 3.2
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `a = 2.0`, `b = 1.0`, `r = -1.0`, `kstar = 1.0`, `mu = 0.0`, `d = 2`, `times = [0, 2, 5, 20, 80]`, `initial_spectrum = k[exp(-(k-0.35)^2/0.02) + 0.3 exp(-(k-1.8)^2/0.02) + 0.002 exp(-k^2/4)]`
- **Automated checks:**
  - PASS: (6)/(20): closed form equals RK4 solution of dP/dt = 2λP at five wavenumbers (t = 5) (max rel dev 1.7e-11)
  - PASS: log-domain evaluation equals direct evaluation (9.7e-16)
  - PASS: (H): P(k,0) > 0 on every neighbourhood of k⋆ (P(k⋆,0) = 1.558e-03)
  - PASS: Z(t) is decreasing (μ = 0) ()

**Caption.** Exact evolution (20), $\mathcal{P}(k,t)=\mathcal{P}(k,0)e^{2[\mu-b(k^2-k_\star^2)^2]t}$, of an illustrative radial initial spectrum for $a=2$, $b=1$, $r=-1$, so $k_\star=1$ and $\mu=0$. The initial spectrum (grey) peaks at $k=0.35$ and carries only a weak broad component near $k_\star$, which suffices for hypothesis (H). (a) Normalised density $\mathcal{P}(k,t)/Z(t)$ (logarithmic axis): mass concentrates in every fixed neighbourhood of $k_\star$ (Corollary 5.1). (b) The unnormalised total $Z(t)=\int\mathcal{P}\,dk$ tends to zero because $\mu=0$ and the shell has measure zero (Remark 3.2): concentration of $\mathcal{P}/Z$ does not mean persistent amplitude. The curves evaluate the exact formula; the initial spectrum is an illustrative choice, not data from the manuscript.

### 2612.13258-F2: Exponential concentration bound and the O(t^-1/2) argmax bound

![Exponential concentration bound and the O(t^-1/2) argmax bound](figures/fig2-concentration-and-argmax.png)

Files: [`fig2-concentration-and-argmax.svg`](figures/fig2-concentration-and-argmax.svg) · [`fig2-concentration-and-argmax.pdf`](figures/fig2-concentration-and-argmax.pdf) · [`fig2-concentration-and-argmax.png`](figures/fig2-concentration-and-argmax.png)

- **Statement depicted:** Theorem 3.1 (ν_t(E_δ) ≤ C_δ e^{-b k⋆² δ² t}); Corollary 4.2 (18) in the radial form of Corollary 5.1
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Numerical: computation illustrating a stated result; not part of any proof; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `a = 2.0`, `b = 1.0`, `r = -1.0`, `kstar = 1.0`, `deltas = [0.1, 0.2, 0.3]`, `t_max = 200`
- **Automated checks:**
  - PASS: ν_t(E_δ) ≤ C_δ e^{-b k⋆² δ² t} at all 801 sampled t, δ ∈ {0.1, 0.2, 0.3} ()
  - PASS: (18) holds at all 161 sampled t (min(bound − error) = 5.407e-02)
  - PASS: argmax error → 0 (k_t → k⋆) (|k_t − k⋆| at t = 1000: 3.12e-05)

**Caption.** Same datum as Figure F1. (a) Mass outside the tube, $\nu_t(E_\delta)$ with $E_\delta=\{|k-k_\star|\ge\delta\}$ (solid), and the bound $C_\delta e^{-bk_\star^2\delta^2t}$ of Theorem 3.1 (dashed), with $C_\delta=F/c_\delta$ computed exactly as in its proof ($F=\int\mathcal{P}(k,0)dk$, $c_\delta$ the initial mass of $\{q<k_\star^2\delta^2/2\}$). The bound holds at every sampled $t$ and is far from sharp for this datum; for $\delta=0.1$ it exceeds 1 throughout the window and lies off-scale. (b) Radial argmax error $|k_t-k_\star|$ (solid) and the bound (18), $\sqrt{\log(M/\mathcal{P}(k_\star,0))/(2bk_\star^2t)}$ with $M=\sup_k\mathcal{P}(k,0)$ (dashed). For small $t$ the maximiser remains at the initial peak near $k=0.35$ and then jumps to the neighbourhood of $k_\star$. For this smooth datum the observed error decays faster than $t^{-1/2}$ (dotted reference slope $t^{-1}$); (18) is an upper bound, and no claim about its sharpness is made.

### 2612.13258-F3: Why hypothesis (H) is needed, and why a fixed torus need not select k⋆

![Why hypothesis (H) is needed, and why a fixed torus need not select k⋆](figures/fig3-counterexample-and-torus.png)

Files: [`fig3-counterexample-and-torus.svg`](figures/fig3-counterexample-and-torus.svg) · [`fig3-counterexample-and-torus.pdf`](figures/fig3-counterexample-and-torus.pdf) · [`fig3-counterexample-and-torus.png`](figures/fig3-counterexample-and-torus.png)

- **Statement depicted:** Proposition 6.1 (failure without spectral access); Remark 6.2 (flat tori)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `a = 2.0`, `b = 1.0`, `r = -1.0`, `kstar = 1.0`, `delta = 0.3`, `counter_support = [1.3, 2.3]`, `torus_d = 1`, `L_range = [3, 40]`
- **Automated checks:**
  - PASS: counterexample maximiser satisfies k_t > k⋆ + δ for all sampled t (min k_t = 1.3058)
  - PASS: counterexample datum vanishes on k ≤ k⋆ + δ ()
  - PASS: selected lattice radius within one spacing 2π/L of k⋆ ()

**Caption.** (a) Radial argmax $k_t$ for the datum of Figure F1, which satisfies (H), and for the counterexample datum of Proposition 6.1, a smooth bump supported in $1.3<k<2.3$, i.e. in $|\xi|>k_\star+\delta$ with $\delta=0.3$. The multiplier preserves Fourier support, so the counterexample's maximiser stays in $k>k_\star+\delta$ for all $t$ (shaded region excluded). (b) Remark 6.2 on $\mathbb T^1_L$ with every lattice mode populated: the selected radius is the admissible $|\xi_n|=2\pi|n|/L$ maximising $\lambda$, and its distance to $k_\star$ (markers) vanishes only when $k_\star L/2\pi$ is an integer. It never exceeds the lattice spacing $2\pi/L$ (dashed), since the maximiser is one of the two lattice radii bracketing $k_\star$. Both panels evaluate exact formulas.

## Scope and limitations

- The figures illustrate the theorems for explicit data; they are not additional evidence beyond the proofs.
- Nothing here implies a whole-space bound state, nonlinear pattern persistence, phase or direction selection, or spatial confinement (Section 7).
- The observed $t^{-1}$ decay of the argmax error in F2(b) is a property of the chosen smooth datum only.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2612.13258-linear-spectral-concentration/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

