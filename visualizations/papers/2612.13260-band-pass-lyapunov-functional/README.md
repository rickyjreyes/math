# Figures for aiXiv:2612.13260

**The Band-Pass Lyapunov Functional Generates the Band-Pass Amplitude Equation: A Complete Variational and Energy-Dissipation Proof** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2612.13260> (version 2 read on 2027-01-01; PDF SHA-256 `5d7834fc76284003…`)
- Source used: [`rickyjreyes/math` @ `35a12ab8290c` : `papers/band-pass-amplitude-negative-gradient-flow/E14_full_proof.tex`](https://github.com/rickyjreyes/math/blob/35a12ab8290c88ead5e1b5903bee79e8f671ba4a/papers/band-pass-amplitude-negative-gradient-flow/E14_full_proof.tex); comparison with the published file: published PDF text identical to the local PDF except the title line (aiXiv v2 title still carries the E14/E13 labels).
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

The band-pass energy $E[A]=\int(-r|A|^2-a|\nabla A|^2+b|\Delta A|^2+\frac\beta2|A|^4)$ on a flat torus $\mathbb T^d$, $1\le d\le3$, generates $\partial_tA=(r-a\Delta-b\Delta^2)A-\beta|A|^2A$ as its negative complex $L^2$ gradient flow, with $\frac{d}{dt}E=-2\|\partial_tA\|^2$ (Theorem 1); it equals the centered Swift-Hohenberg energy (Proposition 1); the linear symbol is maximised on $|k|=k_\star$; and $E\ge-\mu_+^2|\Omega|/(2\beta)$ for $\beta>0$ (Proposition 2).

## Assumptions and domain

- $\Omega=\mathbb T^d$, $1\le d\le3$, periodic; $r\in\mathbb R$, $a,b>0$, $\beta\ge0$ (Proposition 2: $\beta>0$).
- Theorem 1's dissipation identity: $A\in C^1([0,T];H^4(\Omega;\mathbb C))$ solving (1.4).
- Figures use illustrative $a=2$, $b=1$, $r=-0.5$, $\beta=1$.

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2612.13260-F1](figures/fig1-densities-floor-and-sign.svg) | Proposition 1 (2.1)-(2.2); Proposition 2 proof (pointwise bound); symbol (3.1)-(3.2); Section 5 item 5 | analytical, illustrative | passed |
| [2612.13260-F2](figures/fig2-two-dimensional-dissipation.svg) | Theorem 1 (1.5)-(1.6); Proposition 2 (4.1) | numerical, analytical | passed |

### 2612.13260-F1: Centered and uncentered energies, the pointwise floor, and the sign requirement

![Centered and uncentered energies, the pointwise floor, and the sign requirement](figures/fig1-densities-floor-and-sign.png)

Files: [`fig1-densities-floor-and-sign.svg`](figures/fig1-densities-floor-and-sign.svg) · [`fig1-densities-floor-and-sign.pdf`](figures/fig1-densities-floor-and-sign.pdf) · [`fig1-densities-floor-and-sign.png`](figures/fig1-densities-floor-and-sign.png)

- **Statement depicted:** Proposition 1 (2.1)-(2.2); Proposition 2 proof (pointwise bound); symbol (3.1)-(3.2); Section 5 item 5
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `a = 2.0`, `b = 1.0`, `r = -0.5`, `beta = 1.0`, `kstar2 = 1.0`, `mu = 0.5`, `L_a = 6*pi`, `N_a = 512`, `field_a = e^{ix}(1 + 0.5 cos(x/3)) + 0.3 e^{-2ix/3}`
- **Automated checks:**
  - PASS: ∫ uncentered density = ∫ centered density (Proposition 1) (E = 10.756410365722 vs 10.756410365722)
  - PASS: densities differ pointwise (equivalence is integral, not pointwise) (max |Δe| = 2.700)
  - PASS: pointwise bound β/2 s² − μs ≥ −μ₊²/(2β) on a dense grid (four μ) ()
  - PASS: sympy: r + a q − b q² ≡ μ − b(q − k⋆²)² (3.2) ()

**Caption.** Illustrative parameters $a=2$, $b=1$, $r=-0.5$, $\beta=1$ ($k_\star^2=1$, $\mu=0.5$). (a) For the smooth field $A=e^{ix}(1+\frac12\cos\frac x3)+0.3e^{-2ix/3}$ on $\mathbb T^1_{6\pi}$, the uncentered density of (1.1) and the centered density of (2.2) differ pointwise (they differ by a periodic total derivative), but their running integrals (lower panel) agree at $x=L$, as Proposition 1 states: the equivalence uses periodic integration by parts. (b) The pointwise lower bound used in Proposition 2, $\frac\beta2s^2-\mu s\ge-\mu_+^2/(2\beta)$ for $s=|A|^2\ge0$, shown for $\mu<0$, $\mu=0$ and $\mu>0$; equality holds at $s=\mu_+/\beta$. (c) Linear symbol $\lambda(k)=\mu-b(k^2-k_\star^2)^2$ of the declared flow, with ultraviolet damping, against the opposite sign $\mu+b(k^2-k_\star^2)^2$ excluded in Section 5, which amplifies high frequencies.

### 2612.13260-F2: Lyapunov descent on the two-dimensional torus (numerical illustration)

![Lyapunov descent on the two-dimensional torus (numerical illustration)](figures/fig2-two-dimensional-dissipation.png)

Files: [`fig2-two-dimensional-dissipation.svg`](figures/fig2-two-dimensional-dissipation.svg) · [`fig2-two-dimensional-dissipation.pdf`](figures/fig2-two-dimensional-dissipation.pdf) · [`fig2-two-dimensional-dissipation.png`](figures/fig2-two-dimensional-dissipation.png)

- **Statement depicted:** Theorem 1 (1.5)-(1.6); Proposition 2 (4.1)
- **Evidence class:** Numerical: computation illustrating a stated result; not part of any proof; Analytical: exact formula or identity stated in the manuscript
- **Parameters:** `d = 2`, `L = 12*pi`, `N = 96`, `r = -0.5`, `a = 2.0`, `b = 1.0`, `beta = 1.0`, `dt = 0.01`, `T = 50.0`, `seed = 20270102`, `scheme = Fourier pseudo-spectral ETDRK4`, `initial_datum = complex Gaussian noise amplitude 0.1, Fourier support |k| <= 2`
- **Automated checks:**
  - PASS: E(t) non-increasing along the computed trajectory (max increment -3.53e-03)
  - PASS: E(t) ≥ −μ₊²|Ω|/(2β) (Proposition 2) (min E = -142.150 ≥ -177.653)
  - PASS: integrated identity (1.6) relative defect < 1e-5 (max defect 1.13e-07)

**Caption.** Pseudo-spectral ETDRK4 solution of $\partial_tA=(r-a\Delta-b\Delta^2)A-\beta|A|^2A$ on $\mathbb T^2_L$, $L=12\pi$ ($96^2$ modes, $\Delta t=0.01$), $a=2$, $b=1$, $r=-0.5$, $\beta=1$, from a band-limited random datum (fixed seed). (a)-(c) $\mathrm{Re}\,A$ at $t=5,15,50$; the selected length scale is near $2\pi/k_\star$. (d) $E[A(t)]$ (left axis) is non-increasing and stays above the bound $-\mu_+^2|\Omega|/(2\beta)$ of Proposition 2 (dashed); the relative defect of the integrated identity (1.6) (right axis, grey; time integral by cumulative Simpson quadrature) measures discretisation error only. The manuscript proves (1.5)-(1.6) for solutions with $A\in C^1([0,T];H^4)$; it does not assert global existence or convergence to an equilibrium, and this computation is not part of any proof.

## Scope and limitations

- The manuscript does not derive the amplitude model from a separate physical action and does not prove convergence to an equilibrium; the figures do not suggest otherwise.
- This aiXiv record overlaps 2612.13256 almost entirely (the repository's RELATIONSHIP.md records the relationship); its figures are complementary illustrations of the same results, not independent evidence.
- The aiXiv v2 title differs from the local source title line ("... Generates the Band-Pass Flow"); the mathematical content is identical.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2612.13260-band-pass-lyapunov-functional/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

