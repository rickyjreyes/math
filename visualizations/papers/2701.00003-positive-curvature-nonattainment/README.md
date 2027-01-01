# Figures for aiXiv:2701.00003

**Whole-Space Nonattainment and Strict Spreading for a Positive Curvature Functional** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2701.00003> (version 1 read on 2027-01-01; PDF SHA-256 `7948656e771b9bb2…`, source SHA-256 `448211dd8bd95a0b…`)
- Source used: [`rickyjreyes/math` @ `35a12ab8290c` : `papers/positive-curvature-whole-space-nonattainment/main.tex`](https://github.com/rickyjreyes/math/blob/35a12ab8290c88ead5e1b5903bee79e8f671ba4a/papers/positive-curvature-whole-space-nonattainment/main.tex); comparison with the published file: identical.
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

For $E(\psi)=c_1\int|\nabla\psi|^2+c_2\int F(|\psi|^2)|\Delta\psi|^2$ with the bounded weight $F(s)=s/(s+\varepsilon^2e^{-2\alpha s})^2$, the fixed-mass infimum on $H^2(\mathbb R^d;\mathbb C)$ is zero and not attained for every $d\ge1$ (Theorem 1); for $1\le d\le4$ the energy is strictly increasing along mass-preserving dilation, so there is no local constrained $H^2$ minimizer (Theorem 2).

## Assumptions and domain

- $c_1,c_2,\varepsilon>0$, $\alpha\ge0$, mass $m>0$, whole space $\mathbb R^d$, $\psi\in H^2$.
- Figures: $c_1=c_2=1$, $\varepsilon=0.5$, $\alpha=1$, $m=1$; F2 uses one Gaussian profile.

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2701.00003-F1](figures/fig1-weight-and-dilation-bracket.svg) | Definition (1); asymptotics (7); identity (14)-(15); Remark 3 | analytical, finite-check | passed |
| [2701.00003-F2](figures/fig2-gaussian-dilation-energy.svg) | Theorem 1 via (10)-(12); Theorem 2 via (16)-(17) | analytical, numerical, illustrative | passed |

### 2701.00003-F1: The bounded weight F and the dilation bracket of (14) in dimensions 1-6

![The bounded weight F and the dilation bracket of (14) in dimensions 1-6](figures/fig1-weight-and-dilation-bracket.png)

Files: [`fig1-weight-and-dilation-bracket.svg`](figures/fig1-weight-and-dilation-bracket.svg) · [`fig1-weight-and-dilation-bracket.pdf`](figures/fig1-weight-and-dilation-bracket.pdf) · [`fig1-weight-and-dilation-bracket.png`](figures/fig1-weight-and-dilation-bracket.png)

- **Statement depicted:** Definition (1); asymptotics (7); identity (14)-(15); Remark 3
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Finite check: exhaustive computation on small instances; not a proof
- **Parameters:** `eps_values = [0.25, 0.5, 1.0]`, `alpha_values = [0, 1]`, `bracket = {'eps': 0.5, 'alpha': 1.0, 'd': [1, 2, 3, 4, 5, 6]}`
- **Automated checks:**
  - PASS: sympy: identity (14) 4F + dsF' = F·bracket ()
  - PASS: sympy: derivative formula (13) ()
  - PASS: bracket > 0 for d = 1..4 on the sampled range (d=1: 3, d=2: 2, d=3: 1, d=4: 5.56e-87 (bracket tends to 4 - d as s grows))
  - PASS: bracket becomes negative for d = 5, 6 ()
  - PASS: F bounded: sup F finite, F ~ s/ε⁴ and ~ 1/s at the ends (M_F ≈ 1.5695 (ε = 0.5, α = 1.0))

**Caption.** (a) The weight $F(s)=s/(s+\varepsilon^2e^{-2\alpha s})^2$ of (1) for $\varepsilon\in\{0.25,0.5,1\}$ with $\alpha=1$ (solid) and $\alpha=0$ (dashed), with the asymptotes $s/\varepsilon^4$ ($s\downarrow0$) and $1/s$ ($s\to\infty$) of (7) for $\varepsilon=0.5$; $F$ is bounded, which is all that Theorem 1 uses. (b) The bracket $4-d+2dA(1+2\alpha s)/(s+A)$, $A=\varepsilon^2e^{-2\alpha s}$, in the identity $4F+dsF'=F\cdot[\,\cdot\,]$ of (14), for $\varepsilon=0.5$, $\alpha=1$ and $d=1,\dots,6$. For $d\le4$ it is positive for all $s\ge0$ (15), giving strict spreading (Theorem 2). For $d=5,6$ it tends to $4-d<0$ (dotted), so the argument does not apply (Remark 3); this is not a proof that minimizers exist there.

### 2701.00003-F2: Mass-preserving dilation of a Gaussian drives the energy to zero and, for d ≤ 4, strictly increases it in λ

![Mass-preserving dilation of a Gaussian drives the energy to zero and, for d ≤ 4, strictly increases it in λ](figures/fig2-gaussian-dilation-energy.png)

Files: [`fig2-gaussian-dilation-energy.svg`](figures/fig2-gaussian-dilation-energy.svg) · [`fig2-gaussian-dilation-energy.pdf`](figures/fig2-gaussian-dilation-energy.pdf) · [`fig2-gaussian-dilation-energy.png`](figures/fig2-gaussian-dilation-energy.png)

- **Statement depicted:** Theorem 1 via (10)-(12); Theorem 2 via (16)-(17)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Numerical: computation illustrating a stated result; not part of any proof; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `c1 = 1.0`, `c2 = 1.0`, `eps = 0.5`, `alpha = 1.0`, `m = 1.0`, `psi = Gaussian a exp(-|x|^2/2)`, `d = [1, 2, 3, 4]`, `lam_range = [0.001, 100.0]`
- **Automated checks:**
  - PASS: mass preserved under dilation (d = 1, quadrature) ()
  - PASS: E(ψ_λ) strictly increasing in λ for d = 1..4 ()
  - PASS: E(ψ_λ) ≤ bound (12) (d = 1) ()
  - PASS: E(ψ_λ) → 0: E < 1e-5 at λ = 1e-3 for all d (5.0e-07, 1.0e-06, 1.5e-06, 2.0e-06)
  - PASS: (17): dE/dlogλ ≥ 2c₁λ²‖∇ψ‖² at every sample ()
  - PASS: (16) agrees with a finite-difference derivative of (11) (max rel err 3.2e-08)
  - PASS: scaling formula (11) equals direct evaluation of E(ψ_λ) (d = 1, λ = 0.7) (rel dev 5.3e-09)

**Caption.** Illustration with $c_1=c_2=1$, $\varepsilon=0.5$, $\alpha=1$ and the Gaussian $\psi=a\,e^{-|x|^2/2}$ of mass $m=1$. (a) $|\psi_\lambda|^2$ in $d=1$ for $\lambda=\frac14,\frac12,1,2$: the dilation (5) preserves mass (10) while spreading ($\lambda<1$) or concentrating ($\lambda>1$). (b) $E(\psi_\lambda)$ from the exact scaling formula (11), evaluated by radial quadrature for $d=1,\dots,4$, with the bound (12) $c_1\lambda^2\|\nabla\psi\|^2+c_2M_F\lambda^4\|\Delta\psi\|^2$ (dashed) for $d=1$: $E\to0$ as $\lambda\downarrow0$, so $I_d(m)=0$ and no minimizer exists (Theorem 1, which holds for every $d$). (c) The ratio of $\mathrm dE(\psi_\lambda)/\mathrm d\log\lambda$, computed from (16), to its lower bound $2c_1\lambda^2\|\nabla\psi\|^2$ of (17): it stays at least 1, so the energy increases strictly (Theorem 2). One radial profile is shown; the theorems cover all nonzero $\psi\in H^2$.

## Scope and limitations

- Variational statements only: they do not exclude stationary saddle points and are not a scattering theorem (Remark 4).
- For $d>4$ the dilation argument does not establish monotonicity or absence of local minimizers (Remark 3).
- Additional focusing terms, confinement or boundaries are not covered.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2701.00003-positive-curvature-nonattainment/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

