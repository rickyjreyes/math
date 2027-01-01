# Figures for aiXiv:2612.13265

**High-Regularity L∞ Bound for the Corrected Regularized Curvature Operator** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2612.13265> (version 3 read on 2027-01-01; PDF SHA-256 `769dcd1022bf9bc7…`)
- Source used: [`rickyjreyes/math` @ `35a12ab8290c` : `papers/high-regularity-bounded-curvature-e69/main.tex`](https://github.com/rickyjreyes/math/blob/35a12ab8290c88ead5e1b5903bee79e8f671ba4a/papers/high-regularity-bounded-curvature-e69/main.tex); comparison with the published file: published PDF text identical to the local canonical PDF.
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

For $\varepsilon>0$, $\alpha\in\mathbb R$ and $\psi\in H^s(\mathbb R^n;\mathbb C)$ with $s>n/2+2$, the corrected regularized curvature $\Theta_\varepsilon[\psi]=-\Delta\psi\,\bar\psi/(|\psi|^2+\varepsilon^2e^{-2\alpha|\psi|^2})$ is essentially bounded, with $\|\Theta_\varepsilon[\psi]\|_\infty\le C_{n,s}M_{\varepsilon,\alpha}\|\psi\|_{H^s}$, $M_{\varepsilon,\alpha}=\max\{1,e^{2\alpha_+}/\varepsilon^2\}$, in every dimension; the regularized reciprocal is bounded globally, including at zeros of $\psi$.

## Assumptions and domain

- $n\ge1$, $\varepsilon>0$ fixed, $\alpha\in\mathbb R$, $s>n/2+2$, $\psi\in H^s(\mathbb R^n;\mathbb C)$; unitary Fourier transform.
- Figures: F1 uses $\varepsilon=0.3$ and a parameter grid; F2 uses the illustrative field $(x-\frac12)e^{-x^2/2}$, $\alpha=0$.

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2612.13265-F1](figures/fig1-regularized-reciprocal.svg) | Bound (10) with M_{ε,α} of (3); Remark 4 | analytical, finite-check | passed |
| [2612.13265-F2](figures/fig2-nodal-example-fixed-epsilon.svg) | Theorem 1 (n = 1) through the proof chain (8)-(10); Remark 3 (fixed regularization) | analytical, illustrative | passed |

### 2612.13265-F1: The regularized reciprocal is bounded by M_{ε,α}; the older complex denominator can vanish

![The regularized reciprocal is bounded by M_{ε,α}; the older complex denominator can vanish](figures/fig1-regularized-reciprocal.png)

Files: [`fig1-regularized-reciprocal.svg`](figures/fig1-regularized-reciprocal.svg) · [`fig1-regularized-reciprocal.pdf`](figures/fig1-regularized-reciprocal.pdf) · [`fig1-regularized-reciprocal.png`](figures/fig1-regularized-reciprocal.png)

- **Statement depicted:** Bound (10) with M_{ε,α} of (3); Remark 4
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Finite check: exhaustive computation on small instances; not a proof
- **Parameters:** `eps_values = [0.3, 1.0]`, `alpha_values = [-1.0, 0.0, 1.0]`, `grid_eps = [0.02, 3]`, `grid_alpha = [-3, 3]`, `remark4 = {'eps': 0.3, 'alpha': 1.0}`
- **Automated checks:**
  - PASS: sup|R_ε| ≤ M_{ε,α} on a 60 × 61 grid (ε ∈ [0.02, 3], α ∈ [−3, 3]) (max ratio 0.6796)
  - PASS: older denominator has a real zero t* = ε e^{−α t*²} (t* = 0.277730)
  - PASS: corrected denominator D_ε stays positive on the sampled ray (min 0.0900)
  - PASS: R_ε(0) = 0 ()

**Caption.** (a) $|R_\varepsilon(z)|=|z|/(|z|^2+\varepsilon^2e^{-2\alpha|z|^2})$ as a function of $|z|$ for $\varepsilon=0.3$ and $\alpha\in\{-1,0,1\}$, with the bound $M_{\varepsilon,\alpha}=\max\{1,e^{2\alpha_+}/\varepsilon^2\}$ of (3) (dashed, same colour). $R_\varepsilon(0)=0$, so zeros of $\psi$ produce no singularity, and $|R_\varepsilon(z)|\sim1/|z|$ for large $|z|$. (b) Ratio $\sup_z|R_\varepsilon(z)|/M_{\varepsilon,\alpha}$ on a $(\varepsilon,\alpha)$ grid, computed by dense sampling in $|z|$: it never exceeds 1, as (10) states; the bound is not sharp. (c) Remark 4: along the negative real axis $\psi=-t$, the older complex denominator $\psi+\varepsilon e^{-\alpha|\psi|^2}$ vanishes at $t_*$ with $t_*=\varepsilon e^{-\alpha t_*^2}$ (here $\varepsilon=0.3$, $\alpha=1$), whereas $D_\varepsilon=|\psi|^2+\varepsilon^2e^{-2\alpha|\psi|^2}$ stays positive.

### 2612.13265-F2: Bounded for each fixed ε, but not uniformly as ε → 0: a one-dimensional nodal example

![Bounded for each fixed ε, but not uniformly as ε → 0: a one-dimensional nodal example](figures/fig2-nodal-example-fixed-epsilon.png)

Files: [`fig2-nodal-example-fixed-epsilon.svg`](figures/fig2-nodal-example-fixed-epsilon.svg) · [`fig2-nodal-example-fixed-epsilon.pdf`](figures/fig2-nodal-example-fixed-epsilon.pdf) · [`fig2-nodal-example-fixed-epsilon.png`](figures/fig2-nodal-example-fixed-epsilon.png)

- **Statement depicted:** Theorem 1 (n = 1) through the proof chain (8)-(10); Remark 3 (fixed regularization)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `n = 1`, `psi = (x - 0.5) exp(-x^2/2)`, `alpha = 0.0`, `eps_values = [0.3, 0.1, 0.03]`
- **Automated checks:**
  - PASS: sympy: closed form of ψ'' is correct ()
  - PASS: ‖Θ_ε‖∞ ≤ ‖ψ''‖∞ M_{ε,α} for all 60 sampled ε ()
  - PASS: observed small-ε slope of ‖Θ_ε‖∞ is −1 (no uniform bound) (slope -0.9913)

**Caption.** Illustrative field $\psi(x)=(x-\tfrac12)e^{-x^2/2}\in H^s(\mathbb R)$ for every $s$, with a node at $x=\tfrac12$, and $\alpha=0$. (a) The unregularized quotient $-\psi''/\psi$ is singular at the node; $\Theta_\varepsilon[\psi]=-\psi''\,R_\varepsilon(\psi)$ is bounded for each fixed $\varepsilon>0$ (Theorem 1). (b) $\|\Theta_\varepsilon[\psi]\|_\infty$ against $\varepsilon$, with the intermediate bound $\|\psi''\|_\infty M_{\varepsilon,\alpha}$ from (8)-(10) of the proof (dashed), which holds for every $\varepsilon$; the Sobolev constant $C_{n,s}$ is not evaluated. The supremum grows like $\varepsilon^{-1}$ for this field (dotted reference), so there is no estimate uniform as $\varepsilon\downarrow0$ (Remark 3). All quantities are evaluated from closed forms on a fine grid.

## Scope and limitations

- The bound is for fixed $\varepsilon$ and gives no uniform estimate as $\varepsilon\downarrow0$; it does not establish existence, uniqueness or stability of any flow involving $\Theta_\varepsilon$ (Remark 3).
- It applies to the modulus-squared regularizer only; the older complex denominator can vanish (Remark 4).
- F2's $\varepsilon^{-1}$ growth is a property of the chosen field.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2612.13265-regularized-curvature-linf/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

