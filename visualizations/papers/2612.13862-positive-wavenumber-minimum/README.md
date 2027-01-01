# Figures for aiXiv:2612.13862

**An Exact Positive-Wavenumber Minimum in a Higher-Derivative Dispersion Relation** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2612.13862> (version 1 read on 2027-01-01; PDF SHA-256 `399d82593568dfcb…`, source SHA-256 `91b3bb02f3b2bcd7…`)
- Source used: [`rickyjreyes/math` @ `35a12ab8290c` : `papers/exact-positive-wavenumber-minimum/main.tex`](https://github.com/rickyjreyes/math/blob/35a12ab8290c88ead5e1b5903bee79e8f671ba4a/papers/exact-positive-wavenumber-minimum/main.tex); comparison with the published file: identical.
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

For the quadratic dispersion relation $Kz^2-(1+aq)z+m^2+q+(K+G+T)q^2=0$ ($q=|k|^2$, $z=\omega^2$, $a=2K+G$), an exact criterion (4) under the baseline hypotheses (3) for the lower real branch to attain its unique minimum at nonzero wavenumber: strict convexity in $q$ on the real-pole interval, the explicit minimiser $q_*$ (7) and minimum $z_{\min}$ (14), positivity of both roots, and necessity of (4).

## Assumptions and domain

- (3): $K>0$, $T>0$, $0<4Km^2<1$, $B=4KT-G^2>0$; (4): $G(1-s)/(2K)>s$, $s=\sqrt{1-4Km^2}$.
- Figures: $K=T=1$, $G=1.5$, $m^2=0.24$ (F1, illustrative); $K=T=1$ parameter plane (F2).

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2612.13862-F1](figures/fig1-branches-and-minimum.svg) | Theorem 1 (5)-(8); Corollary 1 (14); Remarks 1-2 | analytical, illustrative | passed |
| [2612.13862-F2](figures/fig2-criterion-phase-diagram.svg) | Corollary 2 (criterion (4) is necessary and sufficient under (3)); q* of (7) | analytical, finite-check | passed |

### 2612.13862-F1: Squared-frequency branches, the real-pole interval and the positive-wavenumber minimum

![Squared-frequency branches, the real-pole interval and the positive-wavenumber minimum](figures/fig1-branches-and-minimum.png)

Files: [`fig1-branches-and-minimum.svg`](figures/fig1-branches-and-minimum.svg) · [`fig1-branches-and-minimum.pdf`](figures/fig1-branches-and-minimum.pdf) · [`fig1-branches-and-minimum.png`](figures/fig1-branches-and-minimum.png) · interactive: [`interactive/dispersion-explorer.html`](interactive/dispersion-explorer.html)

- **Statement depicted:** Theorem 1 (5)-(8); Corollary 1 (14); Remarks 1-2
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `K = 1.0`, `T = 1.0`, `G = 1.5`, `m2 = 0.24`, `a = 3.5`, `B = 1.75`, `s = 0.2000000000000001`, `qcoll = 1.7275169263844465`, `qstar = 0.04298246578428522`, `zmin = 0.37167921728285613`
- **Automated checks:**
  - PASS: q* of (7) equals brute-force argmin of z₋ on [0, q_coll] (q* = 0.04298247, numeric 0.04298235)
  - PASS: z_min of (14) equals min z₋ (z_min = 0.3716792173)
  - PASS: 0 < q* < G/B < q_coll (7) ()
  - PASS: z₋'' matches (8) (finite differences) (max rel err 1.2e-06)
  - PASS: both roots strictly positive on [0, q_coll] (13) (min z₋ = 0.3717)
  - PASS: Vieta product identity (13) (max dev 3.6e-15)
  - PASS: interactive page loads without script errors or network requests ()
  - PASS: interactive page reproduces q_coll, q*, z_min and the (3)/(4) classification of the Python build (40 parameter sets) (max deviation 1.8e-09)

**Caption.** Illustrative parameters $K=T=1$, $G=1.5$, $m^2=0.24$, which satisfy (3) ($4Km^2=0.96$, $B=4KT-G^2=1.75>0$) and (4) ($G(1-s)/(2K)=0.6>s=0.2$). (a) Branches $z_\pm(q)$ of (5): real on $0\le q\le q_{\rm coll}$ (6), where they collide; for $q>q_{\rm coll}$ the roots are non-real (shaded; real parts dotted), the regime Remark 2 warns about. $z_-$ is strictly convex on the interval (8) with its unique minimum at $q_*$ of (7), strictly between $0$ and $G/B$, with value $z_{\min}$ of (14); both roots are positive throughout (13). (b) $\omega_-=\sqrt{z_-}$ on the signed axis $k$: minima at $\pm k_*=\pm\sqrt{q_*}$, and $k=0$ is a stationary point but not the minimiser (Remark 1). The theorem identifies a frequency minimum only; it does not remove ghost or high-wavenumber instabilities (Remark 2).

### 2612.13862-F2: Sharp criterion for an interior minimum: formula versus brute-force minimisation

![Sharp criterion for an interior minimum: formula versus brute-force minimisation](figures/fig2-criterion-phase-diagram.png)

Files: [`fig2-criterion-phase-diagram.svg`](figures/fig2-criterion-phase-diagram.svg) · [`fig2-criterion-phase-diagram.pdf`](figures/fig2-criterion-phase-diagram.pdf) · [`fig2-criterion-phase-diagram.png`](figures/fig2-criterion-phase-diagram.png)

- **Statement depicted:** Corollary 2 (criterion (4) is necessary and sufficient under (3)); q* of (7)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Finite check: exhaustive computation on small instances; not a proof
- **Parameters:** `K = 1.0`, `T = 1.0`, `G_range = [-1.98, 1.98]`, `fourKm2_range = [0.005, 0.995]`, `grid = 199 x 199`, `q_samples = 4001`
- **Automated checks:**
  - PASS: brute-force classification agrees with (4) off the boundary band (39568/39568 grid points)
  - PASS: numerical minimiser agrees with q* of (7) (max |Δq|/q_coll = 1.4e-08)
  - PASS: (4) implies G > 0 on the grid ()

**Caption.** Parameter plane $(G,4Km^2)$ for $K=T=1$ within the baseline region (3) ($|G|<2\sqrt{KT}$, $0<4Km^2<1$). Colour: $q_*/q_{\rm coll}$ from (7) where the finite-scale condition (4) holds; white: (4) fails and the minimum of $z_-$ is at $q=0$ (Corollary 2). The black curve is the boundary $G(1-s)=2Ks$, $s=\sqrt{1-4Km^2}$. Brute-force minimisation of $z_-$ on 4001 points of $[0,q_{\rm coll}]$, refined by bounded scalar minimisation, at each of the $199^2$ grid points reproduces the classification everywhere outside a thin band around the boundary, and the minimiser agrees with (7). The example of Figure F1 is marked.

## Scope and limitations

- An oscillatory-frequency minimum does not eliminate higher-derivative ghosts, establish a healthy Hamiltonian, or prove nonlinear stability; beyond $q_{\rm coll}$ the roots are non-real (Remark 2).
- The selected scale depends on $K,T,G,m^2$ and is not calibrated by the algebra alone.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2612.13862-positive-wavenumber-minimum/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

