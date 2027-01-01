# Figures for aiXiv:2612.13233

**Orbital Stability of the Complete Minimizing Set for a Fourth-Order Cubic–Quintic Schrödinger Equation** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2612.13233> (version 1 read on 2027-01-01; PDF SHA-256 `b4b0a7d9860d3da9…`, source SHA-256 `e5abf2bccac70455…`)
- Source used: [`rickyjreyes/math` @ `35a12ab8290c` : `papers/orbital-stability-fourth-order-cubic-quintic/main.tex`](https://github.com/rickyjreyes/math/blob/35a12ab8290c88ead5e1b5903bee79e8f671ba4a/papers/orbital-stability-fourth-order-cubic-quintic/main.tex); comparison with the published file: identical apart from two added PDF-metadata lines (\hypersetup).
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

For the Hamiltonian flow $i\partial_t u=(\Delta+k^2)^2u-\beta|u|^2u+\gamma|u|^4u$ on $\mathbb{R}^2$ with $\beta,\gamma,k>0$, the full mass-constrained minimizing set $G_m$ is orbitally stable in $H^2$ for $0<m\le m_B=3\beta/(\gamma\sigma)$, $\sigma=\sqrt{k^4+3\beta^2/(32\gamma)}$ (Theorem 1). The proof establishes $-C_0m\le I(m)<0$ (Lemmas 2–3), strict binding through a strictly decreasing specific energy (Lemmas 4–6, Proposition 7), compactness of minimizing sequences modulo translations (Proposition 8) and global well-posedness with conservation (Proposition 10), then applies the Cazenave–Lions argument.

## Assumptions and domain

- Spatial domain $\mathbb{R}^2$; phase space $X=H^2(\mathbb{R}^2;\mathbb{C})$.
- Coefficients $\beta,\gamma,k>0$; mass range $0<m\le m_B$.
- Perturbations need not preserve mass exactly (Theorem 1(iv)).
- The figures use $\beta=\gamma=k=1$ where a numerical value is needed; these values are illustrative.

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2612.13233-F1](figures/fig1-coercivity-and-symbol.svg) | Lemma 2 (coercivity at fixed mass); definition of T(u) = \|\|(Δ+k²)u\|\|² | analytical, illustrative | passed |
| [2612.13233-F2](figures/fig2-energy-bracket.svg) | Lemma 3 (strict negativity, −C0 m ≤ I(m) < 0) with the explicit Gaussian trial family | analytical, numerical | passed |
| [2612.13233-F3](figures/fig3-mass-range-and-binding-factor.svg) | Definition of m_B; Lemma 6 (strictly decreasing specific energy), inequality (4) | analytical, illustrative | passed |
| [2612.13233-F4](figures/fig4-proof-architecture.svg) | Lemmas 2–6, Propositions 7, 8, 10, Theorem 1; Section 7 extensions | analytical | passed |

### 2612.13233-F1: Pointwise coercivity of the cubic–quintic density and the fourth-order symbol

![Pointwise coercivity of the cubic–quintic density and the fourth-order symbol](figures/fig1-coercivity-and-symbol.png)

Files: [`fig1-coercivity-and-symbol.svg`](figures/fig1-coercivity-and-symbol.svg) · [`fig1-coercivity-and-symbol.pdf`](figures/fig1-coercivity-and-symbol.pdf) · [`fig1-coercivity-and-symbol.png`](figures/fig1-coercivity-and-symbol.png)

- **Statement depicted:** Lemma 2 (coercivity at fixed mass); definition of T(u) = ||(Δ+k²)u||²
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `beta = 1.0`, `gamma = 1.0`, `k = 1.0`
- **Automated checks:**
  - PASS: square-completion identity (Lemma 2) on r∈[0,10] (max |gap−identity| = 1.14e-13)
  - PASS: minorant g(r) ≥ −C0 r on r∈[0,10] (min gap = 0.00e+00)

**Caption.** (a) Pointwise potential density $g(r)=-\frac{\beta}{2}r^2+\frac{\gamma}{3}r^3$, $r=|u|^2$, and the linear minorant $-C_0 r$ with $C_0=3\beta^2/(16\gamma)$ from Lemma 2. The gap $g(r)+C_0r=\frac{\gamma}{3}r\,(r-\frac{3\beta}{4\gamma})^2$ is nonnegative and vanishes only at $r=0$ and $r=3\beta/(4\gamma)$; integrating gives $H(u)\ge T(u)-C_0M(u)$. (b) Fourier symbol $(|\xi|^2-k^2)^2$ of $T$, compared with the symbol $|\xi|^4$ of $D$; $T$ vanishes on the shell $|\xi|=k$, which is why negative energy is reachable at every mass (Lemma 3). Coefficients $\beta=\gamma=k=1$ are illustrative; the identities hold for all $\beta,\gamma,k>0$.

### 2612.13233-F2: Rigorous two-sided bounds on the constrained infimum I(m)

![Rigorous two-sided bounds on the constrained infimum I(m)](figures/fig2-energy-bracket.png)

Files: [`fig2-energy-bracket.svg`](figures/fig2-energy-bracket.svg) · [`fig2-energy-bracket.pdf`](figures/fig2-energy-bracket.pdf) · [`fig2-energy-bracket.png`](figures/fig2-energy-bracket.png)

- **Statement depicted:** Lemma 3 (strict negativity, −C0 m ≤ I(m) < 0) with the explicit Gaussian trial family
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Numerical: computation illustrating a stated result; not part of any proof
- **Parameters:** `beta = 1.0`, `gamma = 1.0`, `k = 1.0`, `m_B = 2.868549`, `C0 = 0.1875`
- **Automated checks:**
  - PASS: Lemma 3 Gaussian energy formula vs FFT quadrature (3 parameter sets) (max relative deviation 8.39e-16)
  - PASS: c2 < 0 at the optimised aspect ratio (Lemma 3 condition a/b > 8πk²/(βm)) (a/b = 35.056 > 17.523)
  - PASS: minimum of c2/R²+c4/R⁴ equals −c2²/(4c4) at R²=−2c4/c2 (grid min -1.266971e-06 vs -1.266991e-06)
  - PASS: upper bound strictly negative and above the floor on (0, m_B] (max upper bound on [0.05,m_B] = -6.527e-14)

**Caption.** (a) Energy $H(u_R)=c_2/R^2+c_4/R^4$ of the anisotropic modulated Gaussian trial state of Lemma 3 at mass $m=m_B/2$, with the aspect ratio $a/b$ chosen to minimise the trial energy; the minimum $-c_2^2/(4c_4)<0$ is attained at $R^2=-2c_4/c_2$. The dashed line is the coercivity floor $-C_0m$ (Lemma 2). (b) For $0<m\le m_B$, $|I(m)|$ lies in the shaded band between the best Gaussian trial value and $C_0m$ (log–log axes). The band is a rigorous enclosure because every admissible trial state gives an upper bound on $I(m)$ and Lemma 2 gives the lower bound. It is wide: the Gaussian family certifies negativity, which is all Lemma 3 asserts, and is not an estimate of $I(m)$, which is not computed. $\beta=\gamma=k=1$ (illustrative), $m_B\approx 2.8685$. The trial-energy formula was checked against FFT quadrature (relative error $<10^{-6}$).

### 2612.13233-F3: Admissible mass range m ≤ m_B and the strict-decrease factor of Lemma 6

![Admissible mass range m ≤ m_B and the strict-decrease factor of Lemma 6](figures/fig3-mass-range-and-binding-factor.png)

Files: [`fig3-mass-range-and-binding-factor.svg`](figures/fig3-mass-range-and-binding-factor.svg) · [`fig3-mass-range-and-binding-factor.pdf`](figures/fig3-mass-range-and-binding-factor.pdf) · [`fig3-mass-range-and-binding-factor.png`](figures/fig3-mass-range-and-binding-factor.png)

- **Statement depicted:** Definition of m_B; Lemma 6 (strictly decreasing specific energy), inequality (4)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `beta = 1.0`, `gamma = 1.0`, `k_range = [0, 2.5]`
- **Automated checks:**
  - PASS: Φ−1 > 0 on the whole domain of inequality (4) (min Φ−1 on grid = 4.22e-07)

**Caption.** (a) Threshold $m_B=3\beta/\big(\gamma\sqrt{k^4+3\beta^2/(32\gamma)}\big)$ as a function of the preferred wavenumber $k$, for three ratios $\beta^2/\gamma$. Theorem 1 applies below each curve. The region above a curve is not covered by the theorem; nothing is asserted there (in particular, no instability). (b) The factor $\Phi(a,b)=1+\frac{b-a}{a}\big(1-\frac{a+b}{2m_B}\big)$ in $e(b)\le\Phi(a,b)\,e(a)$, inequality (4), on its domain $0<a<b$, $a+b<2m_B$ (shown for $\beta=\gamma=k=1$). Since $e(a)<0$ and $\Phi>1$, the specific energy $e=I/a$ strictly decreases on $(0,m_B]$, which yields strict binding (Proposition 7). Colour shows $\Phi-1$ on a logarithmic scale.

### 2612.13233-F4: Logical architecture of the proof of Theorem 1

![Logical architecture of the proof of Theorem 1](figures/fig4-proof-architecture.png)

Files: [`fig4-proof-architecture.svg`](figures/fig4-proof-architecture.svg) · [`fig4-proof-architecture.pdf`](figures/fig4-proof-architecture.pdf) · [`fig4-proof-architecture.png`](figures/fig4-proof-architecture.png)

- **Statement depicted:** Lemmas 2–6, Propositions 7, 8, 10, Theorem 1; Section 7 extensions
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript
- **Parameters:** none
- **Automated checks:**
  - PASS: every drawn arrow between manuscript statements is a direct citation in the LaTeX source (11 arrows)
  - PASS: every direct citation is drawn or implied by a chain of arrows (15 direct citations)
  - PASS: classical inputs appear in the cited proofs (Brezis-Lieb, Gagliardo-Nirenberg in Prop. 8; Cazenave-Lions for the final step of Thm 1(iv), Section 8) ()
  - PASS: Section 7 (GC01) exists as a separate section after the proof of Theorem 1 ()

**Caption.** Dependency structure of the proof of Theorem 1 as written in the manuscript. Arrows run from a result to the results whose proofs cite it directly (by reference or through an equation it introduces); a direct citation already implied by a chain of arrows is not drawn again. The arrows were checked against the LaTeX source. Grey boxes are classical inputs cited by the manuscript. The dashed box collects the Section 7 (GC01) extensions, which are separate analytical statements: the manuscript records their Lean candidates as pending kernel verification, and they are not part of Theorem 1. The stability conclusion concerns the entire minimizing set $G_m$; it asserts no uniqueness, attraction or spectral nondegeneracy.

## Scope and limitations

- Stability is Lyapunov stability of the set $G_m$: no uniqueness, attraction, asymptotic convergence or spectral nondegeneracy is asserted.
- Nothing is asserted for $m>m_B$; grey regions in the figures mark the absence of a claim, not instability.
- Figure F2 encloses $I(m)$ between rigorous bounds; it does not compute $I(m)$ or a minimizer.
- The Section 7 (GC01) statements are separate analytical extensions; the manuscript records their Lean candidates as pending.

## Formal verification status

The published manuscript does not claim a Lean verification of Theorem 1. The repository contains related Lean modules (for example `lean/MathProofs/OrbitalStability.lean`), but no figure here relies on them.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2612.13233-orbital-stability/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

