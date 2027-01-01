# Figures for aiXiv:2612.13256

**The Complex Swift–Hohenberg Equation on a Flat Torus: A Variational Exposition and Lean 4 Verification** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2612.13256> (version 4 read on 2027-01-01; PDF SHA-256 `738cd03ca22904a0…`)
- Source used: [`rickyjreyes/math` @ `35a12ab8290c` : `papers/band-pass-amplitude-negative-gradient-flow/main.tex`](https://github.com/rickyjreyes/math/blob/35a12ab8290c88ead5e1b5903bee79e8f671ba4a/papers/band-pass-amplitude-negative-gradient-flow/main.tex); comparison with the published file: published PDF text identical to the local canonical PDF.
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

An exposition, with explicit real versus Wirtinger normalisation and explicit Sobolev hypotheses, of the classical Lyapunov structure of the complex Swift–Hohenberg equation $\partial_tA=(r-a\Delta-b\Delta^2)A-\beta|A|^2A$ on $\mathbb{T}^d_L$, $1\le d\le3$: $\partial_tA=-\delta E/\delta\bar A$ and $\frac{d}{dt}E[A(t)]=-2\|\partial_tA\|_2^2$ (Theorem 1), the centred form with an exact energy equality, the dispersion relation $\lambda(k)=\mu-b(|k|^2-k_\star^2)^2$ with its torus-lattice qualifications, and the energy floor $-|\Omega|\mu_+^2/(2\beta)$ (Corollary 1). The manuscript states that these identities are known; its contribution is the normalisation, the lattice qualifications and a Lean 4 formalisation with a declaration-level map.

## Assumptions and domain

- Theorem 1: arbitrary real $r,a,b,\beta$; $A\in C^1([0,T];H^2)\cap C([0,T];H^4)$ solving (4) in $L^2$.
- Centred identities: $b\ne0$. Positive preferred shell: $a,b>0$. Energy floor: $b,\beta>0$.
- Shell non-invariance: $\beta\ne0$, a nonzero lattice mode, and existence of a regular solution.
- Figures use the manuscript's example $a=4$, $b=1$ (and $L=2\pi$ where stated) with illustrative $r=-2.5$, $\beta=1$.

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2612.13256-F1](figures/fig1-dispersion-and-lattice.svg) | Section 5: λ(k) = r + a\|k\|² − b\|k\|⁴ = μ − b(\|k\|² − k⋆²)², growing band (23), lattice maximiser and the shell with no lattice mode (d = 1, L = 2π, a = 4, b = 1) | analytical, illustrative | passed |
| [2612.13256-F2](figures/fig2-energy-dissipation.svg) | Theorem 1, identities (7)–(8); Corollary 1, bound (24) | numerical, analytical | passed |
| [2612.13256-F3](figures/fig3-shell-non-invariance.svg) | Section 5, nonlinear non-invariance of a finite shell (A₀ = e^{ik_n·x} + e^{−ik_n·x}); Lean: coef_rhs_two_mode, shell_not_invariant | analytical, numerical | passed |
| [2612.13256-F4](figures/fig4-lean-declaration-map.svg) | Section 7 declaration map (namespace ReyesMath.BandPass, MathProofs/BandPassFlow.lean) | formalized | passed |

### 2612.13256-F1: Continuum dispersion relation versus admissible torus modes

![Continuum dispersion relation versus admissible torus modes](figures/fig1-dispersion-and-lattice.png)

Files: [`fig1-dispersion-and-lattice.svg`](figures/fig1-dispersion-and-lattice.svg) · [`fig1-dispersion-and-lattice.pdf`](figures/fig1-dispersion-and-lattice.pdf) · [`fig1-dispersion-and-lattice.png`](figures/fig1-dispersion-and-lattice.png)

- **Statement depicted:** Section 5: λ(k) = r + a|k|² − b|k|⁴ = μ − b(|k|² − k⋆²)², growing band (23), lattice maximiser and the shell with no lattice mode (d = 1, L = 2π, a = 4, b = 1)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `a = 4.0`, `b = 1.0`, `r = -2.5`, `mu = 1.5`, `kstar2 = 2.0`, `L_example = 2*pi`, `beta = 1.0`
- **Automated checks:**
  - PASS: λ(k) = μ − b(k² − k⋆²)² (completion of the square, eq. 22) ()
  - PASS: no integer n with n² = 2 (shell missed on L = 2π) ()
  - PASS: fastest lattice mode on L=2π is n=±1 with λ=0.5 ()
  - PASS: max_n λ(k_n) ≤ μ for every sampled L ()
  - PASS: max_n λ(k_n) = μ at L = 2πm/k⋆ ()

**Caption.** (a) Linear growth rate $\lambda(k)=r+ak^2-bk^4=\mu-b(k^2-k_\star^2)^2$ for the manuscript's example $d=1$, $a=4$, $b=1$ (so $k_\star^2=a/(2b)=2$), with the illustrative value $r=-2.5$ ($\mu=r+a^2/(4b)=1.5$). The continuum maximum $\mu$ is attained on the shell $|k|=k_\star=\sqrt2$, and modes grow in the band $|k^2-k_\star^2|<\sqrt{\mu/b}$ (shaded). Markers are the admissible modes $k_n=2\pi n/L$: on $L=2\pi$ ($k_n=n$) no mode lies on the shell, and the fastest lattice mode $n=\pm1$ grows at $\lambda(1)=0.5<\mu$. (b) Fastest available lattice growth rate $\max_n\lambda(k_n)$ as a function of the period $L$. It equals $\mu$ exactly when some $k_n$ lies on the shell, i.e. $L\in 2\pi\mathbb{N}/\sqrt2$, and is otherwise strictly smaller; a maximising lattice mode always exists because $\lambda(k_n)\to-\infty$.

### 2612.13256-F2: Energy descent, dissipation balance and the energy floor (numerical illustration)

![Energy descent, dissipation balance and the energy floor (numerical illustration)](figures/fig2-energy-dissipation.png)

Files: [`fig2-energy-dissipation.svg`](figures/fig2-energy-dissipation.svg) · [`fig2-energy-dissipation.pdf`](figures/fig2-energy-dissipation.pdf) · [`fig2-energy-dissipation.png`](figures/fig2-energy-dissipation.png)

- **Statement depicted:** Theorem 1, identities (7)–(8); Corollary 1, bound (24)
- **Evidence class:** Numerical: computation illustrating a stated result; not part of any proof; Analytical: exact formula or identity stated in the manuscript
- **Parameters:** `d = 1`, `L = 16*pi`, `N = 256`, `r = -2.5`, `a = 4.0`, `b = 1.0`, `beta = 1.0`, `dt = 0.005`, `T = 40`, `scheme = Fourier pseudo-spectral ETDRK4`, `seed = 20270101`, `initial_datum = complex Gaussian noise, amplitude 0.05, Fourier indices |n| <= 16 (|k| <= 2)`
- **Automated checks:**
  - PASS: E(t) non-increasing along the computed trajectory (max increment -6.52e-07)
  - PASS: E(t) ≥ −|Ω|μ₊²/(2β) (Corollary 1) (min E = -55.650 ≥ -56.549)
  - PASS: integrated balance (8) defect < 1e-5 (relative) (max defect 1.40e-06)
  - PASS: pointwise dE/dt = −2||∂tA||² (finite-difference, interior) (max relative deviation 1.79e-05)

**Caption.** Pseudo-spectral ETDRK4 solution of $\partial_tA=(r-a\Delta-b\Delta^2)A-\beta|A|^2A$ on $\mathbb{T}^1_L$, $L=16\pi$, with $a=4$, $b=1$, $r=-2.5$, $\beta=1$ and a band-limited random initial datum (seed fixed). (a) Space–time plot of $|A|$. (b) Energy $E[A(t)]$ decreases monotonically and stays above the floor $-|\Omega|\mu_+^2/(2\beta)$ of Corollary 1. (c) Relative defect of the integrated balance (8), $|E(t)+2\int_0^t\|\partial_sA\|_2^2ds-E(0)|/\max|E|$, which measures discretisation error only (time step $5\times10^{-3}$). The manuscript proves (7)–(8) for solutions with the stated regularity and does not assert global well-posedness or convergence; the computation illustrates the identity and is not part of its proof.

### 2612.13256-F3: A finite lattice shell is not invariant: generation of the mode 3n

![A finite lattice shell is not invariant: generation of the mode 3n](figures/fig3-shell-non-invariance.png)

Files: [`fig3-shell-non-invariance.svg`](figures/fig3-shell-non-invariance.svg) · [`fig3-shell-non-invariance.pdf`](figures/fig3-shell-non-invariance.pdf) · [`fig3-shell-non-invariance.png`](figures/fig3-shell-non-invariance.png)

- **Statement depicted:** Section 5, nonlinear non-invariance of a finite shell (A₀ = e^{ik_n·x} + e^{−ik_n·x}); Lean: coef_rhs_two_mode, shell_not_invariant
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Numerical: computation illustrating a stated result; not part of any proof
- **Parameters:** `d = 1`, `L = 2*pi`, `N = 64`, `n = 1`, `r = -2.5`, `a = 4.0`, `b = 1.0`, `beta = 1.0`, `dt = 0.0001`
- **Automated checks:**
  - PASS: RHS coefficient at 3n equals −β exactly (-1.000e+00-1.091e-15j)
  - PASS: numerical initial slope of Â₃ ≈ −β (cubic fit, t ≤ 1e-3) (slope -1.00000-1.2e-15i)

**Caption.** Datum $A_0=e^{ix}+e^{-ix}$ on $\mathbb{T}^1_{2\pi}$ (shell $|n|=1$), $a=4$, $b=1$, $r=-2.5$, $\beta=1$. (a) The Fourier coefficient $\hat A_3(t)$ starts at zero with right derivative equal to the coefficient $-\beta$ of $-\beta|A_0|^2A_0=-\beta(e^{3ix}+3e^{ix}+3e^{-ix}+e^{-3ix})$ at $3n$ (dashed line: $-\beta t$, the exact first-order term). Since $|k_{3n}|^2=9|k_n|^2$, the solution leaves the shell. (b) Coefficient moduli $|\hat A_m|$ at $t=0$, $0.2$ and $1$: the modes $\pm3$, then $\pm5,\dots$ are populated. The manuscript proves non-invariance of the shell as a subspace from the initial derivative, conditional on existence of a regular solution; panel (a)'s dashed line is that analytical statement, the curves are numerical.

### 2612.13256-F4: Correspondence between manuscript statements and Lean 4 declarations

![Correspondence between manuscript statements and Lean 4 declarations](figures/fig4-lean-declaration-map.png)

Files: [`fig4-lean-declaration-map.svg`](figures/fig4-lean-declaration-map.svg) · [`fig4-lean-declaration-map.pdf`](figures/fig4-lean-declaration-map.pdf) · [`fig4-lean-declaration-map.png`](figures/fig4-lean-declaration-map.png)

- **Statement depicted:** Section 7 declaration map (namespace ReyesMath.BandPass, MathProofs/BandPassFlow.lean)
- **Evidence class:** Formalized: structure of Lean 4 declarations cited by the manuscript
- **Parameters:** `lean_file = lean/MathProofs/BandPassFlow.lean`, `repo_revision = 35a12ab8290c`, `certified_revision_cited = a9a5c32f86c6`
- **Automated checks:**
  - PASS: all 24 declarations named in Section 7 exist in BandPassFlow.lean (24/24 found)
  - PASS: reference edges extracted from Lean bodies (18 edges)

**Caption.** Lean 4 declarations (namespace \texttt{ReyesMath.BandPass}, module \texttt{MathProofs/BandPassFlow.lean}) listed in Section 7 of the manuscript, grouped under the statements they correspond to. Arrows mean that the body of the target declaration refers to the source declaration, extracted from the Lean source at the pinned revision; grey arrows cross groups. The map records correspondence and internal use only. Kernel checking of these declarations is the manuscript's cited historical build at revision a9a5c32; it was not rerun here. Verification covers the stated mathematical identities under their hypotheses, not novelty, physical derivation or existence of global solutions (\texttt{finite\_dissipation} is conditional on a global regular solution).

## Scope and limitations

- The manuscript does not assert global well-posedness, convergence to a steady state, or derivation of the amplitude equation from a more fundamental model; neither do the figures.
- F2 and F3 are numerical illustrations of proved identities; discretisation error is reported, and the simulations are not evidence for any unproved claim.
- The published aiXiv record 2612.13260 is a companion that overlaps this paper almost entirely (see the repository's RELATIONSHIP.md); its figures are complementary, not independent evidence.

## Formal verification status

Section 7 cites Lean 4.23.0 / Mathlib v4.23.0 builds at revision a9a5c32 for the modules `MathProofs/BandPassFlow.lean` and `MathProofs/TorusFourier.lean`. F4 checks that every declaration named in Section 7 exists in the source at the pinned revision and extracts references between them; it does not rerun the kernel. Lean verification concerns the mathematical statements only and implies no physical validation.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2612.13256-complex-swift-hohenberg-torus/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

