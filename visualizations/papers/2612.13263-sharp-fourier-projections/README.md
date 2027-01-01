# Figures for aiXiv:2612.13263

**A Lean 4 Formalization of Sharp Fourier Projections on the Flat Torus** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2612.13263> (version 4 read on 2027-01-01; PDF SHA-256 `2f3a8d54041b6aa1…`, source SHA-256 `aaa4a85ed43fb594…`)
- Source used: [`rickyjreyes/math` @ `35a12ab8290c` : `papers/e59-dominant-annulus-projection/main.tex`](https://github.com/rickyjreyes/math/blob/35a12ab8290c88ead5e1b5903bee79e8f671ba4a/papers/e59-dominant-annulus-projection/main.tex); comparison with the published file: identical.
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

A Lean 4/Mathlib formalisation, on the genuine complex $L^2$ space of a flat torus of any positive period, of the classical fact that restriction to a fixed set $S\subseteq\mathbb Z^d$ of Fourier modes is the orthogonal projection onto their closed span (idempotent, self-adjoint, contraction, exact range, Pythagoras, unique best approximation, norm 1 or 0), with the retained energy fraction, the finite unitary-matrix analogue and the criterion that a bounded multiplier is idempotent iff its symbol takes values in $\{0,1\}$. The fixed annulus is one instance. No novelty is claimed for the classical identities.

## Assumptions and domain

- $\mathbb T^d=(\mathbb R/2\pi\mathbb Z)^d$ with normalised measure (Lean: any period $L>0$), $d\ge1$ (Lean also allows $d=0$).
- The mask $S$ (or $k_\star$, $\Delta k$) is fixed, independent of the input (Remark 3).
- Figures use $k_\star=6$, $\Delta k=1$ and an illustrative band-limited random field on $\mathbb T^2$.

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2612.13263-F1](figures/fig1-annulus-convention.svg) | Definition (4) of the dominant annulus; Remark 1 (correct annulus convention) | analytical | passed |
| [2612.13263-F2](figures/fig2-projection-parseval-best-approx.svg) | Theorem 1 (5)-(9); retained energy fraction η (10)-(11) | numerical, illustrative | passed |
| [2612.13263-F3](figures/fig3-sharp-tapered-adaptive.svg) | Remark 2 (Q² = Q iff w ∈ {0, 1}); Remark 3 (adaptive selections); Section 3 finite-matrix analogue | analytical, numerical, illustrative | passed |
| [2612.13263-F4](figures/fig4-lean-declaration-map.svg) | Section 4 (namespace ReyesMath.TorusL2, lean/MathProofs/TorusFourier.lean) | formalized | passed |

### 2612.13263-F1: Symmetric versus one-sided annulus masks on the Fourier lattice

![Symmetric versus one-sided annulus masks on the Fourier lattice](figures/fig1-annulus-convention.png)

Files: [`fig1-annulus-convention.svg`](figures/fig1-annulus-convention.svg) · [`fig1-annulus-convention.pdf`](figures/fig1-annulus-convention.pdf) · [`fig1-annulus-convention.png`](figures/fig1-annulus-convention.png)

- **Statement depicted:** Definition (4) of the dominant annulus; Remark 1 (correct annulus convention)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript
- **Parameters:** `d = 2`, `kstar = 6.0`, `dk = 1.0`, `lattice_window = 9`
- **Automated checks:**
  - PASS: symmetric mask ⊂ one-sided mask, and the difference is the low-wavenumber disc (80 vs 149 modes)

**Caption.** Fourier lattice $\mathbb Z^2$ with $k_\star=6$, $\Delta k=1$. (a) The symmetric mask (4), $\mathcal A_\star=\{k:||k|-k_\star|\leq\Delta k\}$, a shell about the preferred wavenumber ($80$ modes). (b) The one-sided condition $|k|-k_\star\leq\Delta k$ defines a different set that also contains every low wavenumber ($149$ modes; the extra 69 modes are open markers). Either fixed mask gives an orthogonal projection (Theorem 1 holds for any fixed $S\subseteq\mathbb Z^d$); only the symmetric condition encodes the intended annulus (Remark 1). Circles mark $|k|=k_\star\pm\Delta k$.

### 2612.13263-F2: Sharp annulus projection of a field on T²: Parseval split and unique best approximation

![Sharp annulus projection of a field on T²: Parseval split and unique best approximation](figures/fig2-projection-parseval-best-approx.png)

Files: [`fig2-projection-parseval-best-approx.svg`](figures/fig2-projection-parseval-best-approx.svg) · [`fig2-projection-parseval-best-approx.pdf`](figures/fig2-projection-parseval-best-approx.pdf) · [`fig2-projection-parseval-best-approx.png`](figures/fig2-projection-parseval-best-approx.png)

- **Statement depicted:** Theorem 1 (5)-(9); retained energy fraction η (10)-(11)
- **Evidence class:** Numerical: computation illustrating a stated result; not part of any proof; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `d = 2`, `period = 2*pi`, `N = 128`, `kstar = 6.0`, `dk = 1.0`, `seed = 20270103`, `field = random complex coefficients times (1+(|k|/4)^2)^-1.5, |k| <= N/3`
- **Automated checks:**
  - PASS: idempotence P²A = PA (exact mask arithmetic) ()
  - PASS: self-adjointness ⟨A, PB⟩ = ⟨PA, B⟩ (random B) (|Δ| = 0.0e+00)
  - PASS: Pythagoras (8) via Parseval (rel err 1.5e-16)
  - PASS: Parseval (3): (2π)^-2 ∫|A|² equals Σ|Â_k|² on the grid (rel err 0.0e+00)
  - PASS: best approximation: min over s at s = 0 with value ‖(I−P)A‖² ()
  - PASS: 0 ≤ η ≤ 1 (11) (η = 0.117932)

**Caption.** An illustrative smooth random field $A$ on $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$ ($128^2$ modes, fixed seed) and the sharp annulus mask $k_\star=6$, $\Delta k=1$. (a)-(c) $\mathrm{Re}\,A$, $\mathrm{Re}\,P_{k_\star}A$ and $\mathrm{Re}(I-P_{k_\star})A$, on a common colour scale. (d) For $B=P_{k_\star}A+sC$ with a fixed unit vector $C\in H_{\mathcal A_\star}$, $\|A-B\|_2^2=\|(I-P_{k_\star})A\|_2^2+s^2$: the minimum over $B\in H_{\mathcal A_\star}$ is attained only at $s=0$, i.e. at $B=P_{k_\star}A$ (9). Inset numbers: the Parseval split (8) and the retained fraction $\eta(A)$ (10). The field is illustrative; the identities hold for every $A\in L^2$.

### 2612.13263-F3: Only sharp, fixed masks are idempotent: tapered symbols and adaptive selections

![Only sharp, fixed masks are idempotent: tapered symbols and adaptive selections](figures/fig3-sharp-tapered-adaptive.png)

Files: [`fig3-sharp-tapered-adaptive.svg`](figures/fig3-sharp-tapered-adaptive.svg) · [`fig3-sharp-tapered-adaptive.pdf`](figures/fig3-sharp-tapered-adaptive.pdf) · [`fig3-sharp-tapered-adaptive.png`](figures/fig3-sharp-tapered-adaptive.png)

- **Statement depicted:** Remark 2 (Q² = Q iff w ∈ {0, 1}); Remark 3 (adaptive selections); Section 3 finite-matrix analogue
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Numerical: computation illustrating a stated result; not part of any proof; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `kstar = 6.0`, `dk = 1.0`, `taper = w(k) = exp(-(|k|-k⋆)^2/(2·0.6^2))`, `adaptive_rule = keep the smallest set of modes carrying at least half of the input energy`
- **Automated checks:**
  - PASS: sharp: retained energy constant for n ≥ 1 ()
  - PASS: taper: strictly decreasing (not idempotent) ()
  - PASS: adaptive rule: second application changes the output (not idempotent) ()
  - PASS: Section 3: P = F*DF with unitary DFT is idempotent and Hermitian (16×16, float64) (‖P²−P‖max = 2.8e-17)

**Caption.** (a) Radial profiles of the sharp annulus symbol $w=\chi_{\mathcal A_\star}$ and of a Gaussian taper $w(k)=e^{-(|k|-k_\star)^2/(2\cdot0.6^2)}$, with their squares. For the sharp symbol $w^2=w$; for the taper $w^2\ne w$ wherever $0<w<1$, so the multiplier is not idempotent (Remark 2). (b) Energy retained after $n$ repeated applications to the field of Figure F2: a fixed sharp mask is constant after one step (idempotence), the taper keeps removing energy, and an input-dependent selection (an illustrative rule: keep the smallest set of modes carrying half of the input energy, recomputed at each step) is not idempotent either, as Remark 3 warns. The adaptive rule is an example constructed for this figure, not a construction from the manuscript.

### 2612.13263-F4: Lean 4 declarations of TorusFourier.lean and their internal dependencies

![Lean 4 declarations of TorusFourier.lean and their internal dependencies](figures/fig4-lean-declaration-map.png)

Files: [`fig4-lean-declaration-map.svg`](figures/fig4-lean-declaration-map.svg) · [`fig4-lean-declaration-map.pdf`](figures/fig4-lean-declaration-map.pdf) · [`fig4-lean-declaration-map.png`](figures/fig4-lean-declaration-map.png)

- **Statement depicted:** Section 4 (namespace ReyesMath.TorusL2, lean/MathProofs/TorusFourier.lean)
- **Evidence class:** Formalized: structure of Lean 4 declarations cited by the manuscript
- **Parameters:** `lean_file = lean/MathProofs/TorusFourier.lean`, `repo_revision = 35a12ab8290c`, `blob = 2a903cee5ce3210738ecdaf40b65ec450923691e`, `cited_revisions = ['e2db3ab52386', 'a9a5c32f86c6']`
- **Automated checks:**
  - PASS: all 33 declarations named in Section 4 exist in TorusFourier.lean (33/33 found)
  - PASS: file blob equals the cited blob 2a903cee5ce3 (2a903cee5ce3210738ecdaf40b65ec450923691e)
  - PASS: file unchanged between cited e2db3ab and pinned 35a12ab (git diff empty)
  - PASS: reference edges extracted from Lean bodies (62 edges)
  - PASS: drawn edges are the transitive reduction (reachability preserved) (44 of 62 edges drawn)

**Caption.** Declarations named in Section 4 of the manuscript (namespace `ReyesMath.TorusL2`), grouped as in its dependency description: transport of the Fourier basis, bounded multipliers and sharp masks, the generic clauses assembled into `e59`, and the annulus, energy-fraction, finite-matrix and multiplier-idempotence statements. An arrow $u\to v$ means that $v$'s source text refers to $u$, extracted from the Lean file; for legibility only the transitive reduction is drawn (every extracted reference is implied by a directed path). Grey arrows cross groups. The file at the pinned revision has Git blob 2a903cee5ce3, the blob the manuscript cites for revisions e2db3ab and a9a5c32. The kernel build and axiom audit are the manuscript's cited historical evidence and were not rerun here; the manuscript notes that its expanded hosted audit was still to be verified.

## Scope and limitations

- Projection properties do not imply invariance of $H_{\mathcal A_\star}$ under an unprojected nonlinear PDE, nor localisation, confinement or stability (Remark 3, Conclusion).
- The adaptive half-energy rule in F3(b) is an example constructed for the figure.
- The finite-matrix statement concerns exact complex matrices; the float64 check in F3 is a sanity check, not a formal statement about floating-point FFTs.

## Formal verification status

Section 4.5 attributes a full-library build at a9a5c32 and an axiom audit (propext, Classical.choice, Quot.sound; no sorryAx) to the repository's certification report, and states that an expanded hosted audit was still to be verified before publication. F4 checks declaration existence, the cited Git blob 2a903cee5ce3 and the extracted reference graph at the pinned revision; it does not rerun Lean. Lean verification concerns the mathematical statements only and implies no physical validation.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2612.13263-sharp-fourier-projections/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

