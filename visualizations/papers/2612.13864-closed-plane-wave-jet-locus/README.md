# Figures for aiXiv:2612.13864

**Polynomial Characterization of the Closed Complex Plane-Wave Jet Locus** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2612.13864> (version 2 read on 2027-01-01; PDF SHA-256 `85703ac216792342…`, source SHA-256 `c66c6f49aff9fd81…`)
- Source used: [`rickyjreyes/math` @ `35a12ab8290c` : `papers/closed-plane-wave-jet-locus/main.tex`](https://github.com/rickyjreyes/math/blob/35a12ab8290c88ead5e1b5903bee79e8f671ba4a/papers/closed-plane-wave-jet-locus/main.tex); comparison with the published file: identical.
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

The Euclidean closure of the nonzero complex plane-wave second jets $P(z,k)=(z,izk,-zkk^{\mathsf T})$ in $J_d=\mathbb C\times\mathbb C^d\times\mathbb C^{d\times d}$ is exactly the real-algebraic set $E_d$ cut out by (1)-(5); at a zero of the field the gradient vanishes and the Hessian is $cvv^{\mathsf T}$ with $c\in\mathbb C$, $v\in\mathbb R^d$, attained along the explicit path $J(t)$. Continuous scalar laws vanishing on plane-wave jets vanish on $E_d$. Formalized in Lean 4 (module \texttt{MathProofs.GC08ClosedPlane}).

## Assumptions and domain

- Fixed $d\in\mathbb N$ (including $d=0$); finite product topology on $J_d$; Corollary 5 assumes continuity on all of $J_d$.
- F1(a) is a real three-dimensional slice of $J_1$ for illustration; F2 uses the Section 4 examples and seeded random jets.

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2612.13864-F1](figures/fig1-jet-cone-and-nodal-path.svg) | Lemma 2, Theorems 3-4 (path J(t)) | analytical, illustrative | passed |
| [2612.13864-F2](figures/fig2-polynomial-test-examples.svg) | Section 4 examples; Lemma 2; Theorem 3; remark on the classical 2 × 2-minor characterization | analytical, finite-check, illustrative | passed |
| [2612.13864-F3](figures/fig3-lean-declaration-map.svg) | Appendix A (module MathProofs.GC08ClosedPlane, namespace ReyesMath.GC08) | formalized | passed |

### 2612.13864-F1: The closed plane-wave jet locus: a real slice in d = 1 and the nodal approach path

![The closed plane-wave jet locus: a real slice in d = 1 and the nodal approach path](figures/fig1-jet-cone-and-nodal-path.png)

Files: [`fig1-jet-cone-and-nodal-path.svg`](figures/fig1-jet-cone-and-nodal-path.svg) · [`fig1-jet-cone-and-nodal-path.pdf`](figures/fig1-jet-cone-and-nodal-path.pdf) · [`fig1-jet-cone-and-nodal-path.png`](figures/fig1-jet-cone-and-nodal-path.png)

- **Statement depicted:** Lemma 2, Theorems 3-4 (path J(t))
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `slice = d = 1, z = x real, g = iy, H = h real`, `path_a = {'c': 1, 'v': 1}`, `path_b = {'c': '1+i', 'v': [1, 2]}`, `t_range = [0.0001, 1]`
- **Automated checks:**
  - PASS: J(t) = P(−ct², v/t) for t ≠ 0 (both cases, 60 values of t) (max rel dev 1.6e-15)
  - PASS: J(t) satisfies (1)-(5) along the path (max residual 0.0e+00)
  - PASS: |J(t) − J(0)| = O(t): fitted slope 1 (1.00000, 1.00000)
  - PASS: slice of P_1 satisfies xh + y² = 0 ()

**Caption.** (a) A real three-dimensional slice of $J_1=\mathbb C^3$: real field value $z=x$, imaginary gradient $g=iy$ and real Hessian $H=h$. On this slice the plane-wave jets $P(x,k)=(x,ixk,-xk^2)$, $x\neq0$, fill the cone $xh+y^2=0$ minus its $h$-axis; each fixed $k$ is a generator line (grey, $k=0,\pm\frac12,\pm1,\pm2$). The nodal $h$-axis $(0,0,h)$ (blue) is not a plane-wave jet but lies in the closure (Theorem 4): the path $J(t)=(-ct^2,-ictv,cv^2)$ with $c=v=1$ (vermillion) stays on the cone and reaches $(0,0,1)$ as $t\to0$, with $|v/t|\to\infty$. The slice omits the imaginary directions and is only a picture of $E_1$. (b) Distance $|J(t)-J(0)|$ in $J_d$ for the manuscript's $d=2$ example $c=1+i$, $v=(1,2)$, and for $c=v=1$ in $d=1$: it decays linearly in $t$, since the path is polynomial with a nonzero linear term. Convergence is of jets at a point only.

### 2612.13864-F2: The polynomial test (1)-(5) on the examples of Section 4 and on generic comparison jets

![The polynomial test (1)-(5) on the examples of Section 4 and on generic comparison jets](figures/fig2-polynomial-test-examples.png)

Files: [`fig2-polynomial-test-examples.svg`](figures/fig2-polynomial-test-examples.svg) · [`fig2-polynomial-test-examples.pdf`](figures/fig2-polynomial-test-examples.pdf) · [`fig2-polynomial-test-examples.png`](figures/fig2-polynomial-test-examples.png)

- **Statement depicted:** Section 4 examples; Lemma 2; Theorem 3; remark on the classical 2 × 2-minor characterization
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Finite check: exhaustive computation on small instances; not a proof; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `seed = 20270104`, `residual = max over indices of |LHS - RHS| per equation family`
- **Automated checks:**
  - PASS: membership verdicts agree with the manuscript / Lemma 2 / Theorem 3 ([True, True, False, False, False, False])
  - PASS: identity fails (3) with minor H₁₁H₂₂ − H₁₂H₂₁ = 1 ()
  - PASS: [[1,i],[i,−1]] passes (3),(5) and fails (4) with value 1 ()
  - PASS: 2000 random nodal jets (0, 0, cvvᵀ), d ≤ 4, pass (1)-(5) (2000/2000)

**Caption.** Residual of each equation family of the test (1)-(5), defined as the largest absolute violation over all indices, for six jets; residuals below $10^{-15}$ are shown as exact zeros (white). Rows 1-2 belong to the closed locus $E_d$: a random plane-wave jet (Lemma 2) and the manuscript's nodal example $(1+i)\left(\genfrac{}{}{0}{}{1\ 2}{2\ 4}\right)$. Rows 3-4 are the manuscript's exclusions: the identity fails the minor equations (3) (determinant 1), and the complex symmetric rank-one matrix fails only the alignment equations (4), with $\mathrm{Im}(\bar H_{11}H_{12})=1$. Row 5, a random complex $ww^{\mathsf T}$, likewise passes (3) and (5) but fails (4): symmetry and rank one alone are insufficient. Row 6 has a nonzero gradient at a node and fails (2). The examples are analytic illustrations, not separate Lean declarations.

### 2612.13864-F3: Lean 4 module MathProofs.GC08ClosedPlane: definitions and the nine cited theorems

![Lean 4 module MathProofs.GC08ClosedPlane: definitions and the nine cited theorems](figures/fig3-lean-declaration-map.png)

Files: [`fig3-lean-declaration-map.svg`](figures/fig3-lean-declaration-map.svg) · [`fig3-lean-declaration-map.pdf`](figures/fig3-lean-declaration-map.pdf) · [`fig3-lean-declaration-map.png`](figures/fig3-lean-declaration-map.png)

- **Statement depicted:** Appendix A (module MathProofs.GC08ClosedPlane, namespace ReyesMath.GC08)
- **Evidence class:** Formalized: structure of Lean 4 declarations cited by the manuscript
- **Parameters:** `lean_file = lean/MathProofs/GC08ClosedPlane.lean`, `repo_revision = 35a12ab8290c`, `blob = 67eeeb4167d16cb21e4177da71d9ffc842c14ddc`, `cited_revisions = ['dfcfe7b', 'e280ef3', 'cb40723', 'c556f95']`
- **Automated checks:**
  - PASS: all 15 declarations (9 cited theorems, private lemma, 5 definitions) exist (15/15 found)
  - PASS: the nine cited theorem names are all present ()
  - PASS: file unchanged between version-2 revision c556f95 and pinned 35a12ab (git diff empty)
  - PASS: c556f95 differs from dfcfe7b only in comments (code identical after stripping comments)
  - PASS: reference edges extracted; drawn edges are the transitive reduction (9 of 9 edges drawn)

**Caption.** Declarations of `lean/MathProofs/GC08ClosedPlane.lean` grouped by the manuscript statement they support (Appendix A): the nine exported theorems cited there and the private lemma `nonzero_plane` (reverse direction of Lemma 2). The definitions `complexPlane`, `planeSet`, `aligned`, `closedEquations` and `nodalPath` are checked to exist but omitted from the drawing for legibility. An arrow $u\to v$ means that $v$'s source text refers to $u$; only the transitive reduction is drawn, and grey arrows cross groups. At the pinned revision the file equals that of version 2 (c556f95), whose Lean code, with comments removed, is identical to the original proof at dfcfe7b. The kernel build and axiom audit (`propext`, `Classical.choice`, `Quot.sound`) are the manuscript's cited CI runs and were not rerun here. The module covers the closure characterization only; the wider GC08 problem remains partially resolved.

## Scope and limitations

- Convergence is of jets at a point, not in any topology controlling derivatives on a domain.
- No gauge factorization, differential equation, confinement or physical stability claim follows (Section 4).
- Lean verification establishes the formal statements only; the GC08 research problem remains partially resolved.

## Formal verification status

Nine exported theorems in \texttt{lean/MathProofs/GC08ClosedPlane.lean} (Lean/Mathlib v4.23.0). Axiom audits cited in the manuscript: CI runs 52868289108 (cb40723) and 53053925982 (c556f95). Not rerun for these figures.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2612.13864-closed-plane-wave-jet-locus/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

