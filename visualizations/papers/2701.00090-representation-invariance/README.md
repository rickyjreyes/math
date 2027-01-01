# Figures for aiXiv:2701.00090

**Representation Invariance, Resource Transfer and Confinement: Equivalence Theorems and Unconditional Obstructions for Physical Lower-Bound Programmes** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2701.00090> (version 1 read on 2027-01-01; PDF SHA-256 `57df7a7ac0e1f66d…`, source SHA-256 `0ccf0c81b4797c76…`)
- Source used: [`rickyjreyes/PVNP` @ `cbbd6144d3be` : `pvnp/papers/representation-invariant-obstructions/main.tex`](https://github.com/rickyjreyes/PVNP/blob/cbbd6144d3beb7c4e1c1802079825529c54deb80/pvnp/papers/representation-invariant-obstructions/main.tex); comparison with the published file: identical (after CRLF normalisation).
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

An analysis, verified in Lean 4, of when a lower bound in one representation of computation transfers to Turing-machine time. Invariant separating properties, complete representations with a superpolynomial SAT lower bound, and several model-class exclusions are each equivalent to $\mathrm{P_{TM}}\neq\mathrm{NP_{TM}}$ ([E]); unconditional obstructions ([U]) show that the programme's interface and interaction-order measures are not invariant and are maximal in $\mathrm{P_{TM}}$, that confinement caps the decision interface polynomially, and that locality caps energy barriers sublinearly in fixed dimension.

## Assumptions and domain

- Native single-tape machines with first-answer semantics; $\mathrm{SAT}_{\rm dense}$ and the repository's Cook-Levin theorem.
- Figures: exhaustive enumeration for $n\le4$ (F2); $L=1$, $k\le40$ and seeded random fields, illustrative $Q(n)=n^2$, repetition codes with $n\le16$ (F3).

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2701.00090-F1](figures/fig1-statement-map.svg) | Theorems 4-21; tags [U]/[E]/[R]/[C] of Section 1; Appendix A | formalized | passed |
| [2701.00090-F2](figures/fig2-cube-interface-distributions.svg) | Definition 3; Theorem 6; Theorem 16(1)-(3) | finite-check | passed |
| [2701.00090-F3](figures/fig3-confinement-and-locality.svg) | Theorem 13 (mesh separator bound); Theorem 14 (vacuity); Theorem 18 (sweep); Theorem 19 (non-local contrast) | analytical, finite-check, illustrative | passed |

### 2701.00090-F1: Statement map: Theorems 4-21 by section, with statement types and Lean correspondence

![Statement map: Theorems 4-21 by section, with statement types and Lean correspondence](figures/fig1-statement-map.png)

Files: [`fig1-statement-map.svg`](figures/fig1-statement-map.svg) · [`fig1-statement-map.pdf`](figures/fig1-statement-map.pdf) · [`fig1-statement-map.png`](figures/fig1-statement-map.png)

- **Statement depicted:** Theorems 4-21; tags [U]/[E]/[R]/[C] of Section 1; Appendix A
- **Evidence class:** Formalized: structure of Lean 4 declarations cited by the manuscript
- **Parameters:** `theorem_map = pvnp/papers/representation-invariant-obstructions/theorem-map.json`, `declarations = 123`, `lean_files = ['lean/PVNP/CookLevinUniform.lean', 'lean/PVNP/CubeInterface.lean', 'lean/PVNP/ExpanderInterfaceBarrier.lean', 'lean/PVNP/GeometricConfinement.lean', 'lean/PVNP/LocalityBarrier.lean', 'lean/PVNP/ObligationCore.lean', 'lean/PVNP/ObstructionGraph.lean', 'lean/PVNP/RepresentationInvariance.lean', 'lean/PVNP/ResourceTransfer.lean']`, `source_commit = ['962fadebfe5a969f2a6344e4f820da20fa9a63f3']`, `pvnp_revision = cbbd6144d3be`
- **Automated checks:**
  - PASS: all 123 declarations of theorem-map.json exist in the pinned PVNP sources (123/123 found)
  - PASS: listed Lean files unchanged between source commit 962fade and the pinned clone ({'962fade': True})
  - PASS: a tag or conjunction status was read for each of the 18 theorems (18/18)
  - PASS: every theorem has at least one mapped Lean declaration ()

**Caption.** Each box is one theorem, placed in the row of its section. The bracketed types are read from the theorem environments of the LaTeX source: [U] unconditional, [E] an equivalence one side of which is $\mathrm{P_{TM}}\neq\mathrm{NP_{TM}}$ or $\mathrm{SAT}_{\rm dense}\notin\mathrm{P/poly}$ (proved as an equivalence, neither side asserted), [R] a restricted model class; several theorems have parts of different types, and Theorem 21 is a conjunction of cited results. Fill colour repeats the type (orange if any part is [E], green for [R], blue for purely [U], grey for the conjunction). Arrows show the citations in the printed proofs; Theorem 21's conjuncts are listed in its box rather than drawn. Counts are the Lean declarations mapped to each theorem in `theorem-map.json` (123 in total, all found in the read-only PVNP clone, whose files equal the manuscript's source commit 962fade; the kernel build is the manuscript's cited CI run, not rerun here). No statement resolves P versus NP.

### 2701.00090-F2: Directed cube boundary B→(f) over all Boolean functions on n ≤ 4 bits

![Directed cube boundary B→(f) over all Boolean functions on n ≤ 4 bits](figures/fig2-cube-interface-distributions.png)

Files: [`fig2-cube-interface-distributions.svg`](figures/fig2-cube-interface-distributions.svg) · [`fig2-cube-interface-distributions.pdf`](figures/fig2-cube-interface-distributions.pdf) · [`fig2-cube-interface-distributions.png`](figures/fig2-cube-interface-distributions.png)

- **Statement depicted:** Definition 3; Theorem 6; Theorem 16(1)-(3)
- **Evidence class:** Finite check: exhaustive computation on small instances; not a proof
- **Parameters:** `n_values = [2, 3, 4]`, `functions = [16, 256, 65536]`
- **Automated checks:**
  - PASS: B→(PARITY_n) = n2^n is the maximum (n = 2, 3, 4) ()
  - PASS: B→(firstBit_n) = 2^n (n = 2, 3, 4) ()
  - PASS: duality B→(f) + B→(f ⊕ PARITY) = n2^n for every f ()
  - PASS: largeness: fraction with B→ ≥ 2^n is ≥ 1/2 (n=2: 0.875, n=3: 0.930, n=4: 0.999)
  - PASS: CubeExcess(PARITY) witnessed at n = 2 (8 > 4) ()

**Caption.** Exhaustive distribution of $B^{\to}(f)=\sum_i|\{x:f(x)\neq f(\mathrm{flip}_ix)\}|$ over all $2^{2^n}$ functions on $n$ bits, $n=2,3,4$. PARITY attains the maximum $n2^n$ (Theorem 16(1)); firstBit has $B^{\to}=2^n$ (Theorem 6, which shows that the two languages are polynomial-time equivalent although one exceeds the interface threshold $2^n$ and the other does not). Each distribution is symmetric about $n2^{n-1}$ because $B^{\to}(f)+B^{\to}(f\oplus\mathrm{PARITY}_n)=n2^n$ (duality, Theorem 16(2)), and the shaded mass $B^{\to}(f)\ge2^n$ is at least one half for $n\ge2$ (largeness, Theorem 16(3)). Since PARITY lies in $\mathrm{P_{TM}}$ and in P/poly, the property is not useful against P/poly (Theorem 16(4)). The histograms are a finite check for small $n$; the theorems hold for all $n$.

### 2701.00090-F3: Confinement caps the decision interface polynomially; locality caps energy barriers

![Confinement caps the decision interface polynomially; locality caps energy barriers](figures/fig3-confinement-and-locality.png)

Files: [`fig3-confinement-and-locality.svg`](figures/fig3-confinement-and-locality.svg) · [`fig3-confinement-and-locality.pdf`](figures/fig3-confinement-and-locality.pdf) · [`fig3-confinement-and-locality.png`](figures/fig3-confinement-and-locality.png)

- **Statement depicted:** Theorem 13 (mesh separator bound); Theorem 14 (vacuity); Theorem 18 (sweep); Theorem 19 (non-local contrast)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Finite check: exhaustive computation on small instances; not a proof; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `L = 1.0`, `k_range = [1, 40]`, `random_fields_per_k = 20`, `seed = 20270190`, `vacuity = {'Q': 'n^2', 'gamma': 1, 'c0': 1}`, `codes = ['1D chain n<=16', '2D grid L<=4', 'complete ordered pairs n<=12']`
- **Automated checks:**
  - PASS: Theorem 13: every sampled cell-constant field obeys sep ≤ 2(⌊L/h⌋+1)L (k ≤ 40) ()
  - PASS: checkerboard separator equals 2kL (all k grid lines of each direction inside [0, L)) ()
  - PASS: chain barriers ≤ sweep bound (r+1)q = 4 ({1})
  - PASS: grid barriers ≤ sweep bound (r+1)qL = 8L ({2: 2, 3: 4, 4: 5})
  - PASS: complete-code barriers ≥ ⌊n/2⌋⌈n/2⌉ (Theorem 19) ({2: 2, 3: 4, 4: 8, 5: 12, 6: 18, 7: 24, 8: 32, 9: 40, 10: 50, 11: 60, 12: 72})
  - PASS: complete-code barrier equals 2⌊n/2⌋⌈n/2⌉ (ordered pairs), n ≤ 12 ()

**Caption.** (a) Theorem 13: interface length $\mathrm{sep}(L,\psi)$ of cell-constant fields with spacing $h=L/k$ in the box $[0,L)^2$ ($L=1$), for the checkerboard (which crosses every grid line) and for random sign patterns (20 per $k$, seed 20270190), against the bound $2(\lfloor L/h\rfloor+1)L$. (b) Theorem 14, illustrated with box side and inverse spacing $Q(n)=n^2$: the mesh bound $2(Q^2+1)Q$ is polynomial, so any growth requirement $c_0 2^{\gamma n}$ (here $c_0=\gamma=1$) eventually exceeds it; Growth can then hold only if the class has no decider at all. (c) Theorems 18-19: minimum over single-flip paths of the maximum energy between the two codewords of repetition codes, computed exactly by a bottleneck search over all $2^n$ configurations. Nearest-neighbour checks on a chain ($D=0$) and an $L\times L$ grid ($D=1$) stay below the sweep bounds $(r+1)qL^D$ (4 and $8L$); solid lines with markers are computed values. The complete code with an equality check on every ordered pair reaches at least $\lfloor n/2\rfloor\lceil n/2\rceil$ (Theorem 19); since both orders of a pair are checks, the computed barrier is exactly $2\lfloor n/2\rfloor\lceil n/2\rceil$, consistent with that lower bound.

## Scope and limitations

- Every statement is a theorem; none resolves P versus NP. [E] statements assert neither side of the equivalence.
- Obligations I-2, I-16 and I-32 remain open.
- Lean verification establishes the formal statements; it carries no physical validation of any proposed device.

## Formal verification status

123 declarations in \texttt{pvnp/papers/representation-invariant-obstructions/theorem-map.json} (read-only clone at cbbd614); sources identical to source commit 962fade; cited CI run 48685048068, not rerun.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2701.00090-representation-invariance/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

