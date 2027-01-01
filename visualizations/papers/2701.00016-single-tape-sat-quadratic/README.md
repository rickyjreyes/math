# Figures for aiXiv:2701.00016

**A Quadratic First-Answer Time Lower Bound for Dense CNF Satisfiability on Single-Tape Turing Machines** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2701.00016> (version 2 read on 2027-01-01; PDF SHA-256 `bae9e03be2ccf84f…`)
- Source used: [`rickyjreyes/PVNP` @ `cbbd6144d3be` : `pvnp/papers/single-tape-sat-quadratic-lower-bound/main.tex`](https://github.com/rickyjreyes/PVNP/blob/cbbd6144d3beb7c4e1c1802079825529c54deb80/pvnp/papers/single-tape-sat-quadratic-lower-bound/main.tex); comparison with the published file: published PDF text identical to the local main.pdf.
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

Every deterministic single-tape Turing machine that correctly decides the dense CNF-satisfiability language $\mathrm{SAT}_{\rm dense}$ needs at least $|x|^2/(384L_M)$ steps before its first answer on rejected inputs of unbounded length, and $H^2/(3456L_M)$ steps on some rejected input of length in $(H/3,H]$ for every large budget $H$, with $L_M=\lfloor\log_2(3|\Lambda|+1)\rfloor+1$. The proof is Hennie splicing plus double counting over padding cuts, applied to a Boolean matrix difference family. Lean 4-verified in the PVNP repository.

## Assumptions and domain

- Deterministic single-tape machines with first-answer semantics (no halting assumption); the fixed dense encoding of Definition 3.
- Figures: an illustrative 11-state machine (F1), $n\le2$ exhaustive checks (F2), $|\Lambda|=100$ for plotted bounds (F3).

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2701.00016-F1](figures/fig1-crossing-splicing.svg) | Definitions 1-2; Theorem 4 (splicing); Lemma 6 (crossings per step) | finite-check, illustrative | passed |
| [2701.00016-F2](figures/fig2-matrix-instance-layout.svg) | Section 6 construction; Lemma 11; Theorem 12(1); Theorem 14 | analytical, finite-check | passed |
| [2701.00016-F3](figures/fig3-time-bounds.svg) | Theorems 8, 9, 12(3), 13; Remark 10; Theorem 15 | analytical | passed |
| [2701.00016-F4](figures/fig4-lean-correspondence.svg) | Appendix A | formalized | passed |

### 2701.00016-F1: Crossing traces and Hennie splicing on a small single-tape machine

![Crossing traces and Hennie splicing on a small single-tape machine](figures/fig1-crossing-splicing.png)

Files: [`fig1-crossing-splicing.svg`](figures/fig1-crossing-splicing.svg) · [`fig1-crossing-splicing.pdf`](figures/fig1-crossing-splicing.pdf) · [`fig1-crossing-splicing.png`](figures/fig1-crossing-splicing.png)

- **Statement depicted:** Definitions 1-2; Theorem 4 (splicing); Lemma 6 (crossings per step)
- **Evidence class:** Finite check: exhaustive computation on small instances; not a proof; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `machine = first bit = last bit (illustrative, 11 states)`, `lengths = 1..10`, `cut_range = 1..|u|`
- **Automated checks:**
  - PASS: Theorem 4 on this machine: every equal-trace splice (|x| ≤ 10, all cuts) answers by parity within s_x + s_y (3029220 ordered pairs checked)
  - PASS: Lemma 6 on this machine: Σ_cuts |trace| ≤ running time (|x| ≤ 10) ()
  - PASS: displayed traces are equal and of even length; spliced answer equals that of uv (trace [('c0', 'R'), ('bF', 'L')])

**Caption.** An illustrative single-tape machine (not a SAT decider) that decides whether the first and last input bits agree: it carries $x_0$ rightwards, compares at the right end and walks back to cell 0 before answering. (a, b) Space-time diagrams (time downwards) for $uv=0110\,1011$ and $u'v'=0011\,0111$; the cut $\kappa=|u|=4$ is crossed twice, and both crossing traces are $(c_0,\mathrm R),(b_{\rm F},\mathrm L)$ (states after the crossing step), so they are equal. (c) The spliced input $uv'=0110\,0111$: as Theorem 4 predicts, its run follows $uv$ left of the cut and $u'v'$ right of it, gives its first answer within $s_x+s_y$ steps, and, the trace having even length, gives the answer of $uv$ (reject). Exhaustive check on this machine: for all inputs of length at most 10, every cut and every pair with equal traces, the splice behaves as Theorem 4 states, and the total trace length over all cuts never exceeds the running time (Lemma 6). The theorem itself is proved for every machine.

### 2701.00016-F2: The matrix instance inst(S, U): layout, padding cuts and exhaustive semantic check

![The matrix instance inst(S, U): layout, padding cuts and exhaustive semantic check](figures/fig2-matrix-instance-layout.png)

Files: [`fig2-matrix-instance-layout.svg`](figures/fig2-matrix-instance-layout.svg) · [`fig2-matrix-instance-layout.pdf`](figures/fig2-matrix-instance-layout.pdf) · [`fig2-matrix-instance-layout.png`](figures/fig2-matrix-instance-layout.png)

- **Statement depicted:** Section 6 construction; Lemma 11; Theorem 12(1); Theorem 14
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Finite check: exhaustive computation on small instances; not a proof
- **Parameters:** `layout_n = 3`, `bruteforce_n = [1, 2]`
- **Automated checks:**
  - PASS: Lemma 11 semantics: SAT(inst(S,U)) ⟺ S ⊄ U for all pairs, n = 1, 2 (n=1: 16 pairs, n=2: 65536 pairs)
  - PASS: encoding length equals N_n = 2A_n + G_n ()
  - PASS: Theorem 14 promise circuit agrees with membership ()
  - PASS: N_n ≤ 24 n2^n and G_n + 1 ≥ 6 n2^n for 4 ≤ n ≤ 40 ()
  - PASS: N_{n+1} ≤ 3 N_n for 4 ≤ n ≤ 40 (used in Theorem 13) ()

**Caption.** (a) Layout of $\mathrm{inst}(S,U)=\mathrm{enc}_{2n}(\mathrm{block}(S,1)\,\mathrm{mid}_n\,\mathrm{block}(U,0))$ for $n=3$: outer blocks of $A_n=6n2^n$ bits carry the matrices $S$ and $U$, the middle block of $G_n=6n(n^2+2^n)$ bits holds the exclusivity clauses and $2^n$ padding tautologies, and the $G_n+1$ cuts $A_n+j$, $0\le j\le G_n$ (ticks) are those at which decision traces are injective on the $2^{n2^n}$ diagonal instances (Theorem 12(1)). (b) Block sizes against $n$; for $n\ge4$, $N_n\le24\,n2^n$ and $G_n+1\ge6\,n2^n$ as used in Theorem 12(2). (c) Exhaustive check of Lemma 11 for $n=1,2$: for all pairs of matrices ($4^2$ and $256^2$ pairs), brute-force satisfiability of the formula equals $S\not\subseteq U$, the encoding has length $N_n$, and the single-layer promise circuit of Theorem 14, $\bigvee_e(x_{k_e}\wedge x_{A_n+G_n+k_e})$, agrees with membership.

### 2701.00016-F3: Certified first-answer time lower bounds for every correct single-tape SAT_dense decider

![Certified first-answer time lower bounds for every correct single-tape SAT_dense decider](figures/fig3-time-bounds.png)

Files: [`fig3-time-bounds.svg`](figures/fig3-time-bounds.svg) · [`fig3-time-bounds.pdf`](figures/fig3-time-bounds.pdf) · [`fig3-time-bounds.png`](figures/fig3-time-bounds.png)

- **Statement depicted:** Theorems 8, 9, 12(3), 13; Remark 10; Theorem 15
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript
- **Parameters:** `states = 100`, `L_M = 9`
- **Automated checks:**
  - PASS: L_M = ⌊log2(3·100+1)⌋ + 1 = 9 ()
  - PASS: matrix bound dominates the set-family bound at matched large lengths ()
  - PASS: every plotted lower bound lies below the N² ceiling ()

**Caption.** (a) Lower bounds, for an illustrative machine with $|\Lambda|=100$ states ($L_M=\lfloor\log_2(3|\Lambda|+1)\rfloor+1=9$), on the first-answer time that every single-tape machine deciding $\mathrm{SAT}_{\rm dense}$ must incur at the family lengths. Split family (Theorem 8, $N=9n^2$): $(3n^2+1)\lfloor(n-1)/L_M\rfloor/2$. Set family (Theorem 9, $N=9n2^n$): $(3n2^n+1)\lfloor(2^n-1)/L_M\rfloor/2$. Matrix family (Theorem 12(3), $N=N_n$, $n\ge4$, $L_M<n2^n$): $N_n^2/(384L_M)$, attained on a rejected input of that length. Every budget (Theorem 13): for each $H\ge N_{L_M+4}$ some rejected $x$ with $H/3<|x|\le H$ needs $H^2/(3456L_M)$ steps. Dotted: $N^2$, the ceiling that crossing-sequence counting cannot exceed (Remark 10, documentation only). Dashed: the upper bound $2(N+3)^2$ for VSAT $\in\mathrm{P_{TM}}$, which meets a crossing bound of the same quadratic form (Theorem 15); these are fixed-polynomial bounds for one model and do not separate $\mathrm{P_{TM}}$ from $\mathrm{NP_{TM}}$ (Proposition 16). (b) Local exponents $\mathrm{d}\log T/\mathrm{d}\log N$ of the three family bounds: $3/2$ for the split family, below 2 by a logarithmic factor for the set family (Remark 10), and exactly 2 for the matrix family.

### 2701.00016-F4: Lean 4 correspondence of the manuscript's statements

![Lean 4 correspondence of the manuscript's statements](figures/fig4-lean-correspondence.png)

Files: [`fig4-lean-correspondence.svg`](figures/fig4-lean-correspondence.svg) · [`fig4-lean-correspondence.pdf`](figures/fig4-lean-correspondence.pdf) · [`fig4-lean-correspondence.png`](figures/fig4-lean-correspondence.png)

- **Statement depicted:** Appendix A
- **Evidence class:** Formalized: structure of Lean 4 declarations cited by the manuscript
- **Parameters:** `theorem_map = pvnp/papers/single-tape-sat-quadratic-lower-bound/theorem-map.json`, `declarations = 54`, `lean_files = ['lean/PVNP/CrossingHennie.lean', 'lean/PVNP/CrossingSAT.lean', 'lean/PVNP/CrossingSATMatrix.lean', 'lean/PVNP/CrossingSATSets.lean', 'lean/PVNP/CrossingTrace.lean', 'lean/PVNP/DiscreteMachines.lean', 'lean/PVNP/LowerBoundFramework.lean', 'lean/PVNP/QuadraticHorizon.lean', 'lean/PVNP/SATTarget.lean', 'lean/PVNP/SATVerifier.lean', 'lean/PVNP/VerifierCrossing.lean']`, `source_commit = ['962fadebfe5a969f2a6344e4f820da20fa9a63f3']`, `pvnp_revision = cbbd6144d3be`
- **Automated checks:**
  - PASS: all 54 declarations of theorem-map.json exist in the pinned PVNP sources (54/54 found)
  - PASS: listed Lean files unchanged between source commit 962fade and the pinned clone ({'962fade': True})
  - PASS: every statement label in the map is drawn ([])

**Caption.** Number of Lean declarations mapped to each manuscript statement in the repository's `theorem-map.json`, grouped by Lean module. All 54 declarations were found in the read-only PVNP clone, whose Lean files are byte-identical to the manuscript's source commit 962fade. The kernel build and axiom audit are those cited by the manuscript and were not rerun here. The formal results are lower bounds for the single-tape model only; $\mathrm{SAT}_{\rm dense}\notin\mathrm{P_{TM}}$ is not established (Proposition 16).

## Scope and limitations

- Single-tape model only; the same input family has linear-size promise circuits (Theorem 14).
- The polynomial-time language VSAT meets a crossing bound of the same quadratic form, so the method does not separate $\mathrm{P_{TM}}$ from $\mathrm{NP_{TM}}$ (Theorem 15).
- $\mathrm{SAT}_{\rm dense}\notin\mathrm{P_{TM}}$ is not established (Proposition 16); no priority claim relative to the literature.

## Formal verification status

54 declarations in \texttt{pvnp/papers/single-tape-sat-quadratic-lower-bound/theorem-map.json} (read-only clone at cbbd614); Lean sources identical to source commit 962fade; not rerun.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2701.00016-single-tape-sat-quadratic/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

