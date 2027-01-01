# Figures for aiXiv:2701.00012

**Exact Readout Degree for Coherent Clause-Superposition Devices on Tseitin Chain Formulas** — Richard J. Reyes

- Published record: <https://aixiv.online/abs/2701.00012> (version 2 read on 2027-01-01; PDF SHA-256 `79ccdff2a3c70a6b…`)
- Source used: [`rickyjreyes/PVNP` @ `cbbd6144d3be` : `pvnp/papers/readout-degree-coherent-sat-devices/main.tex`](https://github.com/rickyjreyes/PVNP/blob/cbbd6144d3beb7c4e1c1802079825529c54deb80/pvnp/papers/readout-degree-coherent-sat-devices/main.tex); comparison with the published file: published PDF text identical to the local main.pdf.
- These figures are companion material. They do not modify the manuscript or its publication record.

## Central contribution

A coherent clause-superposition device (clause fields, a linear map, a real polynomial readout of the mode quadratures, a threshold) whose readout polynomial has degree $d<m$ misclassifies a Tseitin chain formula over $m+1$ variables; degree $m$ suffices (exact); after $r$ rounds of degree-$q$ updates failure follows once $q^rd<m$; and the dense-CNF slice of length $N=6(m+1)^2$ has threshold degree at least $\sqrt{N/6}-1$. Mechanism: orthogonality of low-order functions to the parity character (the Minsky-Papert parity theorem). All statements are Lean 4-verified in the PVNP repository.

## Assumptions and domain

- Exact (zero-error) threshold readouts; a fixed device for all formulas or for the chain family.
- Figures: $m\le8$ for brute force; $n\le8$ for the LP check; random devices with three modes and seed 20270112.

## Figures

| Figure | Depicts | Evidence class | Validation |
|---|---|---|---|
| [2701.00012-F1](figures/fig1-chain-formulas-and-devices.svg) | Lemma 6 (chain semantics); Theorem 11(3); Theorem 12 (exactness) | analytical, finite-check, illustrative | passed |
| [2701.00012-F2](figures/fig2-threshold-degree-and-resources.svg) | Lemma 3, Theorem 4; Theorem 14; Theorem 16; Theorem 17; Remark 15 | analytical, finite-check | passed |
| [2701.00012-F3](figures/fig3-statement-dependencies.svg) | Proofs of Lemmas 2-10 and Theorems 4-17; Appendix A table | formalized | passed |

### 2701.00012-F1: Tseitin chain formulas encode parity; degree-two devices cannot threshold them, degree m can

![Tseitin chain formulas encode parity; degree-two devices cannot threshold them, degree m can](figures/fig1-chain-formulas-and-devices.png)

Files: [`fig1-chain-formulas-and-devices.svg`](figures/fig1-chain-formulas-and-devices.svg) · [`fig1-chain-formulas-and-devices.pdf`](figures/fig1-chain-formulas-and-devices.pdf) · [`fig1-chain-formulas-and-devices.png`](figures/fig1-chain-formulas-and-devices.png)

- **Statement depicted:** Lemma 6 (chain semantics); Theorem 11(3); Theorem 12 (exactness)
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Finite check: exhaustive computation on small instances; not a proof; Illustrative: explicit example or schematic chosen for exposition
- **Parameters:** `chain_examples = [[1, 0, 1, 0], [1, 0, 1, 1]]`, `bruteforce_m = [0, 1, 2, 3, 4, 5, 6, 7, 8]`, `random_devices = 4000`, `device_modes = 3`, `readout_degree = 2`, `m = 3`, `seed = 20270112`
- **Automated checks:**
  - PASS: brute-force satisfiability of chain(m, x) equals [sgn x = 1] for m ≤ 8 (all x) (511 formulas)
  - PASS: readout of D_m equals sgn x for m ≤ 8 (Theorem 12) ()
  - PASS: chain(m, x) has 2m + 2 clauses and variables ≤ m ()
  - PASS: no sampled degree-2 device separates the m = 3 chain formulas (max margin -25.2 over 4000 devices)
  - PASS: D_3 separates them with margin 2 ()

**Caption.** (a) Lemma 6: the clause pair $A_i(x_i),B_i(x_i)$ forces $a_{i+1}=a_i\oplus x_i$, and the unit clauses force $a_0=0$ and $a_m=0$; the forced values close up iff $x$ has even parity ($m=4$). (b) Finite check of Lemma 6(3) and Theorem 12: for $m=0,\dots,8$ and all $2^m$ inputs, brute-force satisfiability of $\mathrm{chain}(m,x)$ over all $2^{m+1}$ assignments agrees with $\mathrm{sgn}(x)=1$, and the readout of the explicit device $D_m$ equals $\mathrm{sgn}(x)$ (bars: number of satisfiable instances, $2^{m-1}$ for $m\ge1$). (c) Illustration of Theorem 11(3): 4000 random wave devices with three modes and a random readout polynomial of total degree two, evaluated on the eight chain formulas with $m=3$. A threshold separating satisfiable from unsatisfiable instances exists iff the margin $\min_{\rm even}\mathrm{readout}-\max_{\rm odd}\mathrm{readout}$ is positive; it never is, while $D_3$ (degree 3) has margin 2. Random sampling illustrates, but does not prove, the theorem, which covers every device.

### 2701.00012-F2: Parity needs full interaction order; the resulting readout, round and bit-level bounds

![Parity needs full interaction order; the resulting readout, round and bit-level bounds](figures/fig2-threshold-degree-and-resources.png)

Files: [`fig2-threshold-degree-and-resources.svg`](figures/fig2-threshold-degree-and-resources.svg) · [`fig2-threshold-degree-and-resources.pdf`](figures/fig2-threshold-degree-and-resources.pdf) · [`fig2-threshold-degree-and-resources.png`](figures/fig2-threshold-degree-and-resources.png)

- **Statement depicted:** Lemma 3, Theorem 4; Theorem 14; Theorem 16; Theorem 17; Remark 15
- **Evidence class:** Analytical: exact formula or identity stated in the manuscript; Finite check: exhaustive computation on small instances; not a proof
- **Parameters:** `lp_n = [1, 2, 3, 4, 5, 6, 7, 8]`, `lp_k = [0, 1, 2, 3, 4, 5, 6, 7, 8]`, `q_values = [2, 3, 5]`, `d_values = [1, 2]`
- **Automated checks:**
  - PASS: LP: strict sign representation of parity infeasible for all k < n ≤ 8 ()
  - PASS: LP: feasible at k = n for n ≤ 8 ()
  - PASS: Lemma 3: Σ sgn·g = 0 for random order-k functions, k < n ≤ 7 (max |Σ| 3.8e-15)
  - PASS: N = 6(m+1)² is the chain encoding length 3(m+1)(2m+2) ()

**Caption.** (a) Finite check of Theorem 4 by linear programming: for $n\le8$ and each degree bound $k$, whether some multilinear polynomial $p$ of degree at most $k$ satisfies $\mathrm{sgn}(x)p(x)\ge1$ on all of $\{0,1\}^n$. It exists exactly when $k\ge n$ (interaction order equals multilinear degree, Section 2). (b) Theorem 14: after $r$ rounds of updates of degree at most $q$ and a readout of degree $d$, a chain formula over $m+1$ variables is misclassified whenever $m>q^rd$; the curves show $q^rd$. The case $q=5$ (dashed) is the Euler-step observation of Remark 15, which is documentation and not a separate Lean theorem. (c) Theorem 16: the length-$N$ slice of $\mathrm{SAT}_{\rm dense}$, $N=6(m+1)^2$, has threshold degree at least $\sqrt{N/6}-1$; PARITY has threshold degree $n$ at every length yet lies in $\mathrm{P}_{\rm TM}$ (Theorem 17), so these are bounds on a restricted resource and not on time.

### 2701.00012-F3: Dependency structure of the manuscript's statements and their Lean 4 correspondence

![Dependency structure of the manuscript's statements and their Lean 4 correspondence](figures/fig3-statement-dependencies.png)

Files: [`fig3-statement-dependencies.svg`](figures/fig3-statement-dependencies.svg) · [`fig3-statement-dependencies.pdf`](figures/fig3-statement-dependencies.pdf) · [`fig3-statement-dependencies.png`](figures/fig3-statement-dependencies.png)

- **Statement depicted:** Proofs of Lemmas 2-10 and Theorems 4-17; Appendix A table
- **Evidence class:** Formalized: structure of Lean 4 declarations cited by the manuscript
- **Parameters:** `theorem_map = pvnp/papers/readout-degree-coherent-sat-devices/theorem-map.json`, `declarations = 54`, `lean_files = ['lean/PVNP/CubeInterface.lean', 'lean/PVNP/InterferenceOrder.lean', 'lean/PVNP/SATVerifier.lean']`, `source_commit = ['962fadebfe5a969f2a6344e4f820da20fa9a63f3']`, `pvnp_revision = cbbd6144d3be`
- **Automated checks:**
  - PASS: all 54 declarations of theorem-map.json exist in the pinned PVNP sources (54/54 found)
  - PASS: listed Lean files unchanged between source commit 962fade and the pinned clone ({'962fade': True})
  - PASS: every statement in the diagram has at least one mapped declaration ()

**Caption.** Each box is a numbered statement; an arrow $A\to B$ means the proof of $B$ in the manuscript cites $A$; Lemma 2 (closure of interaction order) is cited by the four statements marked and is drawn separately to keep the diagram legible. The count in each box is the number of Lean declarations mapped to that statement in the repository's `theorem-map.json` (54 in total, in `PVNP.InterferenceOrder`, `PVNP.CubeInterface` and `SATVerifier`); all were found in the Lean sources of the read-only PVNP clone, and those files are byte-identical to the manuscript's source commit 962fade. The kernel build and axiom audit are the manuscript's cited workflow run 48685048068 and were not rerun here. Formal verification establishes the stated implications about the device class; it carries no time lower bound (Theorem 17).

## Scope and limitations

- No time lower bound: PARITY is in $\mathrm{P_{TM}}$ and has maximal threshold degree (Theorem 17).
- Device families whose degree grows with the input are not excluded; bounded-error readouts are not treated.
- Nothing here bears on $\mathrm{P_{TM}}\neq\mathrm{NP_{TM}}$; obligation I-2 remains open.
- Lean verification establishes the formal statements only; it implies no physical realisability.

## Formal verification status

54 declarations listed in \texttt{pvnp/papers/readout-degree-coherent-sat-devices/theorem-map.json} (read-only clone of rickyjreyes/pvnp at cbbd614); sources identical to source commit 962fade. Cited CI run 48685048068; not rerun.

## Reproduction

```bash
pip install -r visualizations/requirements.txt
python visualizations/papers/2701.00012-readout-degree-coherent-sat/make_figures.py
```

The script regenerates every file in `figures/`, reruns the automated checks and rewrites `figures.json`. No network access is needed.

