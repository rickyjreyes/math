"""Figures for aiXiv:2701.00012 (v2).

Readout degree of coherent clause-superposition devices on Tseitin chain formulas: functions of
interaction order < n are orthogonal to the parity character (Lemma 3), so no low-order threshold
represents parity (Theorem 4); chain(m, x) is satisfiable iff x has even parity (Lemma 6); every
device of readout degree d < m misclassifies a chain formula (Theorem 11), degree m suffices
(Theorem 12), and q^r d < m forces failure after r nonlinear rounds (Theorem 14).  Lean module
PVNP.InterferenceOrder (read-only PVNP clone).
"""
import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from scipy.optimize import linprog  # noqa: E402

from common.style import OI, DOUBLE, FigureRecord, save, panel_label, evidence_tag, write_records  # noqa: E402
from common.dag import draw_dag  # noqa: E402
from common.readme import render  # noqa: E402
from common.pvnp import check_theorem_map  # noqa: E402

AIXIV = "2701.00012"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
PAPER = "readout-degree-coherent-sat-devices"


# ---- chain formulas exactly as Definition 5 (literal (v, s) true iff a(v) = s) -------------
def chain(m, x):
    F = [[(0, 0)], [(m, 0)]]
    for i in range(m):
        b = x[i]
        F.append([(i, b), (i + 1, 1)])            # A_i(b)
        F.append([(i, 1 - b), (i + 1, 0)])        # B_i(b)
    return F


def sat_bruteforce(F, nvars):
    for a in itertools.product((0, 1), repeat=nvars):
        if all(any(a[v] == s for (v, s) in c) for c in F):
            return True
    return False


def sgn(x):
    return (-1) ** (sum(x) % 2)


def device_readout(m, x):
    """Device D_m of Theorem 12: field_j = prep(2+2j, A_j(x_j)); P = prod_j X_re,j."""
    field = []
    for j in range(m):
        C = chain(m, x)[2 + 2 * j]
        field.append(-1.0 if C == [(j, 1), (j + 1, 1)] else 1.0)
    return float(np.prod(field)) if m else 1.0


def draw_chain(ax, m, x, y0, title, sp=1.35):
    a = [0]
    for i in range(m):
        a.append(a[-1] ^ x[i])
    ok = a[m] == 0
    for j in range(m + 1):
        bad = (j == m and not ok)
        ax.add_patch(plt.Circle((j * sp, y0), 0.3, fc="white", ec=OI["vermillion"] if bad else OI["blue"], lw=1.2, zorder=3))
        ax.text(j * sp, y0, rf"$a_{j}$", ha="center", va="center", fontsize=7, zorder=4)
        ax.text(j * sp, y0 - 0.58, f"{a[j]}", ha="center", va="center", fontsize=7.5,
                color=OI["vermillion"] if bad else OI["black"])
    for i in range(m):
        ax.plot([i * sp + 0.31, (i + 1) * sp - 0.31], [y0, y0], color=OI["grey"], lw=1.0, zorder=1)
        ax.text((i + 0.5) * sp, y0, r"$\neq$" if x[i] else r"$=$", ha="center", va="center", fontsize=7, zorder=4,
                bbox=dict(fc="white", ec="none", pad=0.3))
        ax.text((i + 0.5) * sp, y0 + 0.32, rf"$x_{i}={x[i]}$", ha="center", fontsize=5.8)
    ax.text(-0.5, y0, r"$a_0=0$", ha="right", va="center", fontsize=6.5, color=OI["green"])
    ax.text(m * sp + 0.5, y0, r"$a_m=0$", ha="left", va="center", fontsize=6.5, color=OI["green"] if ok else OI["vermillion"])
    ax.text(m * sp / 2, y0 + 0.8, title + (": satisfiable" if ok else ": unsatisfiable"), ha="center", fontsize=7,
            color=OI["black"] if ok else OI["vermillion"])
    ax.text(-0.5, y0 - 0.58, "forced values", ha="right", va="center", fontsize=5.8, color=OI["grey"])


def fig1(records):
    rng = np.random.default_rng(20270112)
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-chain-formulas-and-devices",
        title="Tseitin chain formulas encode parity; degree-two devices cannot threshold them, degree m can",
        statement="Lemma 6 (chain semantics); Theorem 11(3); Theorem 12 (exactness)",
        evidence=["analytical", "finite-check", "illustrative"],
        parameters=dict(chain_examples=[[1, 0, 1, 0], [1, 0, 1, 1]], bruteforce_m=list(range(0, 9)), random_devices=4000,
                        device_modes=3, readout_degree=2, m=3, seed=20270112),
        caption=(
            r"(a) Lemma 6: the clause pair $A_i(x_i),B_i(x_i)$ forces $a_{i+1}=a_i\oplus x_i$, and the unit clauses "
            r"force $a_0=0$ and $a_m=0$; the forced values close up iff $x$ has even parity ($m=4$). "
            r"(b) Finite check of Lemma 6(3) and Theorem 12: for $m=0,\dots,8$ and all $2^m$ inputs, brute-force "
            r"satisfiability of $\mathrm{chain}(m,x)$ over all $2^{m+1}$ assignments agrees with $\mathrm{sgn}(x)=1$, and "
            r"the readout of the explicit device $D_m$ equals $\mathrm{sgn}(x)$ (bars: number of satisfiable "
            r"instances, $2^{m-1}$ for $m\ge1$). (c) Illustration of Theorem 11(3): 4000 random wave devices "
            r"with three modes and a random readout polynomial of total degree two, evaluated on the eight "
            r"chain formulas with $m=3$. A threshold separating satisfiable from unsatisfiable instances "
            r"exists iff the margin $\min_{\rm even}\mathrm{readout}-\max_{\rm odd}\mathrm{readout}$ is positive; it "
            r"never is, while $D_3$ (degree 3) has margin 2. Random sampling illustrates, but does not prove, "
            r"the theorem, which covers every device."))
    fig = plt.figure(figsize=(DOUBLE, 2.65))
    gs = fig.add_gridspec(1, 3, width_ratios=[1.7, 0.9, 1.0], wspace=0.45, left=0.01, right=0.99)
    ax = fig.add_subplot(gs[0])
    draw_chain(ax, 4, [1, 0, 1, 0], 2.1, r"$x=(1,0,1,0)$")
    draw_chain(ax, 4, [1, 0, 1, 1], 0.0, r"$x=(1,0,1,1)$")
    ax.set_xlim(-2.0, 6.6)
    ax.set_ylim(-1.0, 3.2)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.text(-2.0, 3.2, "(a)", fontsize=9, va="top")
    ax = fig.add_subplot(gs[1])
    ms = list(range(0, 9))
    nsat, agree_sat, agree_dev = [], True, True
    for m in ms:
        cnt = 0
        for x in itertools.product((0, 1), repeat=m):
            s = sat_bruteforce(chain(m, x), m + 1)
            cnt += s
            agree_sat &= (s == (sgn(x) == 1))
            agree_dev &= (device_readout(m, x) == sgn(x))
        nsat.append(cnt)
    ax.bar(ms, [2**m for m in ms], color=OI["lightgrey"], width=0.75, label=r"all $2^m$ inputs")
    ax.bar(ms, nsat, color=OI["blue"], width=0.75, label="satisfiable (brute force)")
    ax.set_yscale("log", base=2)
    ax.set_xlabel(r"chain length $m$")
    ax.set_ylabel("number of formulas")
    ax.legend(loc="upper left", fontsize=5.8)
    ax.set_xticks(ms)
    panel_label(ax, "b")
    ax = fig.add_subplot(gs[2])
    m = 3
    xs = list(itertools.product((0, 1), repeat=m))
    formulas = [chain(m, x) for x in xs]
    even = np.array([sgn(x) == 1 for x in xs])
    margins = []
    M = 3
    for _ in range(4000):
        prep = {}
        field = np.zeros((len(xs), M), complex)
        for t, F in enumerate(formulas):
            for p, C in enumerate(F):
                key = (p, tuple(C))
                if key not in prep:
                    prep[key] = rng.normal(size=M) + 1j * rng.normal(size=M)
                field[t] += prep[key]
        U = rng.normal(size=(M, M)) + 1j * rng.normal(size=(M, M))
        ev = field @ U.T
        q = np.concatenate([ev.real, ev.imag], axis=1)          # 2M quadratures
        Q = rng.normal(size=(2 * M, 2 * M))
        lin = rng.normal(size=2 * M)
        ro = np.einsum("ti,ij,tj->t", q, Q, q) + q @ lin + rng.normal()
        margins.append(ro[even].min() - ro[~even].max())
    margins = np.array(margins)
    scale = np.abs(margins).max()
    ax.hist(margins / scale, bins=50, color=OI["blue"], alpha=0.85)
    ax.axvline(0, color=OI["black"], lw=0.8)
    ax.set_xlabel(r"separation margin (scaled)")
    ax.set_ylabel("random degree-2 devices")
    ax.text(0.04, 0.9, r"$D_3$: margin $+2$" "\n(degree 3)", transform=ax.transAxes, fontsize=6.3, ha="left",
            color=OI["vermillion"])
    ax.set_xlim(-1.02, 0.15)
    panel_label(ax, "c")
    d3 = np.array([device_readout(3, x) for x in xs])
    rec.check("brute-force satisfiability of chain(m, x) equals [sgn x = 1] for m ≤ 8 (all x)", agree_sat,
              f"{sum(2**m for m in ms)} formulas")
    rec.check("readout of D_m equals sgn x for m ≤ 8 (Theorem 12)", agree_dev)
    rec.check("chain(m, x) has 2m + 2 clauses and variables ≤ m",
              all(len(chain(m, x)) == 2 * m + 2 and max(v for c in chain(m, x) for v, _ in c) <= m
                  for m in range(1, 7) for x in itertools.product((0, 1), repeat=m)))
    rec.check("no sampled degree-2 device separates the m = 3 chain formulas", bool(np.all(margins <= 0)),
              f"max margin {margins.max():.3g} over 4000 devices")
    rec.check("D_3 separates them with margin 2", float(d3[even].min() - d3[~even].max()) == 2.0)
    evidence_tag(fig, "Evidence: exhaustive finite checks (b); random illustration (c); the theorems are analytical and Lean-formalized.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def lp_sign_rep(n, k):
    """Is there a multilinear polynomial of degree ≤ k with sgn(x)·p(x) ≥ 1 for all x ∈ {0,1}^n?"""
    xs = np.array(list(itertools.product((0, 1), repeat=n)), float)
    monos = [S for r in range(k + 1) for S in itertools.combinations(range(n), r)]
    Phi = np.array([[np.prod(x[list(S)]) if S else 1.0 for S in monos] for x in xs])
    s = np.array([(-1) ** int(x.sum()) for x in xs])
    A = -(s[:, None] * Phi)
    res = linprog(np.zeros(len(monos)), A_ub=A, b_ub=-np.ones(len(xs)), bounds=[(None, None)] * len(monos),
                  method="highs")
    return res.status == 0


def fig2(records):
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-threshold-degree-and-resources",
        title="Parity needs full interaction order; the resulting readout, round and bit-level bounds",
        statement="Lemma 3, Theorem 4; Theorem 14; Theorem 16; Theorem 17; Remark 15",
        evidence=["analytical", "finite-check"],
        parameters=dict(lp_n=list(range(1, 9)), lp_k=list(range(0, 9)), q_values=[2, 3, 5], d_values=[1, 2]),
        caption=(
            r"(a) Finite check of Theorem 4 by linear programming: for $n\le8$ and each degree bound $k$, "
            r"whether some multilinear polynomial $p$ of degree at most $k$ satisfies $\mathrm{sgn}(x)p(x)\ge1$ "
            r"on all of $\{0,1\}^n$. It exists exactly when $k\ge n$ (interaction order equals multilinear "
            r"degree, Section 2). (b) Theorem 14: after $r$ rounds of updates of degree at most $q$ and a readout "
            r"of degree $d$, a chain formula over $m+1$ variables is misclassified whenever $m>q^rd$; the curves "
            r"show $q^rd$. The case $q=5$ (dashed) is the Euler-step observation of Remark 15, which is "
            r"documentation and not a separate Lean theorem. (c) Theorem 16: the length-$N$ slice of "
            r"$\mathrm{SAT}_{\rm dense}$, $N=6(m+1)^2$, has threshold degree at least $\sqrt{N/6}-1$; PARITY has "
            r"threshold degree $n$ at every length yet lies in $\mathrm{P}_{\rm TM}$ (Theorem 17), so these are "
            r"bounds on a restricted resource and not on time."))
    fig, axs = plt.subplots(1, 3, figsize=(DOUBLE, 2.45), gridspec_kw=dict(width_ratios=[1, 1.05, 1.05]))
    ax = axs[0]
    ns, ks = list(range(1, 9)), list(range(0, 9))
    G = np.full((len(ks), len(ns)), np.nan)
    for j, n in enumerate(ns):
        for i, k in enumerate(ks):
            if k <= n:
                G[i, j] = lp_sign_rep(n, k)
    from matplotlib.colors import ListedColormap
    ax.imshow(G, origin="lower", cmap=ListedColormap([OI["lightgrey"], OI["blue"]]), vmin=0, vmax=1,
              extent=[0.5, 8.5, -0.5, 8.5], aspect="auto")
    ax.plot([0.5, 8.5], [0.5, 8.5], color=OI["black"], lw=0.6, ls=":")
    ax.set_xlabel(r"number of variables $n$")
    ax.set_ylabel(r"degree bound $k$")
    ax.text(6.3, 2.0, "infeasible\n" r"($k<n$)", fontsize=6.5, ha="center")
    ax.text(2.2, 6.6, "feasible at $k=n$\n($k>n$ not computed)", fontsize=5.8, ha="center", color=OI["grey"])
    panel_label(ax, "a")
    ax = axs[1]
    r = np.arange(0, 6)
    for q, c in zip([2, 3, 5], [OI["blue"], OI["green"], OI["orange"]]):
        for d, mk in zip([1, 2], ["o", "s"]):
            ax.semilogy(r, q**r * d, marker=mk, ms=3, lw=1.0, color=c, ls="--" if q == 5 else "-",
                        label=rf"$q={q}$, $d={d}$")
    ax.set_xlabel(r"nonlinear rounds $r$")
    ax.set_ylabel(r"$q^r d$ (failure once $m>q^rd$)")
    ax.legend(loc="upper left", fontsize=5.6, ncol=2)
    panel_label(ax, "b")
    ax = axs[2]
    m = np.arange(1, 60)
    N = 6 * (m + 1) ** 2
    ax.loglog(N, np.sqrt(N / 6) - 1, color=OI["blue"], lw=1.2, label=r"$\mathrm{SAT}_{\rm dense}$: $\geq\sqrt{N/6}-1$")
    nn = np.logspace(1, np.log10(N.max()), 50)
    ax.loglog(nn, nn, color=OI["vermillion"], lw=1.0, ls="--", label=r"PARITY $\in\mathrm{P_{TM}}$: $=n$")
    ax.set_xlabel(r"input length $N$")
    ax.set_ylabel("threshold degree")
    ax.legend(loc="upper left", fontsize=6.0)
    panel_label(ax, "c")
    fig.tight_layout(w_pad=1.0)
    feas = {(n, k): G[k, n - 1] for n in ns for k in ks if k <= n}
    rec.check("LP: strict sign representation of parity infeasible for all k < n ≤ 8", all(not v for (n, k), v in feas.items() if k < n))
    rec.check("LP: feasible at k = n for n ≤ 8", all(feas[(n, n)] for n in ns))
    # Lemma 3 directly: random order-k functions are orthogonal to sgn
    rng = np.random.default_rng(1)
    worst = 0.0
    for n in range(2, 8):
        xs = np.array(list(itertools.product((0, 1), repeat=n)))
        s = (-1) ** xs.sum(1)
        for k in range(n):
            g = np.zeros(len(xs))
            for _ in range(6):
                J = rng.choice(n, size=k, replace=False)
                table = rng.normal(size=2**k)
                idx = (xs[:, J] * (2 ** np.arange(k))).sum(1) if k else np.zeros(len(xs), int)
                g += table[idx]
            worst = max(worst, abs(np.sum(s * g)))
    rec.check("Lemma 3: Σ sgn·g = 0 for random order-k functions, k < n ≤ 7", worst < 1e-10, f"max |Σ| {worst:.1e}")
    rec.check("N = 6(m+1)² is the chain encoding length 3(m+1)(2m+2)", all(6 * (k + 1) ** 2 == 3 * (k + 1) * (2 * k + 2) for k in range(100)))
    evidence_tag(fig, "Evidence: (a) exact LP finite check; (b, c) plotted bounds from the theorems.")
    save(fig, OUT, rec.stem)
    records.append(rec)


STATEMENTS = {
    "L3": ("Lemma 3\nphase orthogonality", "lem:orth"),
    "T4": ("Theorem 4\nno threshold for parity\n(+ Lemma 2)", "thm:nothreshold"),
    "L6": ("Lemma 6\nchain semantics", "lem:chain"),
    "T7": ("Theorem 7\nchains defeat low order", "thm:chain"),
    "L8": ("Lemma 8\nclausewise order 1", "lem:clausewise"),
    "L10": ("Lemma 10\nquadrature / readout order\n(+ Lemma 2)", "lem:quad"),
    "T11": ("Theorem 11\nbounded degree fails", "thm:wave"),
    "T12": ("Theorem 12\nexact device $D_m$", "thm:tight"),
    "T14": ("Theorem 14\nnonlinear rounds\n(+ Lemma 2)", "thm:nonlinear"),
    "T16": ("Theorem 16\n" r"$\mathrm{SAT}_{\rm dense}$ threshold degree" "\n(+ Lemma 2)", "thm:dense"),
    "T17": ("Theorem 17\nPARITY in $\\mathrm{P_{TM}}$", "thm:parityP"),
    "L2": ("Lemma 2 (closure of interaction order), used where marked (+ Lemma 2)", "lem:closure"),
}
DEPS = [("L3", "T4"), ("T4", "T7"), ("L6", "T7"), ("L6", "L8"), ("L6", "L10"),
        ("L10", "T11"), ("T7", "T11"), ("L6", "T12"), ("L10", "T14"), ("T7", "T14"),
        ("L6", "T16"), ("T4", "T16"), ("T4", "T17")]
LEMMA2_USERS = ["T4", "L10", "T14", "T16"]
POS = {"L3": (0, 3.6), "L6": (0, 0.8), "T4": (3.3, 3.6), "L10": (3.3, 0.6), "L8": (3.3, -1.1),
       "T17": (6.6, 6.2), "T7": (6.6, 2.8), "T12": (3.3, -2.7), "T16": (9.9, 5.8), "T11": (9.9, 2.6),
       "T14": (9.9, 0.8), "L2": (8.6, -2.3)}


def fig3(records):
    entries, missing, files, commits, unchanged = check_theorem_map(PAPER)
    counts = {}
    for e in entries:
        counts[e["label"]] = counts.get(e["label"], 0) + 1
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F3", stem="fig3-statement-dependencies",
        title="Dependency structure of the manuscript's statements and their Lean 4 correspondence",
        statement="Proofs of Lemmas 2-10 and Theorems 4-17; Appendix A table",
        evidence=["formalized"],
        parameters=dict(theorem_map=f"pvnp/papers/{PAPER}/theorem-map.json", declarations=len(entries),
                        lean_files=files, source_commit=commits, pvnp_revision="cbbd6144d3be"),
        caption=(
            r"Each box is a numbered statement; an arrow $A\to B$ means the proof of $B$ in the manuscript cites "
            r"$A$; Lemma 2 (closure of interaction order) is cited by the four statements marked and is drawn "
            r"separately to keep the diagram legible. The count in each box is the number of Lean declarations mapped to that statement in the "
            r"repository's \texttt{theorem-map.json} (54 in total, in \texttt{PVNP.InterferenceOrder}, "
            r"\texttt{PVNP.CubeInterface} and \texttt{SATVerifier}); all were found in the Lean sources of the "
            r"read-only PVNP clone, and those files are byte-identical to the manuscript's source commit "
            r"962fade. The kernel build and axiom audit are the manuscript's cited workflow run "
            r"48685048068 and were not rerun here. Formal verification establishes the stated "
            r"implications about the device class; it carries no time lower bound (Theorem 17)."))
    rec.check(f"all {len(entries)} declarations of theorem-map.json exist in the pinned PVNP sources", not missing,
              f"missing: {missing}" if missing else f"{len(entries)}/{len(entries)} found")
    rec.check("listed Lean files unchanged between source commit 962fade and the pinned clone",
              all(v is True for v in unchanged.values()), str({k[:7]: v for k, v in unchanged.items()}))
    rec.check("every statement in the diagram has at least one mapped declaration",
              all(counts.get(lab, 0) > 0 for _, lab in STATEMENTS.values()))
    nodes = {}
    for k, (lab, key) in STATEMENTS.items():
        thm = k.startswith("T")
        nodes[k] = dict(xy=POS[k], label=lab + f"\n[{counts.get(key, 0)} Lean decl.]",
                        fc="#FFF3DC" if thm else "white", ec=OI["orange"] if thm else OI["blue"], lw=0.9, fs=6.0)
    edges = [(a, b, dict(src_side="bottom", dst_side="left", rad=0.25)) if (a, b) == ("L6", "T12") else (a, b) for a, b in DEPS]
    nodes["L2"].update(fc=OI["lightgrey"], ec=OI["grey"])
    fig, ax = plt.subplots()
    draw_dag(ax, nodes, edges, fontsize=6.0, unit=0.52)
    evidence_tag(fig, "Evidence: statement dependencies read from the manuscript proofs; Lean correspondence from theorem-map.json (no kernel run here).")
    save(fig, OUT, rec.stem)
    records.append(rec)


NOTES = dict(
    contribution=(
        "A coherent clause-superposition device (clause fields, a linear map, a real polynomial readout "
        "of the mode quadratures, a threshold) whose readout polynomial has degree $d<m$ misclassifies a "
        "Tseitin chain formula over $m+1$ variables; degree $m$ suffices (exact); after $r$ rounds of degree-$q$ "
        "updates failure follows once $q^rd<m$; and the dense-CNF slice of length $N=6(m+1)^2$ has threshold "
        "degree at least $\\sqrt{N/6}-1$. Mechanism: orthogonality of low-order functions to the parity "
        "character (the Minsky-Papert parity theorem). All statements are Lean 4-verified in the PVNP "
        "repository."),
    assumptions=[
        "Exact (zero-error) threshold readouts; a fixed device for all formulas or for the chain family.",
        "Figures: $m\\le8$ for brute force; $n\\le8$ for the LP check; random devices with three modes and seed 20270112.",
    ],
    scope=[
        "No time lower bound: PARITY is in $\\mathrm{P_{TM}}$ and has maximal threshold degree (Theorem 17).",
        "Device families whose degree grows with the input are not excluded; bounded-error readouts are not treated.",
        "Nothing here bears on $\\mathrm{P_{TM}}\\neq\\mathrm{NP_{TM}}$; obligation I-2 remains open.",
        "Lean verification establishes the formal statements only; it implies no physical realisability.",
    ],
    formal=("54 declarations listed in \\texttt{pvnp/papers/readout-degree-coherent-sat-devices/theorem-map.json} "
            "(read-only clone of rickyjreyes/pvnp at cbbd614); sources identical to source commit 962fade. "
            "Cited CI run 48685048068; not rerun."),
)


def build():
    records = []
    fig1(records)
    fig2(records)
    fig3(records)
    write_records(HERE, AIXIV, records)
    render(HERE, AIXIV, records, NOTES)
    return records


if __name__ == "__main__":
    for r in build():
        print(r.figure_id, r.status, [(c.name, c.passed, c.detail) for c in r.checks])
