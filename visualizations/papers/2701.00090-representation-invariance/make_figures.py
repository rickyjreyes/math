"""Figures for aiXiv:2701.00090 (v1).

Representation invariance, resource transfer and confinement (Theorems 4-21, tagged [U]
unconditional, [E] equivalence with P_TM ≠ NP_TM or SAT_dense ∉ P/poly, [R] restricted model).
Figures: the statement map with tags read from the LaTeX source, exhaustive cube-interface
distributions (Theorems 6, 16), the mesh separator bound and vacuity principle (Theorems 13-14),
and energy barriers of local versus complete codes (Theorems 18-19).  Lean: PVNP modules
(read-only clone).
"""
import heapq
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

from common.style import OI, DOUBLE, FigureRecord, save, panel_label, evidence_tag, write_records  # noqa: E402
from common.dag import draw_dag  # noqa: E402
from common.readme import render  # noqa: E402
from common.pvnp import check_theorem_map  # noqa: E402
from common.lean_check import pvnp_root  # noqa: E402

AIXIV = "2701.00090"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
PAPER = "representation-invariant-obstructions"

THMS = [  # (number, label, short title, section)
    (4, "thm:reductions", "reductions on\nnative machines", 4), (5, "thm:invsep", "invariance-\nseparation", 4),
    (6, "thm:noninv", "interface and order\nnot invariant", 4), (7, "thm:transfer", "transfer\ncriterion", 5),
    (8, "thm:dichotomy", "confinement\ndichotomy", 5), (9, "thm:branches", "both branches\noccur", 5),
    (10, "thm:four", "four properties,\noptimal cost", 5), (11, "thm:lattice", "zero lattice cost,\ndimension", 5),
    (12, "thm:classes", "class dichotomy\nand edges", 5), (13, "thm:mesh", "mesh separator\nbound", 6),
    (14, "thm:vacuity", "vacuity\nprinciple", 6), (15, "thm:meshedges", "edges and\nnon-vacuity", 6),
    (16, "thm:cube", "maximality, duality,\nlargeness", 7), (17, "thm:cubegrowth", "decider-independent\nI-32", 7),
    (18, "thm:sweep", "sweep\ntheorem", 8), (19, "thm:complete", "non-local\ncontrast", 8),
    (20, "thm:core", "obligation\ncore", 9), (21, "thm:graph", "obstruction graph\n(conjunction)", 9),
]
DEPS = [(4, 5), (4, 6), (7, 8), (7, 10), (9, 10), (4, 11), (9, 12), (13, 14), (16, 17)]
SECTION = {4: "Section 4\nrepresentation\ninvariance", 5: "Section 5\nresource transfer", 6: "Section 6\ngeometric\nconfinement",
           7: "Section 7\ncube interface,\nnatural proofs", 8: "Section 8\nlocality", 9: "Section 9\nobligation core"}


def tags_from_source():
    """Read the [U]/[E]/[R]/[C] tags of each theorem environment from main.tex."""
    txt = (Path(pvnp_root()) / "pvnp" / "papers" / PAPER / "main.tex").read_text()
    out = {}
    for m in re.finditer(r"\\begin\{theorem\}(.*?)\\end\{theorem\}", txt, flags=re.S):
        body = m.group(1)
        lab = re.search(r"\\label\{(thm:[\w]+)\}", body)
        if lab:
            out[lab.group(1)] = sorted(set(re.findall(r"\\tag([UERC])\b", body)), key="UERC".index)
    return out


def fig1(records):
    tags = tags_from_source()
    entries, missing, files, commits, unchanged = check_theorem_map(PAPER)
    counts = {}
    for e in entries:
        counts[e["label"]] = counts.get(e["label"], 0) + 1
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-statement-map",
        title="Statement map: Theorems 4-21 by section, with statement types and Lean correspondence",
        statement="Theorems 4-21; tags [U]/[E]/[R]/[C] of Section 1; Appendix A",
        evidence=["formalized"],
        parameters=dict(theorem_map=f"pvnp/papers/{PAPER}/theorem-map.json", declarations=len(entries),
                        lean_files=files, source_commit=commits, pvnp_revision="cbbd6144d3be"),
        caption=(
            r"Each box is one theorem, placed in the row of its section. The bracketed types are read from the "
            r"theorem environments of the LaTeX source: [U] unconditional, [E] an equivalence one side of which "
            r"is $\mathrm{P_{TM}}\neq\mathrm{NP_{TM}}$ or $\mathrm{SAT}_{\rm dense}\notin\mathrm{P/poly}$ (proved as an "
            r"equivalence, neither side asserted), [R] a restricted model class; several theorems have parts "
            r"of different types, and Theorem 21 is a conjunction of cited results. Fill colour repeats the "
            r"type (orange if any part is [E], green for [R], blue for purely [U], grey for the conjunction). "
            r"Arrows show the citations in the printed proofs; Theorem 21's conjuncts are listed in its box "
            r"rather than drawn. Counts are the Lean declarations mapped to each theorem in "
            r"\texttt{theorem-map.json} (" + str(len(entries)) + r" in total, all found in the read-only PVNP "
            r"clone, whose files equal the manuscript's source commit 962fade; the kernel build is the "
            r"manuscript's cited CI run, not rerun here). No statement resolves P versus NP."))
    rec.check(f"all {len(entries)} declarations of theorem-map.json exist in the pinned PVNP sources", not missing,
              f"missing: {missing}" if missing else f"{len(entries)}/{len(entries)} found")
    rec.check("listed Lean files unchanged between source commit 962fade and the pinned clone",
              all(v is True for v in unchanged.values()), str({k[:7]: v for k, v in unchanged.items()}))
    rec.check("a tag or conjunction status was read for each of the 18 theorems",
              all(lab in tags for _, lab, _, _ in THMS), f"{sum(lab in tags for _, lab, _, _ in THMS)}/18")
    rec.check("every theorem has at least one mapped Lean declaration", all(counts.get(lab, 0) > 0 for _, lab, _, _ in THMS))
    nodes = {}
    POS = {4: (2, 0), 5: (4.6, 0), 6: (7.2, 0),
           7: (2, -1.7), 10: (4.6, -1.7), 11: (7.2, -1.7), 8: (2, -3.4), 9: (4.6, -3.4), 12: (7.2, -3.4),
           13: (2, -5.0), 14: (4.6, -5.0), 15: (7.2, -5.0), 16: (2, -6.5), 17: (4.6, -6.5),
           18: (2, -8.0), 19: (4.6, -8.0), 20: (2, -9.5), 21: (5.3, -9.5)}
    ROWY = {4: 0, 5: -2.55, 6: -5.0, 7: -6.5, 8: -8.0, 9: -9.5}
    for num, lab, title, sec in THMS:
        t = tags.get(lab, [])
        if num == 21:
            ttxt, fc, ec = "[conjunction]", OI["lightgrey"], OI["grey"]
            title = "obstruction graph: conjunction of\nThms 5(3), 6, 7, 8(1), 9, 11, 12(4)"
        else:
            ttxt = "".join(f"[{x}]" for x in t) or "[untagged]"
            if "E" in t:
                fc, ec = "#FDE8CF", OI["orange"]
            elif "R" in t:
                fc, ec = "#D4EFE6", OI["green"]
            else:
                fc, ec = "#DCEBF7", OI["blue"]
        nodes[num] = dict(xy=POS[num], fc=fc, ec=ec, lw=0.9, fs=5.9,
                          label=f"Theorem {num} {ttxt}\n{title}\n({counts.get(lab, 0)} Lean decl.)")
    for sec, y in ROWY.items():
        nodes[f"S{sec}"] = dict(xy=(-0.6, y), label=SECTION[sec], fc="white", ec="white", lw=0, fs=6.0,
                                tc=OI["grey"])
    edges = []
    for a, b in DEPS:
        if (a, b) == (4, 6):
            edges.append((a, b, dict(src_side="top", dst_side="top", rad=-0.2)))
        else:
            edges.append((a, b))
    fig, ax = plt.subplots()
    draw_dag(ax, nodes, edges, fontsize=5.9, unit=0.5, extra=[(1.0, 8.0, 0.0, 1.15)])
    evidence_tag(fig, "Evidence: statement types from the LaTeX source; dependencies from printed proofs; Lean correspondence from theorem-map.json.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def directed_boundary(n):
    """B→(f) for every f: {0,1}^n → {0,1} (truth tables indexed by integers)."""
    nfun = 2 ** (2**n)
    F = ((np.arange(nfun, dtype=np.int64)[:, None] >> np.arange(2**n)) & 1).astype(np.int8)
    x = np.arange(2**n)
    B = np.zeros(nfun, dtype=np.int64)
    for i in range(n):
        B += (F != F[:, x ^ (1 << i)]).sum(1)
    return F, B


def fig2(records):
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-cube-interface-distributions",
        title="Directed cube boundary B→(f) over all Boolean functions on n ≤ 4 bits",
        statement="Definition 3; Theorem 6; Theorem 16(1)-(3)",
        evidence=["finite-check"],
        parameters=dict(n_values=[2, 3, 4], functions=[16, 256, 65536]),
        caption=(
            r"Exhaustive distribution of $B^{\to}(f)=\sum_i|\{x:f(x)\neq f(\mathrm{flip}_ix)\}|$ over all $2^{2^n}$ "
            r"functions on $n$ bits, $n=2,3,4$. PARITY attains the maximum $n2^n$ (Theorem 16(1)); firstBit has "
            r"$B^{\to}=2^n$ (Theorem 6, which shows that the two languages are polynomial-time equivalent although "
            r"one exceeds the interface threshold $2^n$ and the other does not). Each distribution is symmetric "
            r"about $n2^{n-1}$ because $B^{\to}(f)+B^{\to}(f\oplus\mathrm{PARITY}_n)=n2^n$ (duality, Theorem 16(2)), and the "
            r"shaded mass $B^{\to}(f)\ge2^n$ is at least one half for $n\ge2$ (largeness, Theorem 16(3)). Since "
            r"PARITY lies in $\mathrm{P_{TM}}$ and in P/poly, the property is not useful against P/poly (Theorem "
            r"16(4)). The histograms are a finite check for small $n$; the theorems hold for all $n$."))
    fig, axs = plt.subplots(1, 3, figsize=(DOUBLE, 2.35))
    stats = {}
    for ax, n in zip(axs, [2, 3, 4]):
        F, B = directed_boundary(n)
        x = np.arange(2**n)
        parity = np.array([bin(v).count("1") % 2 for v in x], np.int8)
        fb = ((x >> 0) & 1).astype(np.int8)          # first bit = bit 0 of the index
        idx_par = int(sum(int(b) << k for k, b in enumerate(parity)))
        idx_fb = int(sum(int(b) << k for k, b in enumerate(fb)))
        vals, cnt = np.unique(B, return_counts=True)
        big = vals >= 2**n
        ax.bar(vals[~big], cnt[~big] / cnt.sum(), width=1.6, color=OI["grey"], label=r"$B^{\to}<2^n$")
        ax.bar(vals[big], cnt[big] / cnt.sum(), width=1.6, color=OI["blue"], label=r"$B^{\to}\geq2^n$")
        ax.axvline(n * 2**n, color=OI["vermillion"], lw=0.9, ls="--")
        ax.axvline(2**n, color=OI["orange"], lw=0.9, ls=":")
        ymax = (cnt / cnt.sum()).max()
        ax.text(n * 2**n, ymax * 1.02, "PARITY", color=OI["vermillion"], fontsize=6.2, ha="right", va="bottom")
        ax.text(2**n + 0.04 * n * 2**n, ymax * 1.14, "firstBit", color=OI["orange"], fontsize=6.2, ha="left", va="bottom")
        ax.set_ylim(0, ymax * 1.3)
        ax.set_xlabel(r"$B^{\to}(f)$")
        ax.set_title(rf"$n={n}$: all {2**(2**n)} functions", fontsize=7.5, pad=3)
        if n == 2:
            ax.set_ylabel("fraction of functions")
            ax.legend(loc="center left", fontsize=5.8, bbox_to_anchor=(0.0, 0.62))
        panel_label(ax, "abc"[n - 2])
        twist = B + B[np.array([int(sum(int(b) << k for k, b in enumerate(row ^ parity))) for row in F[: min(len(F), 4096)]])] \
            if n < 4 else None
        full = B[: len(B)] + B[np.arange(len(B)) ^ idx_par]
        stats[n] = dict(max=int(B.max()), par=int(B[idx_par]), fb=int(B[idx_fb]), frac=float(cnt[big].sum() / cnt.sum()),
                        dual=bool(np.all(full == n * 2**n)))
        del twist
    fig.tight_layout(w_pad=1.0)
    rec.check("B→(PARITY_n) = n2^n is the maximum (n = 2, 3, 4)", all(s["par"] == n * 2**n == s["max"] for n, s in stats.items()))
    rec.check("B→(firstBit_n) = 2^n (n = 2, 3, 4)", all(s["fb"] == 2**n for n, s in stats.items()))
    rec.check("duality B→(f) + B→(f ⊕ PARITY) = n2^n for every f", all(s["dual"] for s in stats.values()))
    rec.check("largeness: fraction with B→ ≥ 2^n is ≥ 1/2", all(s["frac"] >= 0.5 for s in stats.values()),
              ", ".join(f"n={n}: {s['frac']:.3f}" for n, s in stats.items()))
    rec.check("CubeExcess(PARITY) witnessed at n = 2 (8 > 4)", stats[2]["par"] == 8)
    evidence_tag(fig, "Evidence: exhaustive enumeration for n ≤ 4 (finite check of Lean-verified theorems).")
    save(fig, OUT, rec.stem)
    records.append(rec)


def separator(signs, h):
    """H¹-length of the sign interface of a cell-constant field inside box [0, L)², L = k h.
    `signs` has shape (k+1, k+1): cells (i, j) for i, j ∈ {−1, …, k−1} (index 0 is the ring of cells left/below)."""
    k = signs.shape[0] - 1
    vert = (signs[1:, 1:] != signs[:-1, 1:]).sum()      # lines x = i h, i = 0..k-1, each cell edge of length h in [0, L)
    horz = (signs[1:, 1:] != signs[1:, :-1]).sum()
    return h * (vert + horz), k


def bottleneck(E, n):
    """Minimax energy over single-flip paths from 0…0 to 1…1 (Dijkstra on the hypercube)."""
    start, goal = 0, 2**n - 1
    best = np.full(2**n, np.iinfo(np.int64).max, dtype=np.int64)
    best[start] = E[start]
    pq = [(int(E[start]), start)]
    while pq:
        b, u = heapq.heappop(pq)
        if u == goal:
            return b
        if b > best[u]:
            continue
        for i in range(n):
            v = u ^ (1 << i)
            nb = max(b, int(E[v]))
            if nb < best[v]:
                best[v] = nb
                heapq.heappush(pq, (nb, v))
    return None


def energies(n, checks):
    X = ((np.arange(2**n)[:, None] >> np.arange(n)) & 1).astype(np.int8)
    E = np.zeros(2**n, dtype=np.int64)
    for a, b in checks:
        E += (X[:, a] != X[:, b])
    return E


def fig3(records):
    rng = np.random.default_rng(20270190)
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F3", stem="fig3-confinement-and-locality",
        title="Confinement caps the decision interface polynomially; locality caps energy barriers",
        statement="Theorem 13 (mesh separator bound); Theorem 14 (vacuity); Theorem 18 (sweep); Theorem 19 (non-local contrast)",
        evidence=["analytical", "finite-check", "illustrative"],
        parameters=dict(L=1.0, k_range=[1, 40], random_fields_per_k=20, seed=20270190, vacuity=dict(Q="n^2", gamma=1, c0=1),
                        codes=["1D chain n<=16", "2D grid L<=4", "complete ordered pairs n<=12"]),
        caption=(
            r"(a) Theorem 13: interface length $\mathrm{sep}(L,\psi)$ of cell-constant fields with spacing $h=L/k$ "
            r"in the box $[0,L)^2$ ($L=1$), for the checkerboard (which crosses every grid line) and for random "
            r"sign patterns (20 per $k$, seed 20270190), against the bound $2(\lfloor L/h\rfloor+1)L$. (b) Theorem 14, "
            r"illustrated with box side and inverse spacing $Q(n)=n^2$: the mesh bound $2(Q^2+1)Q$ is polynomial, so "
            r"any growth requirement $c_0 2^{\gamma n}$ (here $c_0=\gamma=1$) eventually exceeds it; Growth can then "
            r"hold only if the class has no decider at all. (c) Theorems 18-19: minimum over single-flip paths "
            r"of the maximum energy between the two codewords of repetition codes, computed exactly by a "
            r"bottleneck search over all $2^n$ configurations. Nearest-neighbour checks on a chain ($D=0$) and "
            r"an $L\times L$ grid ($D=1$) stay below the sweep bounds $(r+1)qL^D$ (4 and $8L$); solid lines with markers are computed values. The complete code with "
            r"an equality check on every ordered pair reaches at least $\lfloor n/2\rfloor\lceil n/2\rceil$ (Theorem 19); since both orders of a pair are checks, the computed barrier is exactly $2\lfloor n/2\rfloor\lceil n/2\rceil$, consistent with that lower bound."))
    fig, axs = plt.subplots(1, 3, figsize=(DOUBLE, 2.5))
    ax = axs[0]
    ks = np.arange(1, 41)
    L = 1.0
    cb, rnd_mean, rnd_max = [], [], []
    ok13 = True
    for k in ks:
        h = L / k
        I, J = np.meshgrid(np.arange(-1, k), np.arange(-1, k), indexing="ij")
        s_cb, _ = separator(((I + J) % 2).astype(int), h)
        cb.append(s_cb)
        vals = [separator(rng.integers(0, 2, size=(k + 1, k + 1)), h)[0] for _ in range(20)]
        rnd_mean.append(np.mean(vals))
        rnd_max.append(np.max(vals))
        ok13 &= max(s_cb, max(vals)) <= 2 * (np.floor(L / h + 1e-12) + 1) * L + 1e-12
    ax.plot(ks, 2 * (ks + 1) * L, color=OI["black"], lw=1.0, ls="--", label=r"bound $2(\lfloor L/h\rfloor+1)L$")
    ax.plot(ks, cb, "o", ms=2.2, color=OI["vermillion"], label="checkerboard")
    ax.plot(ks, rnd_mean, color=OI["blue"], lw=1.0, label="random signs (mean)")
    ax.fill_between(ks, rnd_mean, rnd_max, color=OI["blue"], alpha=0.2, lw=0)
    ax.set_xlabel(r"cells per side $k=L/h$")
    ax.set_ylabel(r"$\mathrm{sep}(L,\psi)$, $L=1$")
    ax.legend(loc="upper left", fontsize=5.8)
    panel_label(ax, "a")
    ax = axs[1]
    n = np.arange(1, 80)
    Q = n.astype(float) ** 2
    ax.semilogy(n, 2 * (Q**2 + 1) * Q, color=OI["black"], lw=1.1, label=r"mesh bound $2(Q^2+1)Q$, $Q=n^2$")
    ax.semilogy(n, 2.0**n, color=OI["vermillion"], lw=1.1, ls="--", label=r"growth $c_0 2^{\gamma n}$")
    cross = int(n[np.argmax(2.0**n > 2 * (Q**2 + 1) * Q)])
    ax.axvline(cross, color=OI["grey"], lw=0.6, ls=":")
    ax.text(cross + 1.5, 1e20, rf"$n={cross}$", fontsize=6.5, color=OI["grey"])
    ax.set_xlabel(r"input length $n$")
    ax.set_ylabel("interface length")
    ax.legend(loc="lower right", fontsize=5.8)
    panel_label(ax, "b")
    ax = axs[2]
    chain, grid, comp = {}, {}, {}
    for m in range(2, 17):
        chain[m] = bottleneck(energies(m, [(i, i + 1) for i in range(m - 1)]), m)
    for Lg in range(2, 5):
        m = Lg * Lg
        idx = lambda a, b: a * Lg + b  # noqa: E731
        ch = [(idx(a, b), idx(a + 1, b)) for a in range(Lg - 1) for b in range(Lg)] + \
             [(idx(a, b), idx(a, b + 1)) for a in range(Lg) for b in range(Lg - 1)]
        grid[m] = (bottleneck(energies(m, ch), m), Lg)
    for m in range(2, 13):
        comp[m] = bottleneck(energies(m, [(a, b) for a in range(m) for b in range(m) if a != b]), m)
    ax.semilogy(list(chain), list(chain.values()), "o-", ms=2.5, color=OI["blue"], lw=1.0, label="chain")
    ax.semilogy(list(chain), [4] * len(chain), color=OI["blue"], lw=0.7, ls=":", label="chain bound 4")
    ax.semilogy(list(grid), [v[0] for v in grid.values()], "s-", ms=2.5, color=OI["green"], lw=1.0, label=r"$L\times L$ grid")
    ax.semilogy(list(grid), [8 * v[1] for v in grid.values()], color=OI["green"], lw=0.7, ls=":", label=r"grid bound $8L$")
    ax.semilogy(list(comp), list(comp.values()), "^-", ms=2.5, color=OI["vermillion"], lw=1.0, label="complete code")
    mm = np.arange(2, 13)
    ax.semilogy(mm, (mm // 2) * (mm - mm // 2), color=OI["vermillion"], lw=0.7, ls="--", label=r"$\lfloor n/2\rfloor\lceil n/2\rceil$")
    ax.set_xlabel(r"variables $n$")
    ax.set_ylabel("energy barrier")
    ax.legend(loc="upper left", fontsize=5.4, ncol=2, columnspacing=0.8, handlelength=1.6)
    ax.set_ylim(0.7, 3000)
    ax.set_xticks([2, 4, 8, 12, 16])
    panel_label(ax, "c")
    fig.tight_layout(w_pad=0.9)
    rec.check("Theorem 13: every sampled cell-constant field obeys sep ≤ 2(⌊L/h⌋+1)L (k ≤ 40)", bool(ok13))
    rec.check("checkerboard separator equals 2kL (all k grid lines of each direction inside [0, L))",
              all(abs(c - 2 * k * L) < 1e-9 for c, k in zip(cb, ks)))
    rec.check("chain barriers ≤ sweep bound (r+1)q = 4", all(v <= 4 for v in chain.values()), str(set(chain.values())))
    rec.check("grid barriers ≤ sweep bound (r+1)qL = 8L", all(v[0] <= 8 * v[1] for v in grid.values()),
              str({v[1]: v[0] for v in grid.values()}))
    rec.check("complete-code barriers ≥ ⌊n/2⌋⌈n/2⌉ (Theorem 19)", all(v >= (m // 2) * (m - m // 2) for m, v in comp.items()),
              str(comp))
    rec.check("complete-code barrier equals 2⌊n/2⌋⌈n/2⌉ (ordered pairs), n ≤ 12", all(v == 2 * (m // 2) * (m - m // 2) for m, v in comp.items()))
    evidence_tag(fig, "Evidence: (a, c) exact finite computations; (b) illustrative growth comparison; the theorems are Lean-verified.")
    save(fig, OUT, rec.stem)
    records.append(rec)


NOTES = dict(
    contribution=(
        "An analysis, verified in Lean 4, of when a lower bound in one representation of computation "
        "transfers to Turing-machine time. Invariant separating properties, complete representations "
        "with a superpolynomial SAT lower bound, and several model-class exclusions are each equivalent "
        "to $\\mathrm{P_{TM}}\\neq\\mathrm{NP_{TM}}$ ([E]); unconditional obstructions ([U]) show that the "
        "programme's interface and interaction-order measures are not invariant and are maximal in "
        "$\\mathrm{P_{TM}}$, that confinement caps the decision interface polynomially, and that locality caps "
        "energy barriers sublinearly in fixed dimension."),
    assumptions=[
        "Native single-tape machines with first-answer semantics; $\\mathrm{SAT}_{\\rm dense}$ and the repository's Cook-Levin theorem.",
        "Figures: exhaustive enumeration for $n\\le4$ (F2); $L=1$, $k\\le40$ and seeded random fields, illustrative $Q(n)=n^2$, repetition codes with $n\\le16$ (F3).",
    ],
    scope=[
        "Every statement is a theorem; none resolves P versus NP. [E] statements assert neither side of the equivalence.",
        "Obligations I-2, I-16 and I-32 remain open.",
        "Lean verification establishes the formal statements; it carries no physical validation of any proposed device.",
    ],
    formal=("123 declarations in \\texttt{pvnp/papers/representation-invariant-obstructions/theorem-map.json} "
            "(read-only clone at cbbd614); sources identical to source commit 962fade; cited CI run 48685048068, not rerun."),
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
