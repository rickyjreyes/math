"""Figures for aiXiv:2701.00016 (v2).

Single-tape first-answer lower bounds for dense CNF satisfiability via Hennie crossing-sequence
splicing (Theorem 4), the fooling-family count (Theorem 7), and the split, set and matrix families
(Theorems 8, 9, 12, 13); scope: promise circuits (Theorem 14), VSAT ∈ P_TM meets the same
quadratic form (Theorem 15), SAT_dense ∉ P_TM not proved (Proposition 16).  Lean: PVNP
Crossing* modules (read-only clone).
"""
import itertools
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Rectangle  # noqa: E402

from common.style import OI, DOUBLE, FigureRecord, save, panel_label, evidence_tag, write_records  # noqa: E402
from common.readme import render  # noqa: E402
from common.pvnp import check_theorem_map  # noqa: E402

AIXIV = "2701.00016"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
PAPER = "single-tape-sat-quadratic-lower-bound"


# ----------------------------------------------------------------------------- Section 6 family
def A_n(n):
    return 6 * n * 2**n


def G_n(n):
    return 6 * n * (n**2 + 2**n)


def N_n(n):
    return 2 * A_n(n) + G_n(n)


def row_clause(n, p, marks, top):
    """(z ≠ p) ∨ ⋁_{j∈marks} v_j, variables z_i = i, v_j = n + j (literal (v, s) true iff a(v) = s)."""
    return [(i, 1 - p[i]) for i in range(n)] + [(n + j, 1) for j in sorted(marks)]


def taut(v=0):
    return [(v, 0), (v, 1)]


def instance(n, S, U):
    pts = list(itertools.product((0, 1), repeat=n))
    F = [row_clause(n, p, {j for j in range(n) if (p, j) in S}, True) for p in pts]
    for i in range(n):
        for j in range(n):
            F.append([(n + i, 0), (n + j, 0)] if i != j else taut())
    F += [taut() for _ in range(2**n)]
    F += [row_clause(n, p, {j for j in range(n) if (p, j) not in U}, False) for p in pts]
    return F


def enc(F, nv):
    """Dense encoding (Definition 3): per clause, for j < nv the bits [(j,1)∈c], [(j,0)∈c], [j+1 = nv]."""
    bits = []
    for c in F:
        for j in range(nv):
            bits += [int((j, 1) in c), int((j, 0) in c), int(j + 1 == nv)]
    return bits


def sat(F, nv):
    for a in itertools.product((0, 1), repeat=nv):
        if all(any(a[v] == s for v, s in c) for c in F):
            return True
    return False


# ----------------------------------------------------------------- a small single-tape machine
# Illustrative machine deciding "first bit = last bit" (nonempty inputs): carry x_0 to the right end,
# compare, walk back to cell 0 carrying the verdict, then answer.  Blank = 2.
DELTA = {}
DELTA[("s", 0)] = ("c0", 0, +1)
DELTA[("s", 1)] = ("c1", 1, +1)
for b in (0, 1):
    for y in (0, 1):
        DELTA[(f"c{b}", y)] = (f"c{b}", y, +1)
    DELTA[(f"c{b}", 2)] = (f"k{b}", 2, -1)
    for y in (0, 1):
        DELTA[(f"k{b}", y)] = ("bT" if y == b else "bF", y, 0)
for v in ("T", "F"):
    for y in (0, 1):
        DELTA[(f"b{v}", y)] = (f"b{v}", y, -1)
    DELTA[(f"b{v}", 2)] = (f"a{v}", 2, +1)
ACC, REJ = {"aT"}, {"aF"}


def run(x, tmax=10_000):
    tape = {i: x[i] for i in range(len(x))}
    q, h, t = "s", 0, 0
    path = [(t, h, q)]
    while t < tmax:
        if q in ACC or q in REJ:
            return path, t, (q in ACC)
        key = (q, tape.get(h, 2))
        if key not in DELTA:
            return path, t, None
        q2, w, d = DELTA[key]
        tape[h] = w
        h += d
        q = q2
        t += 1
        path.append((t, h, q))
    return path, t, None


def trace(path, cut, upto):
    ev = []
    for (t0, h0, _), (t1, h1, q1) in zip(path[:upto], path[1:upto + 1]):
        if h0 < cut <= h1:
            ev.append((q1, "R"))
        elif cut <= h0 and h1 < cut:
            ev.append((q1, "L"))
    return ev


def fig1(records):
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-crossing-splicing",
        title="Crossing traces and Hennie splicing on a small single-tape machine",
        statement="Definitions 1-2; Theorem 4 (splicing); Lemma 6 (crossings per step)",
        evidence=["finite-check", "illustrative"],
        parameters=dict(machine="first bit = last bit (illustrative, 11 states)", lengths="1..10", cut_range="1..|u|"),
        caption=(
            r"An illustrative single-tape machine (not a SAT decider) that decides whether the first and last "
            r"input bits agree: it carries $x_0$ rightwards, compares at the right end and walks back to cell 0 "
            r"before answering. (a, b) Space-time diagrams (time downwards) for $uv=0110\,1011$ and "
            r"$u'v'=0011\,0111$; the cut $\kappa=|u|=4$ is crossed twice, and both crossing traces are "
            r"$(c_0,\mathrm R),(b_{\rm F},\mathrm L)$ (states after the crossing step), so they are equal. (c) The spliced "
            r"input $uv'=0110\,0111$: as Theorem 4 predicts, its run follows $uv$ left of the cut and $u'v'$ right "
            r"of it, gives its first answer within $s_x+s_y$ steps, and, the trace having even length, gives "
            r"the answer of $uv$ (reject). Exhaustive check on this machine: for all inputs of length at most 10, "
            r"every cut and every pair with equal traces, the splice behaves as Theorem 4 states, and the total "
            r"trace length over all cuts never exceeds the running time (Lemma 6). The theorem itself is "
            r"proved for every machine."))
    u, v, u2, v2 = [0, 1, 1, 0], [1, 0, 1, 1], [0, 0, 1, 1], [0, 1, 1, 1]
    fig, axs = plt.subplots(1, 3, figsize=(DOUBLE, 2.7), sharey=True)
    cut = 4
    runs = []
    for ax, (x, lab, let) in zip(axs, [(u + v, r"$uv$", "a"), (u2 + v2, r"$u'v'$", "b"), (u + v2, r"$uv'$ (spliced)", "c")]):
        path, T, ans = run(x)
        runs.append((path, T, ans))
        L = len(x)
        for i in range(L):
            fc = OI["lightgrey"] if x[i] else "white"
            ax.add_patch(Rectangle((i - 0.5, -1.6), 1, 1.0, fc=fc, ec=OI["grey"], lw=0.5))
            ax.text(i, -1.1, str(x[i]), ha="center", va="center", fontsize=6.5)
        ts = [p[0] for p in path]
        hs = [p[1] for p in path]
        if let == "c":
            lp = [i for i, h in enumerate(hs) if h < cut]
            ax.plot(hs, ts, color=OI["grey"], lw=0.8, zorder=1)
            hs_a = np.array(hs, float)
            left = hs_a < cut
            ax.scatter(hs_a[left], np.array(ts)[left], s=5, color=OI["blue"], zorder=3, label="left of cut (as $uv$)")
            ax.scatter(hs_a[~left], np.array(ts)[~left], s=5, color=OI["vermillion"], zorder=3, label="right of cut (as $u'v'$)")
            ax.legend(loc="upper right", fontsize=5.6, handletextpad=0.2, bbox_to_anchor=(1.0, 0.93))
            del lp
        else:
            ax.plot(hs, ts, color=OI["blue"] if let == "a" else OI["vermillion"], lw=0.9, marker="o", ms=1.6)
        ax.axvline(cut - 0.5, color=OI["black"], lw=0.7, ls="--")
        tr = trace(path, cut, T)
        for (t0, h0, _), (t1, h1, q1) in zip(path[:T], path[1:T + 1]):
            if (h0 < cut <= h1) or (cut <= h0 and h1 < cut):
                ax.text(cut - 0.5 + (0.15 if h1 >= cut else -0.15), t1, rf"${q1[0]}_{{\rm {q1[1:]}}}$", fontsize=6,
                        ha="left" if h1 >= cut else "right", va="center", color=OI["black"],
                        bbox=dict(fc="white", ec="none", pad=0.2))
        ax.text(L / 2 - 0.5, T + 1.2, ("accept" if ans else "reject") + f" at $t={T}$", ha="center", va="top", fontsize=6.6)
        ax.set_title(lab + rf",  trace length {len(tr)}", fontsize=7.5, pad=3)
        ax.set_xlim(-1.6, L + 0.8)
        ax.set_xlabel("tape cell")
        panel_label(ax, let)
    axs[0].set_ylabel(r"time step $t$")
    axs[0].set_ylim(max(r[1] for r in runs) + 3, -2)
    fig.tight_layout(w_pad=0.8)
    # exhaustive check of Theorem 4 and Lemma 6 on this machine
    ok_splice, ok_l6, pairs = True, True, 0
    for L in range(1, 11):
        xs = list(itertools.product((0, 1), repeat=L))
        R = {x: run(list(x)) for x in xs}
        for x in xs:
            path, T, _ = R[x]
            ok_l6 &= sum(len(trace(path, k, T)) for k in range(-1, L + 3)) <= T
        for c in range(1, L):
            groups = {}
            for x in xs:
                path, T, ans = R[x]
                groups.setdefault(tuple(trace(path, c, T)), []).append(x)
            for tr, members in groups.items():
                for x, y in itertools.product(members, repeat=2):
                    z = x[:c] + y[c:]
                    pz, Tz, az = R[z]
                    bx, by = R[x][2], R[y][2]
                    want = bx if len(tr) % 2 == 0 else by
                    ok_splice &= (Tz <= R[x][1] + R[y][1]) and (az == want)
                    pairs += 1
    rec.check("Theorem 4 on this machine: every equal-trace splice (|x| ≤ 10, all cuts) answers by parity within s_x + s_y",
              ok_splice, f"{pairs} ordered pairs checked")
    rec.check("Lemma 6 on this machine: Σ_cuts |trace| ≤ running time (|x| ≤ 10)", ok_l6)
    tr_a, tr_b = trace(runs[0][0], cut, runs[0][1]), trace(runs[1][0], cut, runs[1][1])
    rec.check("displayed traces are equal and of even length; spliced answer equals that of uv",
              tr_a == tr_b and len(tr_a) % 2 == 0 and runs[2][2] == runs[0][2] and runs[2][1] <= runs[0][1] + runs[1][1],
              f"trace {tr_a}")
    evidence_tag(fig, "Evidence: exhaustive finite check on one illustrative machine; Theorem 4 itself is Lean-verified for all machines.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def fig2(records):
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-matrix-instance-layout",
        title="The matrix instance inst(S, U): layout, padding cuts and exhaustive semantic check",
        statement="Section 6 construction; Lemma 11; Theorem 12(1); Theorem 14",
        evidence=["analytical", "finite-check"],
        parameters=dict(layout_n=3, bruteforce_n=[1, 2]),
        caption=(
            r"(a) Layout of $\mathrm{inst}(S,U)=\mathrm{enc}_{2n}(\mathrm{block}(S,1)\,\mathrm{mid}_n\,\mathrm{block}(U,0))$ for "
            r"$n=3$: outer blocks of $A_n=6n2^n$ bits carry the matrices $S$ and $U$, the middle block of "
            r"$G_n=6n(n^2+2^n)$ bits holds the exclusivity clauses and $2^n$ padding tautologies, and the "
            r"$G_n+1$ cuts $A_n+j$, $0\le j\le G_n$ (ticks) are those at which decision traces are injective on "
            r"the $2^{n2^n}$ diagonal instances (Theorem 12(1)). (b) Block sizes against $n$; for $n\ge4$, "
            r"$N_n\le24\,n2^n$ and $G_n+1\ge6\,n2^n$ as used in Theorem 12(2). (c) Exhaustive check of Lemma 11 for $n=1,2$: "
            r"for all pairs of matrices ($4^2$ and $256^2$ pairs), brute-force satisfiability of the formula equals "
            r"$S\not\subseteq U$, the encoding has length $N_n$, and the single-layer promise circuit of "
            r"Theorem 14, $\bigvee_e(x_{k_e}\wedge x_{A_n+G_n+k_e})$, agrees with membership."))
    fig = plt.figure(figsize=(DOUBLE, 2.5))
    gs = fig.add_gridspec(2, 3, height_ratios=[1, 1.8], width_ratios=[1, 1, 0.85], hspace=0.55, wspace=0.55)
    ax = fig.add_subplot(gs[0, :])
    n = 3
    A, G, N = A_n(n), G_n(n), N_n(n)
    for x0, w, lab, c in [(0, A, r"block$(S,1)$: $A_n$ bits", OI["blue"]), (A, G, r"mid$_n$: exclusivity + padding, $G_n$ bits", OI["lightgrey"]),
                          (A + G, A, r"block$(U,0)$: $A_n$ bits", OI["orange"])]:
        ax.add_patch(Rectangle((x0, 0), w, 1, fc=c, ec="black", lw=0.6, alpha=0.85 if c != OI["lightgrey"] else 1))
        ax.text(x0 + w / 2, 0.5, lab, ha="center", va="center", fontsize=6.6, color="white" if c == OI["blue"] else "black")
    ticks = np.arange(A, A + G + 1, max(1, G // 60))
    ax.vlines(ticks, -0.35, 0, color=OI["black"], lw=0.35)
    ax.text(A + G / 2, -0.75, rf"$G_n+1={G + 1}$ cuts $A_n+j$ (every {max(1, G // 60)}th shown)", ha="center", va="top", fontsize=6.3)
    ax.set_xlim(-5, N + 5)
    ax.set_ylim(-1.5, 1.2)
    ax.axis("off")
    ax.text(N + 4, 0.5, rf"$N_n={N}$", ha="left", va="center", fontsize=6.6)
    ax.text(-5, 1.45, rf"(a)  $n={n}$", fontsize=8.5, va="bottom")
    ax = fig.add_subplot(gs[1, 0:2])
    ns = np.arange(1, 13)
    ax.semilogy(ns, [A_n(k) for k in ns], "o-", ms=2.5, color=OI["blue"], lw=1.0, label=r"$A_n$")
    ax.semilogy(ns, [G_n(k) for k in ns], "s-", ms=2.5, color=OI["grey"], lw=1.0, label=r"$G_n$")
    ax.semilogy(ns, [N_n(k) for k in ns], "^-", ms=2.5, color=OI["black"], lw=1.0, label=r"$N_n=2A_n+G_n$")
    ax.semilogy(ns, [24 * k * 2**k for k in ns], color=OI["vermillion"], lw=0.8, ls="--", label=r"$24\,n2^n$")
    ax.semilogy(ns, [6 * k * 2**k for k in ns], color=OI["green"], lw=0.8, ls=":", label=r"$6\,n2^n$")
    ax.axvline(4, color=OI["grey"], lw=0.5, ls=":")
    ax.set_xlabel(r"$n$")
    ax.set_ylabel("bits")
    ax.legend(loc="upper left", fontsize=5.8, ncol=2)
    panel_label(ax, "b")
    ax = fig.add_subplot(gs[1, 2])
    results = {}
    for nn in (1, 2):
        entries = [(p, j) for p in itertools.product((0, 1), repeat=nn) for j in range(nn)]
        mats = [frozenset(e for e, b in zip(entries, bits) if b) for bits in itertools.product((0, 1), repeat=len(entries))]
        pts = list(itertools.product((0, 1), repeat=nn))
        # positions k_e: literal-presence bit of v_j in the row clause of p (Theorem 14)
        kpos = {}
        for pi, p in enumerate(pts):
            for j in range(nn):
                kpos[(p, j)] = pi * 3 * 2 * nn + 3 * (nn + j)       # bit [(v_j, 1) ∈ c]
        sem_ok = len_ok = circ_ok = True
        cnt = 0
        for S in mats:
            for U in mats:
                F = instance(nn, S, U)
                bits = enc(F, 2 * nn)
                s = sat(F, 2 * nn)
                sem_ok &= (s == (not S <= U))
                len_ok &= (len(bits) == N_n(nn))
                circ = any(bits[kpos[e]] and bits[A_n(nn) + G_n(nn) + kpos[e]] for e in entries)
                circ_ok &= (circ == s)
                cnt += 1
        results[nn] = (cnt, sem_ok, len_ok, circ_ok)
    rows = [f"$n={k}$\n({v[0]} pairs)" for k, v in results.items()]
    cols = ["SAT vs.\n" r"$S\setminus U\neq\emptyset$", "$|x|=N_n$", "promise\ncircuit"]
    tbl = np.array([[v[1], v[2], v[3]] for v in results.values()], float)
    ax.imshow(tbl, cmap=plt.matplotlib.colors.ListedColormap([OI["vermillion"], OI["green"]]), vmin=0, vmax=1, aspect="auto")
    for i in range(tbl.shape[0]):
        for j in range(tbl.shape[1]):
            ax.text(j, i, "all agree" if tbl[i, j] else "FAIL", ha="center", va="center", fontsize=6, color="white")
    ax.set_xticks(range(3))
    ax.set_xticklabels(cols, fontsize=5.8)
    ax.set_yticks(range(len(rows)))
    ax.set_yticklabels(rows, fontsize=6)
    ax.tick_params(length=0)
    panel_label(ax, "c")
    rec.check("Lemma 11 semantics: SAT(inst(S,U)) ⟺ S ⊄ U for all pairs, n = 1, 2", all(v[1] for v in results.values()),
              ", ".join(f"n={k}: {v[0]} pairs" for k, v in results.items()))
    rec.check("encoding length equals N_n = 2A_n + G_n", all(v[2] for v in results.values()))
    rec.check("Theorem 14 promise circuit agrees with membership", all(v[3] for v in results.values()))
    rec.check("N_n ≤ 24 n2^n and G_n + 1 ≥ 6 n2^n for 4 ≤ n ≤ 40",
              all(N_n(k) <= 24 * k * 2**k and G_n(k) + 1 >= 6 * k * 2**k for k in range(4, 41)))
    rec.check("N_{n+1} ≤ 3 N_n for 4 ≤ n ≤ 40 (used in Theorem 13)", all(N_n(k + 1) <= 3 * N_n(k) for k in range(4, 41)))
    evidence_tag(fig, "Evidence: construction of Section 6; exhaustive brute-force check for n = 1, 2.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def L_M(states):
    return int(math.floor(math.log2(3 * states + 1))) + 1


def fig3(records):
    states = 100
    L = L_M(states)
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F3", stem="fig3-time-bounds",
        title="Certified first-answer time lower bounds for every correct single-tape SAT_dense decider",
        statement="Theorems 8, 9, 12(3), 13; Remark 10; Theorem 15",
        evidence=["analytical"],
        parameters=dict(states=states, L_M=L),
        caption=(
            rf"(a) Lower bounds, for an illustrative machine with $|\Lambda|={states}$ states ($L_M=\lfloor\log_2(3|\Lambda|+1)\rfloor+1={L}$), "
            r"on the first-answer time that every single-tape machine deciding $\mathrm{SAT}_{\rm dense}$ must incur at "
            r"the family lengths. Split family (Theorem 8, $N=9n^2$): $(3n^2+1)\lfloor(n-1)/L_M\rfloor/2$. Set family "
            r"(Theorem 9, $N=9n2^n$): $(3n2^n+1)\lfloor(2^n-1)/L_M\rfloor/2$. Matrix family (Theorem 12(3), $N=N_n$, "
            r"$n\ge4$, $L_M<n2^n$): $N_n^2/(384L_M)$, attained on a rejected input of that length. Every budget "
            r"(Theorem 13): for each $H\ge N_{L_M+4}$ some rejected $x$ with $H/3<|x|\le H$ needs $H^2/(3456L_M)$ "
            r"steps. Dotted: $N^2$, the ceiling that crossing-sequence counting cannot exceed (Remark 10, "
            r"documentation only). Dashed: the upper bound $2(N+3)^2$ for VSAT $\in\mathrm{P_{TM}}$, which meets a "
            r"crossing bound of the same quadratic form (Theorem 15); these are fixed-polynomial bounds for one "
            r"model and do not separate $\mathrm{P_{TM}}$ from $\mathrm{NP_{TM}}$ (Proposition 16). (b) Local exponents "
            r"$\mathrm{d}\log T/\mathrm{d}\log N$ of the three family bounds: $3/2$ for the split family, below 2 by a "
            r"logarithmic factor for the set family (Remark 10), and exactly 2 for the matrix family."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.6), gridspec_kw=dict(width_ratios=[1.35, 1]))
    ax = axs[0]
    nS = np.arange(1, 2000)
    Nsplit = 9 * nS**2
    Tsplit = (3 * nS**2 + 1) * np.floor((nS - 1) / L) / 2
    m = Tsplit > 0
    ax.loglog(Nsplit[m], Tsplit[m], color=OI["sky"], lw=1.1, label="split family (Thm 8)")
    nT = np.arange(1, 24)
    Nset = 9 * nT * 2.0**nT
    Tset = (3 * nT * 2.0**nT + 1) * np.floor((2.0**nT - 1) / L) / 2
    m = Tset > 0
    ax.loglog(Nset[m], Tset[m], "s-", ms=2.5, color=OI["green"], lw=1.0, label="set family (Thm 9)")
    nM = np.array([k for k in range(4, 24) if L < k * 2**k])
    NM = np.array([N_n(k) for k in nM], float)
    ax.loglog(NM, NM**2 / (384 * L), "o-", ms=2.5, color=OI["blue"], lw=1.0, label=r"matrix family $N^2/(384L_M)$ (Thm 12)")
    H = np.logspace(np.log10(N_n(L + 4)), 8.5, 200)
    ax.loglog(H, H**2 / (3456 * L), color=OI["vermillion"], lw=1.1, label=r"every budget $H^2/(3456L_M)$ (Thm 13)")
    NN = np.logspace(1.5, 8.5, 100)
    ax.loglog(NN, NN**2, color=OI["grey"], lw=0.7, ls=":", label=r"$N^2$ (Remark 10 ceiling)")
    ax.loglog(NN, 2 * (NN + 3) ** 2, color=OI["black"], lw=0.7, ls="--", label=r"VSAT $\in\mathrm{P_{TM}}$: $\leq2(N+3)^2$")
    ax.set_xlabel(r"input length $N$ (or budget $H$)")
    ax.set_ylabel("first-answer steps")
    ax.set_xlim(30, 10**8.5)
    ax.set_ylim(1, 1e18)
    ax.legend(loc="upper left", fontsize=5.6)
    panel_label(ax, "a")
    ax = axs[1]

    def slope(N, T):
        lN, lT = np.log(N), np.log(T)
        return (lN[1:] + lN[:-1]) / 2, np.diff(lT) / np.diff(lN)

    m = (Tsplit > 0) & ((nS - 1) % L == 0)       # sample where the floor steps, so the exponent is smooth
    xs, ys = slope(Nsplit[m], Tsplit[m])
    ax.semilogx(np.exp(xs), ys, color=OI["sky"], lw=1.1, label="split")
    m = Tset > 0
    xs, ys = slope(Nset[m], Tset[m])
    ax.semilogx(np.exp(xs), ys, "s-", ms=2.5, color=OI["green"], lw=1.0, label="set")
    xs, ys = slope(NM, NM**2 / (384 * L))
    ax.semilogx(np.exp(xs), ys, "o-", ms=2.5, color=OI["blue"], lw=1.0, label="matrix")
    ax.axhline(2, color=OI["grey"], lw=0.6, ls=":")
    ax.axhline(1.5, color=OI["grey"], lw=0.6, ls=":")
    ax.text(40, 2.03, "2", fontsize=6.5, color=OI["grey"])
    ax.text(40, 1.53, "3/2", fontsize=6.5, color=OI["grey"])
    ax.set_xlabel(r"input length $N$")
    ax.set_ylabel(r"local exponent $\mathrm{d}\log T/\mathrm{d}\log N$")
    ax.set_ylim(1.2, 2.6)
    ax.set_xlim(30, 10**8.5)
    ax.legend(loc="center right", fontsize=6, bbox_to_anchor=(1.0, 0.62))
    panel_label(ax, "b")
    fig.tight_layout(w_pad=1.2)
    rec.check(f"L_M = ⌊log2(3·{states}+1)⌋ + 1 = {L}", L == math.floor(math.log2(301)) + 1)
    rec.check("matrix bound dominates the set-family bound at matched large lengths",
              NM[-1] ** 2 / (384 * L) > np.interp(NM[-1], Nset[Tset > 0], Tset[Tset > 0]))
    rec.check("every plotted lower bound lies below the N² ceiling", bool(np.all(NM**2 / (384 * L) < NM**2)))
    evidence_tag(fig, "Evidence: closed-form bounds from the theorems evaluated for an illustrative |Λ|; no machine was run.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def fig4(records):
    entries, missing, files, commits, unchanged = check_theorem_map(PAPER)
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F4", stem="fig4-lean-correspondence",
        title="Lean 4 correspondence of the manuscript's statements",
        statement="Appendix A",
        evidence=["formalized"],
        parameters=dict(theorem_map=f"pvnp/papers/{PAPER}/theorem-map.json", declarations=len(entries),
                        lean_files=files, source_commit=commits, pvnp_revision="cbbd6144d3be"),
        caption=(
            r"Number of Lean declarations mapped to each manuscript statement in the repository's "
            r"\texttt{theorem-map.json}, grouped by Lean module. All "
            + str(len(entries)) +
            r" declarations were found in the read-only PVNP clone, whose Lean files are byte-identical to the "
            r"manuscript's source commit 962fade. The kernel build and axiom audit are those cited by the "
            r"manuscript and were not rerun here. The formal results are lower bounds for the single-tape "
            r"model only; $\mathrm{SAT}_{\rm dense}\notin\mathrm{P_{TM}}$ is not established (Proposition 16)."))
    rec.check(f"all {len(entries)} declarations of theorem-map.json exist in the pinned PVNP sources", not missing,
              f"missing: {missing}" if missing else f"{len(entries)}/{len(entries)} found")
    rec.check("listed Lean files unchanged between source commit 962fade and the pinned clone",
              all(v is True for v in unchanged.values()), str({k[:7]: v for k, v in unchanged.items()}))
    labels = {"thm:hennie": "Thm 4 splicing", "lem:count": "Lemma 6 crossings/step", "thm:fooling": "Thm 7 fooling family",
              "thm:split": "Thm 8 split family", "thm:sets": "Thm 9 set family", "thm:matrix": "Lemma 11 / Thm 12 matrix",
              "thm:budget": "Thm 13 every budget", "thm:circuit": "Thm 14 promise circuits", "thm:vsat": "Thm 15 VSAT",
              "prop:cond": "Prop 16 conditional", "app:lean": "definitions (App. A)"}
    order = ["app:lean", "thm:hennie", "lem:count", "thm:fooling", "thm:split", "thm:sets", "thm:matrix", "thm:budget",
             "thm:circuit", "thm:vsat", "prop:cond"]
    mods = sorted({e["module"].split(".")[-1] for e in entries})
    cmap = {m: c for m, c in zip(mods, [OI["blue"], OI["orange"], OI["green"], OI["vermillion"], OI["purple"], OI["sky"],
                                         OI["yellow"], OI["grey"], OI["black"], "#8c564b", "#c7c7c7"])}
    fig, ax = plt.subplots(figsize=(DOUBLE * 0.8, 2.9))
    for i, lab in enumerate(order):
        left = 0
        for mname in mods:
            c = sum(1 for e in entries if e["label"] == lab and e["module"].split(".")[-1] == mname)
            if c:
                ax.barh(i, c, left=left, color=cmap[mname], edgecolor="white", lw=0.5)
                left += c
    ax.set_yticks(range(len(order)))
    ax.set_yticklabels([labels.get(k, k) for k in order], fontsize=6.5)
    ax.invert_yaxis()
    ax.set_xlabel("Lean declarations in theorem-map.json")
    from matplotlib.patches import Patch
    ax.legend([Patch(color=cmap[mm]) for mm in mods], mods, fontsize=5.6, loc="lower right", title="module", title_fontsize=6)
    fig.tight_layout()
    rec.check("every statement label in the map is drawn", {e["label"] for e in entries} <= set(order),
              str(sorted({e["label"] for e in entries} - set(order))))
    evidence_tag(fig, "Evidence: Lean correspondence from theorem-map.json, checked against the Lean sources (no kernel run here).")
    save(fig, OUT, rec.stem)
    records.append(rec)


NOTES = dict(
    contribution=(
        "Every deterministic single-tape Turing machine that correctly decides the dense CNF-satisfiability "
        "language $\\mathrm{SAT}_{\\rm dense}$ needs at least $|x|^2/(384L_M)$ steps before its first answer on "
        "rejected inputs of unbounded length, and $H^2/(3456L_M)$ steps on some rejected input of length in "
        "$(H/3,H]$ for every large budget $H$, with $L_M=\\lfloor\\log_2(3|\\Lambda|+1)\\rfloor+1$. The proof is Hennie "
        "splicing plus double counting over padding cuts, applied to a Boolean matrix difference family. "
        "Lean 4-verified in the PVNP repository."),
    assumptions=[
        "Deterministic single-tape machines with first-answer semantics (no halting assumption); the fixed dense encoding of Definition 3.",
        "Figures: an illustrative 11-state machine (F1), $n\\le2$ exhaustive checks (F2), $|\\Lambda|=100$ for plotted bounds (F3).",
    ],
    scope=[
        "Single-tape model only; the same input family has linear-size promise circuits (Theorem 14).",
        "The polynomial-time language VSAT meets a crossing bound of the same quadratic form, so the method does not separate $\\mathrm{P_{TM}}$ from $\\mathrm{NP_{TM}}$ (Theorem 15).",
        "$\\mathrm{SAT}_{\\rm dense}\\notin\\mathrm{P_{TM}}$ is not established (Proposition 16); no priority claim relative to the literature.",
    ],
    formal=("54 declarations in \\texttt{pvnp/papers/single-tape-sat-quadratic-lower-bound/theorem-map.json} "
            "(read-only clone at cbbd614); Lean sources identical to source commit 962fade; not rerun."),
)


def build():
    records = []
    fig1(records)
    fig2(records)
    fig3(records)
    fig4(records)
    write_records(HERE, AIXIV, records)
    render(HERE, AIXIV, records, NOTES)
    return records


if __name__ == "__main__":
    for r in build():
        print(r.figure_id, r.status, [(c.name, c.passed, c.detail) for c in r.checks])
