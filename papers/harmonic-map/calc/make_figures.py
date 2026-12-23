"""Figures for HARMONIC_MAP.md. Reads results/*.json and the vendored original map."""

import json
import math
import os
from fractions import Fraction

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap  # noqa: E402

import reconstruct as rc  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FIG = os.path.join(ROOT, "figures")
TXT, TXT2, GRID = "#191919", "#666666", "#e6e6e6"
BLUE, ORANGE, AQUA, YELLOW = "#257de0", "#f47230", "#00b894", "#f2a600"
SEQ = LinearSegmentedColormap.from_list("blue", ["#cce3fd", "#84b9f3", "#338ced", "#1b64be", "#0e3d7e"])
plt.rcParams.update({"font.size": 9, "axes.edgecolor": TXT2, "axes.labelcolor": TXT, "xtick.color": TXT2,
                     "ytick.color": TXT2, "axes.spines.top": False, "axes.spines.right": False,
                     "savefig.dpi": 200, "savefig.bbox": "tight"})


def fig1():
    g = rc.grid(123, 6)
    fig, ax = plt.subplots(figsize=(9, 3.6))
    seen = set()
    for n, k, h, m in g:
        f = Fraction(n, k)
        dup = f in seen
        seen.add(f)
        if m <= 1e-6:
            ax.scatter(n, k, s=10, marker="x", color="#b0b0b0", lw=0.8, zorder=1)
        else:
            c = SEQ((math.log10(m) + 1) / 10)
            ax.scatter(n, k, s=16, facecolor="none" if dup else c, edgecolor=c, lw=0.9, zorder=2)
    for n, k, _ in rc.TABLE13:
        ax.scatter(n, k, s=70, facecolor="none", edgecolor=ORANGE, lw=1.6, zorder=3)
    ax.annotate("(5,3): the only Table 13 entry\nthat uses a subharmonic", (5, 3), (24, 2.35), color=TXT, fontsize=8,
                arrowprops=dict(arrowstyle="-", color=TXT2, lw=0.8))
    ax.set_xlabel("harmonic index n")
    ax.set_ylabel("subharmonic level k")
    ax.set_yticks(range(1, 7))
    ax.set_ylim(0.4, 6.6)
    ax.grid(axis="x", color=GRID, lw=0.6)
    ax.set_title("Original harmonic–subharmonic map (_map.py, depth 6): the mass depends on n/k only", loc="left",
                 color=TXT, fontsize=10)
    h = [plt.Line2D([], [], ls="", marker="o", color=BLUE, label="first occurrence of n/k"),
         plt.Line2D([], [], ls="", marker="o", mfc="none", color=BLUE, label="repeat of an earlier n/k (same mass)"),
         plt.Line2D([], [], ls="", marker="x", color="#b0b0b0", label="clipped at the 1e-6 MeV floor"),
         plt.Line2D([], [], ls="", marker="o", mfc="none", mec=ORANGE, mew=1.6, ms=9, label="manuscript Table 13 entry")]
    ax.legend(handles=h, loc="upper center", bbox_to_anchor=(0.5, -0.2), ncol=4, frameon=False, fontsize=8)
    sm = plt.cm.ScalarMappable(cmap=SEQ, norm=plt.Normalize(-1, 9))
    cb = fig.colorbar(sm, ax=ax, pad=0.01, fraction=0.03)
    cb.set_label("log10 mass / MeV", color=TXT2)
    cb.outline.set_visible(False)
    fig.savefig(os.path.join(FIG, "fig1_original_map.png"))
    plt.close(fig)


def fig2():
    s = json.load(open(os.path.join(ROOT, "results", "sectors.json")))
    order = ["PP", "AP", "PA", "AA"]
    fig, (a, b) = plt.subplots(1, 2, figsize=(10, 4), gridspec_kw={"width_ratios": [1.1, 1]})
    for i, name in enumerate(order):
        v = s["sectors"][name]
        lv = ([0] if v["zero_mode"] else []) + v["first_levels_4N"]
        for L in lv:
            if L <= 30:
                a.hlines(L, i - 0.28, i + 0.28, color=TXT, lw=1.6)
        g, e = v["ground_nonzero_4N"], v["first_excited_4N"]
        a.annotate("", (i + 0.18, e), (i + 0.18, g), arrowprops=dict(arrowstyle="->", color=BLUE, lw=1.6))
        a.text(i + 0.34, (g + e) / 2, f"{v['ground_ratio']}\nk={v['k_ground']:.2f}", color=TXT, fontsize=8, va="center")
    a.set_xticks(range(4))
    a.set_xticklabels(["PP\n(periodic)", "AP", "PA", "AA\n(both antiperiodic)"])
    a.set_xlim(-0.5, 3.9)
    a.set_ylim(-1, 31)
    a.set_ylabel("4N = (2a+s_a)² + 2(2b+s_b)²")
    a.grid(axis="y", color=GRID, lw=0.6)
    a.set_title("Four spin-structure sectors of N = a² + 2b²\n(arrow: lowest nonzero transition)", loc="left",
                color=TXT, fontsize=10)

    for name in order:
        k = s["sectors"][name]["k_ground"]
        b.axvline(k, color=BLUE, lw=1.2, alpha=0.8)
        b.text(k * 1.015, 3.55, name, color=TXT, ha="left", fontsize=8)
    t = s["targets"]
    rows = [("GWTC", t["GWTC"], 2, 0.166), ("Fe II", t["Fe II"], 1, 0.159), ("CMS", t["CMS"], 0, None)]
    for label, v, y, sig in rows:
        k = 9.7 if label == "GWTC" else (31.326530612 if label == "Fe II" else 7.025825826)
        if sig:
            b.errorbar(k, y, xerr=2 * sig, fmt="o", color=ORANGE, ms=6, capsize=3, lw=1.4)
        else:
            b.plot(k, y, "o", color=ORANGE, ms=6, mfc="white", mew=1.6)
        b.text(k * 1.04, y + 0.25, label, color=TXT, fontsize=8)
    b.set_xscale("log")
    b.set_xlim(4, 40)
    b.set_xticks([5, 7, 10, 20, 30])
    b.get_xaxis().set_major_formatter(matplotlib.ticker.ScalarFormatter())
    b.get_xaxis().set_minor_formatter(matplotlib.ticker.NullFormatter())
    b.set_ylim(-0.7, 3.9)
    b.set_yticks([])
    b.spines["left"].set_visible(False)
    b.set_xlabel("log-frequency k = 4π / ln(ratio)")
    b.set_title("Retrospective comparison (bars: ±2σ; CMS has no σ)\nGWTC on AA; Fe II and CMS on none",
                loc="left", color=TXT, fontsize=10)
    fig.tight_layout()
    fig.savefig(os.path.join(FIG, "fig2_sectors.png"))
    plt.close(fig)


def fig3():
    fig, ax = plt.subplots(figsize=(9, 3.2))
    xs = [x / 50 for x in range(0, 50 * 13)]
    ax.plot(xs, [2 / math.sqrt(3) * math.sin(math.pi * (x - 1) / 3) for x in xs], color=BLUE, lw=1.4, alpha=0.6,
            label="(2/√3) sin(π(n−1)/3)")
    ns = list(range(13))
    ax.vlines(ns, 0, [rc.topo(n) for n in ns], color=TXT, lw=1.2)
    ax.plot(ns, [rc.topo(n) for n in ns], "o", color=TXT, ms=5, label="Δ_topo/β at integer n (period 6, antiperiod 3)")
    sub = [(n / k, ((n / k) % 3 - 1) * (-1) ** int(n / k)) for n in range(1, 79) for k in range(2, 7)
           if n % k and 1 <= n / k <= 12.5]
    ax.plot([p[0] for p in sub], [p[1] for p in sub], "D", color=ORANGE, ms=3.5, ls="",
            label="as the code evaluates it at subharmonic n/k")
    ax.axhline(0, color=TXT2, lw=0.6)
    ax.set_xlabel("index")
    ax.set_ylabel("Δ_topo / β")
    ax.set_xticks(range(13))
    ax.grid(axis="x", color=GRID, lw=0.6)
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.22), ncol=3, frameon=False, fontsize=8)
    ax.set_title("The one sixfold structure in the original map: Δ_topo is a Z6 character on integers, not on n/k",
                 loc="left", color=TXT, fontsize=10)
    fig.savefig(os.path.join(FIG, "fig3_topo_z6.png"))
    plt.close(fig)


if __name__ == "__main__":
    os.makedirs(FIG, exist_ok=True)
    fig1()
    fig2()
    fig3()
    print("figures written")
