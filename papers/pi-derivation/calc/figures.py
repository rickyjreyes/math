"""Figures for the pi investigation. Reads results/*.json only."""

import json
from pathlib import Path

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
RES = HERE.parent / "results"
FIG = HERE.parent / "figures"
FIG.mkdir(exist_ok=True)
J = lambda n: json.loads((RES / f"{n}.json").read_text())

plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False,
                     "pdf.fonttype": 42, "savefig.bbox": "tight"})
INK, BLUE, ORANGE, GREEN, GREY, RED = "#1b1f24", "#2468b3", "#d9661f", "#1f8a5f", "#8a9099", "#b8323a"

conv, mono, norm, nist, tor = J("convention"), J("monodromy"), J("normalization"), J("nist_secondary"), J("torus_spectrum")
kA, kG = float(conv["k_A"]), float(conv["k_G"])

# ------------------------------------------------------------------ Figure 1
fig, (ax, bx) = plt.subplots(1, 2, figsize=(7.2, 3.1), gridspec_kw={"width_ratios": [1.35, 1]})
R = norm["R14_readings_at_s_half"]
rows = [
    ("spectral ladders\n(pi degree 1)", [(float(R[0]["R16_k"]), "x=1\nR16"), (float(R[0]["R14_k"]), "x=1\nR14 (6)"),
                                         (float(R[2]["R16_k"]), "x=1/2\nR16"), (float(R[2]["R14_k"]), "x=1/2\nR14 (6)")], BLUE),
    ("complex exponents\n(pi degree 0)", [(0.950246574326677, "d=5"), (1.93649167310371, "d=3*"), (2.70074133254511, "")], GREEN),
    ("external (GR)", [(9.763204350247179, "twin\nremnant")], GREY),
]
for i, (lab, pts, col) in enumerate(rows):
    y = 2 - i
    ax.hlines(y, 0.6, 60, color="#e3e6ea", lw=0.8)
    for jj, (kk, t) in enumerate(pts):
        ax.plot(kk, y, "o", color=col, ms=5)
        up = jj % 2 == 0
        ax.annotate(t, (kk, y), xytext=(0, 6 if up else -7), textcoords="offset points", fontsize=6.2,
                    ha="center", va="bottom" if up else "top", color=col)
    ax.text(0.5, y, lab, ha="right", va="center", fontsize=7.5, color=col)
from matplotlib.lines import Line2D
hd = []
for kk, t, c, ls in ((kA, "4 pi / ln(3/2)", BLUE, "--"), (kG, "4 / ln(3/2)", RED, "--"),
                     (31.3265306122449, "Fe II and GWTC frozen", INK, "-"), (9.7, None, INK, "-")):
    ax.axvline(kk, color=c, lw=0.8, ls=ls, alpha=0.8)
    if t:
        hd.append(Line2D([], [], color=c, ls=ls, lw=0.8, label=t))
ax.legend(handles=hd, fontsize=6.2, frameon=False, loc="lower left")
ax.set_xscale("log"); ax.set_xlim(0.6, 60); ax.set_ylim(-0.9, 2.6); ax.set_yticks([])
ax.spines["left"].set_visible(False)
ax.set_xlabel("log frequency k")
ax.set_title("a  Frequencies each mechanism produces", loc="left", fontsize=9)
ax.text(0.62, 2.45, "* d = 3 requires beta < 0; WCT (P09) has beta > 0", fontsize=6, color=GREEN)

# indicial roots in the complex plane
for key, col, mk in (("d=5, beta sign +", GREEN, "o"), ("d=3, beta sign -", GREEN, "s")):
    for mode in ("amplitude", "phase"):
        for z in mono["linearization"][key][mode]["roots"]:
            zc = complex(z.replace("*I", "j").replace(" ", ""))
            bx.plot(zc.real, zc.imag, mk, color=col, mfc="none" if mode == "phase" else col, ms=5)
for dd, col in ((3, BLUE),):
    for rr in (0, 2, 2 - dd, 4 - dd):
        bx.plot(rr, 0, "x", color=col, ms=6)
bx.axhline(0, color=GREY, lw=0.6); bx.axvline(0, color=GREY, lw=0.6)
bx.axhline(kG, color=RED, lw=0.8, ls="--"); bx.text(-3.4, kG - 0.9, "Im p = 4/ln(3/2) needed", color=RED, fontsize=6.5)
bx.set_xlim(-3.6, 4.2); bx.set_ylim(-3.5, 11)
bx.set_xlabel("Re p"); bx.set_ylabel("Im p  (= log frequency)")
bx.set_title("b  Scaling exponents of the WCT functional", loc="left", fontsize=9)
from matplotlib.lines import Line2D
bx.legend(handles=[Line2D([], [], marker="x", ls="", color=BLUE, label="linear operators, d=3"),
                   Line2D([], [], marker="o", ls="", color=GREEN, label="d=5 profile (beta>0)"),
                   Line2D([], [], marker="s", ls="", color=GREEN, label="d=3 profile (beta<0)*")],
          fontsize=6.3, frameon=False, loc="upper left", bbox_to_anchor=(0.0, 0.86))
fig.savefig(FIG / "fig1_mechanisms.pdf"); fig.savefig(FIG / "fig1_mechanisms.png", dpi=220)

# ------------------------------------------------------------------ Figure 2
fig, (ax, bx) = plt.subplots(1, 2, figsize=(7.2, 2.9))
sg = [r["sigma_bins"] for r in nist["rows"]]
ra = [r["ratio"] for r in nist["rows"]]
ax.plot(sg, ra, "o-", color=INK, ms=3, lw=1)
ax.axhline(np.pi, color=RED, lw=0.9, ls="--"); ax.text(11.5, np.pi + 0.003, "pi", color=RED, ha="right", va="bottom", fontsize=7)
ax.axhline(3.229539238375763, color=BLUE, lw=0.9); ax.text(3, 3.2315, "Fe II / GWTC frozen 3.2295", color=BLUE, fontsize=7)
ax.axhline(float(conv["counterexample_twin_remnant"]["k_A_over_k_twin"]), color=GREY, lw=0.9, ls=":")
ax.text(13.9, 3.1765, "pi-free pair 3.174", color=GREY, ha="right", fontsize=7)
ax.axvline(6, color=GREY, lw=0.6); ax.text(6.15, 3.15, "frozen\nwidth", fontsize=6.5, color=GREY)
ax.set_xlabel("Gaussian background width (bins of 160)")
ax.set_ylabel("k(primary) / k(secondary), Fe II only")
ax.set_title("a  The ratio moves with smoothing", loc="left", fontsize=9)
rec = tor["density"]["record_setters"]
bx.loglog([r["max_exponent"] for r in rec], [float(r["abs_error"]) for r in rec], "o-", color=BLUE, ms=3.5, lw=1)
for r in rec[:2]:
    bx.annotate(f"$2^{{{r['a']}}}3^{{{r['b']}}}$", (r["max_exponent"], float(r["abs_error"])),
                xytext=(5, 3), textcoords="offset points", fontsize=6.5)
bx.set_xlabel("largest exponent |a|, |b| of the norm ratio 2^a 3^b")
bx.set_ylabel("|a ln 2 + b ln 3 - pi ln(3/2)|")
bx.set_title("b  Torus norms approximate any step", loc="left", fontsize=9)
fig.tight_layout()
fig.savefig(FIG / "fig2_diagnostics.pdf"); fig.savefig(FIG / "fig2_diagnostics.png", dpi=220)
print("figures written")
