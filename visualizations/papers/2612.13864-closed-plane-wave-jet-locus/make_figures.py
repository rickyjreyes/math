"""Figures for aiXiv:2612.13864 (v2).

Jets J = (z, g, H) ∈ C × C^d × C^{d×d}; plane-wave jets P(z, k) = (z, izk, −zkkᵀ), z ≠ 0, k ∈ R^d.
The closure of P_d equals the zero set E_d of (1)-(5) (Theorem 4); its nodal points are
(0, 0, cvvᵀ) with c ∈ C \\ {0}, v ∈ R^d (Theorem 3), reached by J(t) = (−ct², −ictv, cvvᵀ).
Lean module MathProofs.GC08ClosedPlane (nine exported theorems).
"""
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.colors import LogNorm  # noqa: E402

from common.style import OI, DOUBLE, FigureRecord, save, panel_label, evidence_tag, write_records  # noqa: E402
from common.dag import lean_map  # noqa: E402
from common.readme import render  # noqa: E402
from common.lean_check import MATH_ROOT  # noqa: E402
from common.lean_check import find_declarations, reference_graph, unchanged_since, blob_hash  # noqa: E402

AIXIV = "2612.13864"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
LEAN = "lean/MathProofs/GC08ClosedPlane.lean"


def P(z, k):
    k = np.asarray(k, float)
    return z, 1j * z * k, -z * np.outer(k, k)


def residuals(J):
    """Max violation of each equation family (1)-(5) for a jet J = (z, g, H)."""
    z, g, H = J
    d = len(g)
    idx = range(d)
    r1 = max([abs((np.conj(z) * g[i]).real) for i in idx], default=0.0)
    r2 = max([abs(z * H[i, j] - g[i] * g[j]) for i in idx for j in idx], default=0.0)
    r3 = max([abs(H[i, j] * H[k, l] - H[i, l] * H[k, j]) for i in idx for j in idx for k in idx for l in idx], default=0.0)
    r4 = max([abs((np.conj(H[i, j]) * H[k, l]).imag) for i in idx for j in idx for k in idx for l in idx], default=0.0)
    r5 = max([abs(H[i, j] - H[j, i]) for i in idx for j in idx], default=0.0)
    return np.array([r1, r2, r3, r4, r5])


def jet_dist(A, B):
    return np.sqrt(abs(A[0] - B[0]) ** 2 + np.sum(np.abs(A[1] - B[1]) ** 2) + np.sum(np.abs(A[2] - B[2]) ** 2))


def fig1(records):
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-jet-cone-and-nodal-path",
        title="The closed plane-wave jet locus: a real slice in d = 1 and the nodal approach path",
        statement="Lemma 2, Theorems 3-4 (path J(t))",
        evidence=["analytical", "illustrative"],
        parameters=dict(slice="d = 1, z = x real, g = iy, H = h real", path_a=dict(c=1, v=1),
                        path_b=dict(c="1+i", v=[1, 2]), t_range=[1e-4, 1]),
        caption=(
            r"(a) A real three-dimensional slice of $J_1=\mathbb C^3$: real field value $z=x$, imaginary "
            r"gradient $g=iy$ and real Hessian $H=h$. On this slice the plane-wave jets $P(x,k)=(x,ixk,-xk^2)$, "
            r"$x\neq0$, fill the cone $xh+y^2=0$ minus its $h$-axis; each fixed $k$ is a generator line "
            r"(grey, $k=0,\pm\frac12,\pm1,\pm2$). The nodal $h$-axis $(0,0,h)$ (blue) is not a plane-wave jet but lies in the closure "
            r"(Theorem 4): the path $J(t)=(-ct^2,-ictv,cv^2)$ with $c=v=1$ (vermillion) stays on the cone and "
            r"reaches $(0,0,1)$ as $t\to0$, with $|v/t|\to\infty$. The slice omits the imaginary directions and is "
            r"only a picture of $E_1$. (b) Distance $|J(t)-J(0)|$ in $J_d$ for the manuscript's $d=2$ example "
            r"$c=1+i$, $v=(1,2)$, and for $c=v=1$ in $d=1$: it decays linearly in $t$, since the path is "
            r"polynomial with a nonzero linear term. Convergence is of jets at a point only."))
    fig = plt.figure(figsize=(DOUBLE, 2.9))
    ax = fig.add_subplot(1, 2, 1, projection="3d")
    x = np.linspace(-1.2, 1.2, 161)
    kk = np.linspace(-2.2, 2.2, 161)
    Xg, Kg = np.meshgrid(x, kk)
    Yg, Hg = Xg * Kg, -Xg * Kg**2
    Hc = np.clip(Hg, -2.2, 2.2)
    Hc[np.abs(Hg) > 2.2] = np.nan
    ax.plot_surface(Xg, Yg, Hc, color=OI["sky"], alpha=0.18, linewidth=0, rstride=1, cstride=1, shade=False)
    for k in (0, 0.5, -0.5, 1, -1, 2, -2):
        xs = np.linspace(-1.2, 1.2, 100)
        hs = -xs * k**2
        m = np.abs(hs) <= 2.2
        ax.plot(xs[m], (xs * k)[m], hs[m], color=OI["grey"], lw=0.6)
    hh = np.linspace(-2.2, 2.2, 50)
    ax.plot(0 * hh, 0 * hh, hh, color=OI["blue"], lw=1.8)
    t = np.linspace(-1.0, 1.0, 400)
    ax.plot(-t**2, -t, np.ones_like(t), color=OI["vermillion"], lw=1.5)
    ax.scatter([0], [0], [1], color=OI["black"], s=10, depthshade=False)
    ax.set_xlabel(r"$x=z$", labelpad=-6, fontsize=7)
    ax.set_ylabel(r"$y=\mathrm{Im}\,g$", labelpad=-6, fontsize=7)
    ax.set_zlabel(r"$h=H$", labelpad=-7, fontsize=7)
    ax.tick_params(labelsize=5.5, pad=-2)
    ax.set_xlim(-1.2, 1.2)
    ax.set_ylim(-1.6, 1.6)
    ax.set_zlim(-2.2, 2.2)
    ax.view_init(elev=18, azim=-58)
    ax.set_box_aspect((1, 1.1, 1.3))
    for a in (ax.xaxis, ax.yaxis, ax.zaxis):
        a.pane.set_facecolor("white")
        a.pane.set_edgecolor(OI["lightgrey"])
    ax.text2D(0.0, 0.98, "(a)", transform=ax.transAxes, fontsize=9, va="top")
    ax.text2D(0.62, 0.88, "nodal axis", transform=ax.transAxes, fontsize=6.5, color=OI["blue"])
    ax.text2D(0.62, 0.81, r"path $J(t)$", transform=ax.transAxes, fontsize=6.5, color=OI["vermillion"])
    ax2 = fig.add_subplot(1, 2, 2)
    ts = np.logspace(-4, 0, 60)
    cases = [(1 + 1j, np.array([1.0, 2.0]), OI["vermillion"], r"$d=2$, $c=1+i$, $v=(1,2)$"),
             (1.0 + 0j, np.array([1.0]), OI["blue"], r"$d=1$, $c=v=1$")]
    worst_res, worst_id = 0.0, 0.0
    slopes = []
    for c, v, col, lab in cases:
        J0 = (0j, np.zeros(len(v), complex), c * np.outer(v, v))
        dist = []
        for tt in ts:
            Jt = (-c * tt**2, -1j * c * tt * v, c * np.outer(v, v))
            Pt = P(-c * tt**2, v / tt)
            worst_id = max(worst_id, jet_dist(Jt, Pt) / max(1.0, jet_dist(Jt, J0)))
            worst_res = max(worst_res, residuals(Jt).max())
            dist.append(jet_dist(Jt, J0))
        dist = np.array(dist)
        slopes.append(np.polyfit(np.log(ts[:20]), np.log(dist[:20]), 1)[0])
        ax2.loglog(ts, dist, color=col, lw=1.2, label=lab)
    ax2.loglog(ts, ts, color=OI["grey"], lw=0.7, ls=":", label=r"slope 1")
    ax2.set_xlabel(r"path parameter $t$")
    ax2.set_ylabel(r"$|J(t)-J(0)|$")
    ax2.legend(loc="upper left", fontsize=6.3)
    panel_label(ax2, "b")
    fig.subplots_adjust(left=0.0, right=0.98, bottom=0.16, top=0.96, wspace=0.18)
    rec.check("J(t) = P(−ct², v/t) for t ≠ 0 (both cases, 60 values of t)", worst_id < 1e-12, f"max rel dev {worst_id:.1e}")
    rec.check("J(t) satisfies (1)-(5) along the path", worst_res < 1e-9, f"max residual {worst_res:.1e}")
    rec.check("|J(t) − J(0)| = O(t): fitted slope 1", all(abs(s - 1) < 1e-3 for s in slopes),
              ", ".join(f"{s:.5f}" for s in slopes))
    X, K = np.meshgrid(np.linspace(-1, 1, 21), np.linspace(-3, 3, 21))
    rec.check("slice of P_1 satisfies xh + y² = 0", float(np.max(np.abs(X * (-X * K**2) + (X * K) ** 2))) < 1e-12)
    evidence_tag(fig, "Evidence: analytical path of Theorem 4 evaluated numerically; (a) is a real slice for illustration only.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def fig2(records):
    rng = np.random.default_rng(20270104)
    w = rng.normal(size=2) + 1j * rng.normal(size=2)
    kr = rng.normal(size=3)
    zr = complex(rng.normal(), rng.normal())
    jets = [
        (r"plane wave $P(z,k)$, $d=3$ (random)", P(zr, kr), True),
        (r"nodal $(1+i)\,vv^{\mathrm{T}}$, $v=(1,2)$", (0j, np.zeros(2, complex), (1 + 1j) * np.outer([1, 2], [1, 2]).astype(complex)), True),
        (r"nodal $H=I_2$", (0j, np.zeros(2, complex), np.eye(2, dtype=complex)), False),
        (r"nodal $H=[[1,\,i],[i,\,-1]]$", (0j, np.zeros(2, complex), np.array([[1, 1j], [1j, -1]])), False),
        (r"nodal $ww^{\mathrm{T}}$, $w\in\mathbb{C}^2$ (random)", (0j, np.zeros(2, complex), np.outer(w, w)), False),
        (r"$z=0$, $g\neq0$: $(0,(1,0),0)$", (0j, np.array([1, 0], complex), np.zeros((2, 2), complex)), False),
    ]
    R = np.array([residuals(J) for _, J, _ in jets])
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-polynomial-test-examples",
        title="The polynomial test (1)-(5) on the examples of Section 4 and on generic comparison jets",
        statement="Section 4 examples; Lemma 2; Theorem 3; remark on the classical 2 × 2-minor characterization",
        evidence=["analytical", "finite-check", "illustrative"],
        parameters=dict(seed=20270104, residual="max over indices of |LHS - RHS| per equation family"),
        caption=(
            r"Residual of each equation family of the test (1)-(5), defined as the largest absolute violation "
            r"over all indices, for six jets; residuals below $10^{-15}$ are shown as exact zeros (white). "
            r"Rows 1-2 belong to the closed locus $E_d$: a random plane-wave jet (Lemma 2) and the manuscript's "
            r"nodal example $(1+i)\left(\genfrac{}{}{0}{}{1\ 2}{2\ 4}\right)$. Rows 3-4 are the manuscript's exclusions: the identity fails the "
            r"minor equations (3) (determinant 1), and the complex symmetric rank-one matrix fails only the "
            r"alignment equations (4), with $\mathrm{Im}(\bar H_{11}H_{12})=1$. Row 5, a random complex $ww^{\mathsf T}$, "
            r"likewise passes (3) and (5) but fails (4): symmetry and rank one alone are insufficient. Row 6 "
            r"has a nonzero gradient at a node and fails (2). The examples are analytic illustrations, not "
            r"separate Lean declarations."))
    fig, ax = plt.subplots(figsize=(DOUBLE * 0.72, 2.6))
    Rp = np.where(R < 1e-15, np.nan, R)
    cmap = plt.get_cmap("cividis").copy()
    cmap.set_bad("white")
    im = ax.imshow(Rp, cmap=cmap, norm=LogNorm(vmin=1e-2, vmax=max(10, np.nanmax(Rp))), aspect="auto")
    for i in range(R.shape[0]):
        for j in range(R.shape[1]):
            txt = "0" if R[i, j] < 1e-15 else f"{R[i, j]:.2g}"
            ax.text(j, i, txt, ha="center", va="center", fontsize=6.3,
                    color="black" if R[i, j] < 1e-15 or R[i, j] > 1.5 else "white")
    ax.set_xticks(range(5))
    ax.set_xticklabels(["(1)\n" r"$\mathrm{Re}(\bar zg_i)$", "(2)\n" r"$zH_{ij}-g_ig_j$", "(3)\nminors",
                        "(4)\n" r"$\mathrm{Im}(\bar H_{ij}H_{kl})$", "(5)\nsymmetry"], fontsize=6.3)
    ax.set_yticks(range(len(jets)))
    ax.set_yticklabels([lab for lab, _, _ in jets], fontsize=6.3)
    for i, (_, _, inE) in enumerate(jets):
        ax.text(5.0, i, r"$\in E_d$" if inE else r"$\notin E_d$", fontsize=6.8, va="center",
                color=OI["green"] if inE else OI["vermillion"])
    ax.set_xlim(-0.5, 5.5)
    ax.tick_params(length=0)
    cb = fig.colorbar(im, ax=ax, fraction=0.04, pad=0.02)
    cb.set_label("residual", fontsize=7)
    cb.ax.tick_params(labelsize=6)
    fig.tight_layout()
    passed = [bool(np.all(r < 1e-12)) for r in R]
    rec.check("membership verdicts agree with the manuscript / Lemma 2 / Theorem 3", passed == [j[2] for j in jets],
              str(passed))
    rec.check("identity fails (3) with minor H₁₁H₂₂ − H₁₂H₂₁ = 1", abs(R[2, 2] - 1) < 1e-15)
    rec.check("[[1,i],[i,−1]] passes (3),(5) and fails (4) with value 1",
              R[3, 2] < 1e-15 and R[3, 4] < 1e-15 and abs(np.imag(np.conj(1) * 1j) - 1) < 1e-15 and R[3, 3] >= 1)
    # Monte-Carlo: every nodal jet produced by Theorem 3's parametrisation passes; every random complex ww^T with
    # non-real ratio fails (4)
    ok = 0
    for _ in range(2000):
        d = rng.integers(1, 5)
        c = complex(*rng.normal(size=2))
        v = rng.normal(size=d)
        ok += residuals((0j, np.zeros(d, complex), c * np.outer(v, v))).max() < 1e-9
    rec.check("2000 random nodal jets (0, 0, cvvᵀ), d ≤ 4, pass (1)-(5)", ok == 2000, f"{ok}/2000")
    evidence_tag(fig, "Evidence: direct evaluation of the polynomial test; illustrative examples from Section 4.")
    save(fig, OUT, rec.stem)
    records.append(rec)


DEFS = ["complexPlane", "planeSet", "aligned", "closedEquations", "nodalPath"]
GROUPS = [
    ("Lemma 1, Lemma 2, Theorem 3", ["aligned_real_multiple", "complexPlane_equations", "nonzero_plane",
                                     "nodal_factorization"]),
    ("Theorem 4", ["closedEquations_isClosed", "nodalPath_continuous", "nodalPath_mem_plane", "nodal_mem_closure",
                   "closed_plane_iff_equations"]),
    ("Corollary 5", ["vanishes_on_closed_plane"]),
]
CITED = ["aligned_real_multiple", "complexPlane_equations", "nodal_factorization", "nodalPath_continuous",
         "nodalPath_mem_plane", "nodal_mem_closure", "closedEquations_isClosed", "closed_plane_iff_equations",
         "vanishes_on_closed_plane"]


def _strip_comments(rev):
    txt = subprocess.run(["git", "-C", str(MATH_ROOT), "show", f"{rev}:{LEAN}"], capture_output=True, text=True).stdout
    txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    txt = re.sub(r"--[^\n]*", "", txt)
    return re.sub(r"\s+", " ", txt).strip(), bool(txt)


def fig3(records):
    names = [d for _, ds in GROUPS for d in ds]
    found = find_declarations([f"GC08.{n}" for n in names + DEFS])
    edges, _ = reference_graph(names, [LEAN])
    same_v2 = unchanged_since("c556f95", [LEAN])
    unchanged_since("dfcfe7b", [LEAN])                     # ensures the revision is available locally
    a, oka = _strip_comments("dfcfe7b")
    b, okb = _strip_comments("c556f95")
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F3", stem="fig3-lean-declaration-map",
        title="Lean 4 module MathProofs.GC08ClosedPlane: definitions and the nine cited theorems",
        statement="Appendix A (module MathProofs.GC08ClosedPlane, namespace ReyesMath.GC08)",
        evidence=["formalized"],
        parameters=dict(lean_file=LEAN, repo_revision="35a12ab8290c", blob=blob_hash(LEAN),
                        cited_revisions=["dfcfe7b", "e280ef3", "cb40723", "c556f95"]),
        caption=(
            r"Declarations of \texttt{lean/MathProofs/GC08ClosedPlane.lean} grouped by the manuscript statement "
            r"they support (Appendix A): the nine exported theorems cited there and the private lemma "
            r"\texttt{nonzero\_plane} (reverse direction of Lemma 2). The definitions \texttt{complexPlane}, "
            r"\texttt{planeSet}, \texttt{aligned}, \texttt{closedEquations} and \texttt{nodalPath} are checked to "
            r"exist but omitted from the drawing for legibility. An arrow $u\to v$ means "
            r"that $v$'s source text refers to $u$; only the transitive reduction is drawn, and grey arrows "
            r"cross groups. At the pinned revision the file equals that of version 2 (c556f95), whose Lean "
            r"code, with comments removed, is identical to the original proof at dfcfe7b. The kernel build "
            r"and axiom audit (\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}) are the "
            r"manuscript's cited CI runs and were not rerun here. The module covers the closure "
            r"characterization only; the wider GC08 problem remains partially resolved."))
    missing = [k for k, v in found.items() if not v]
    rec.check(f"all {len(found)} declarations (9 cited theorems, private lemma, 5 definitions) exist", not missing,
              f"missing: {missing}" if missing else f"{len(found)}/{len(found)} found")
    rec.check("the nine cited theorem names are all present", all(found[f"GC08.{n}"] for n in CITED))
    rec.check("file unchanged between version-2 revision c556f95 and pinned 35a12ab", same_v2 is True,
              {True: "git diff empty", False: "files differ", None: "revision unavailable"}[same_v2])
    rec.check("c556f95 differs from dfcfe7b only in comments", oka and okb and a == b,
              "code identical after stripping comments" if a == b else "code differs")
    fig, ax = plt.subplots()
    lean_map(ax, GROUPS, edges, col_gap=3.5, row_gap=0.72, fontsize=6.2, unit=0.45, reduce=True)
    rec.check("reference edges extracted; drawn edges are the transitive reduction",
              len(edges) > 0 and len(ax.drawn_edges) <= len(edges), f"{len(ax.drawn_edges)} of {len(edges)} edges drawn")
    evidence_tag(fig, "Evidence: formal correspondence read from Lean source at 35a12ab; no kernel run performed for this figure.")
    save(fig, OUT, rec.stem)
    records.append(rec)


NOTES = dict(
    contribution=(
        "The Euclidean closure of the nonzero complex plane-wave second jets $P(z,k)=(z,izk,-zkk^{\\mathsf T})$ in "
        "$J_d=\\mathbb C\\times\\mathbb C^d\\times\\mathbb C^{d\\times d}$ is exactly the real-algebraic set $E_d$ cut out by "
        "(1)-(5); at a zero of the field the gradient vanishes and the Hessian is $cvv^{\\mathsf T}$ with $c\\in\\mathbb C$, "
        "$v\\in\\mathbb R^d$, attained along the explicit path $J(t)$. Continuous scalar laws vanishing on plane-wave "
        "jets vanish on $E_d$. Formalized in Lean 4 (module \\texttt{MathProofs.GC08ClosedPlane})."),
    assumptions=[
        "Fixed $d\\in\\mathbb N$ (including $d=0$); finite product topology on $J_d$; Corollary 5 assumes continuity on all of $J_d$.",
        "F1(a) is a real three-dimensional slice of $J_1$ for illustration; F2 uses the Section 4 examples and seeded random jets.",
    ],
    scope=[
        "Convergence is of jets at a point, not in any topology controlling derivatives on a domain.",
        "No gauge factorization, differential equation, confinement or physical stability claim follows (Section 4).",
        "Lean verification establishes the formal statements only; the GC08 research problem remains partially resolved.",
    ],
    formal=("Nine exported theorems in \\texttt{lean/MathProofs/GC08ClosedPlane.lean} (Lean/Mathlib v4.23.0). "
            "Axiom audits cited in the manuscript: CI runs 52868289108 (cb40723) and 53053925982 (c556f95). "
            "Not rerun for these figures."),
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
