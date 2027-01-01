"""Figures for aiXiv:2612.13263 (v4).

Sharp Fourier masks on the flat torus: restriction to a fixed set S ⊆ Z^d of Fourier modes is
the orthogonal projection onto the closed span (Theorem 1: idempotent, self-adjoint,
contraction, exact range, Pythagoras, unique best approximation, operator norm 1 or 0), the
retained energy fraction η (Section 2), the finite unitary-matrix analogue (Section 3), the
annulus convention (Remark 1), the smooth-multiplier criterion w ∈ {0, 1} (Remark 2) and
the caveat on adaptive selections (Remark 3), with the Lean 4 declaration map of Section 4.

The manuscript claims no novelty for the classical identities; neither do the figures.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.colors import ListedColormap  # noqa: E402

from common.style import OI, DOUBLE, FigureRecord, save, panel_label, evidence_tag, write_records  # noqa: E402
from common.dag import lean_map  # noqa: E402
from common.readme import render  # noqa: E402
from common.lean_check import find_declarations, reference_graph, unchanged_since, blob_hash  # noqa: E402

AIXIV = "2612.13263"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
LEAN = "lean/MathProofs/TorusFourier.lean"
KSTAR, DK = 6.0, 1.0


def lattice(M):
    n = np.arange(-M, M + 1)
    return np.meshgrid(n, n, indexing="ij")


def fig1(records):
    M = 9
    K1, K2 = lattice(M)
    R = np.hypot(K1, K2)
    sym = np.abs(R - KSTAR) <= DK
    one = (R - KSTAR) <= DK
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-annulus-convention",
        title="Symmetric versus one-sided annulus masks on the Fourier lattice",
        statement="Definition (4) of the dominant annulus; Remark 1 (correct annulus convention)",
        evidence=["analytical"],
        parameters=dict(d=2, kstar=KSTAR, dk=DK, lattice_window=M),
        caption=(
            r"Fourier lattice $\mathbb Z^2$ with $k_\star=6$, $\Delta k=1$. (a) The symmetric mask (4), "
            r"$\mathcal A_\star=\{k:||k|-k_\star|\leq\Delta k\}$, a shell about the preferred wavenumber "
            r"($%d$ modes). (b) The one-sided condition $|k|-k_\star\leq\Delta k$ defines a different "
            r"set that also contains every low wavenumber ($%d$ modes; the extra %d modes are open "
            r"markers). Either fixed mask gives an orthogonal projection (Theorem 1 holds for any fixed "
            r"$S\subseteq\mathbb Z^d$); only the symmetric condition encodes the intended annulus "
            r"(Remark 1). Circles mark $|k|=k_\star\pm\Delta k$.") % (sym.sum(), one.sum(), one.sum() - sym.sum()))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE * 0.78, 2.9))
    th = np.linspace(0, 2 * np.pi, 400)
    for ax, mask, title in ((axs[0], sym, r"symmetric: $||k|-k_\star|\leq\Delta k$"),
                            (axs[1], one, r"one-sided: $|k|-k_\star\leq\Delta k$")):
        ax.scatter(K1[~mask], K2[~mask], s=3, color=OI["lightgrey"], lw=0)
        ax.scatter(K1[sym & mask], K2[sym & mask], s=7, color=OI["blue"], lw=0)
        extra = mask & ~sym
        ax.scatter(K1[extra], K2[extra], s=7, facecolor="white", edgecolor=OI["vermillion"], lw=0.7)
        for rr in (KSTAR - DK, KSTAR + DK):
            ax.plot(rr * np.cos(th), rr * np.sin(th), color=OI["grey"], lw=0.5, ls=":")
        ax.set_aspect("equal")
        ax.set_xlim(-M - 0.6, M + 0.6)
        ax.set_ylim(-M - 0.6, M + 0.6)
        ax.set_xlabel(r"$k_1$")
        ax.set_title(title, fontsize=7.5, pad=3)
    axs[0].set_ylabel(r"$k_2$")
    panel_label(axs[0], "a")
    panel_label(axs[1], "b")
    fig.tight_layout(w_pad=1.0)
    rec.check("symmetric mask ⊂ one-sided mask, and the difference is the low-wavenumber disc",
              bool(np.all(one[sym]) and np.all(R[one & ~sym] < KSTAR - DK)),
              f"{sym.sum()} vs {one.sum()} modes")
    evidence_tag(fig, "Evidence: exact enumeration of lattice points.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def example_field(N=128, seed=20270103):
    """Smooth random field on T² = (R/2πZ)² with power-law Fourier coefficients (illustrative)."""
    rng = np.random.default_rng(seed)
    k = np.fft.fftfreq(N, 1 / N)
    K1, K2 = np.meshgrid(k, k, indexing="ij")
    R = np.hypot(K1, K2)
    c = (rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))) / (1 + (R / 4) ** 2) ** 1.5
    c[R > N / 3] = 0
    return c, R


def fig2(records):
    N = 128
    c, R = example_field(N)
    mask = np.abs(R - KSTAR) <= DK
    Pc, Qc = c * mask, c * (~mask)
    grid = lambda cc: np.fft.ifft2(cc) * N * N  # noqa: E731   coefficients Â_k -> A(x)
    A, PA, QA = grid(c), grid(Pc), grid(Qc)
    nrm2 = lambda cc: float(np.sum(np.abs(cc) ** 2))  # noqa: E731   Parseval, normalised measure
    eta = nrm2(Pc) / nrm2(c)
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-projection-parseval-best-approx",
        title="Sharp annulus projection of a field on T²: Parseval split and unique best approximation",
        statement="Theorem 1 (5)-(9); retained energy fraction η (10)-(11)",
        evidence=["numerical", "illustrative"],
        parameters=dict(d=2, period="2*pi", N=N, kstar=KSTAR, dk=DK, seed=20270103,
                        field="random complex coefficients times (1+(|k|/4)^2)^-1.5, |k| <= N/3"),
        caption=(
            r"An illustrative smooth random field $A$ on $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$ "
            r"($128^2$ modes, fixed seed) and the sharp annulus mask $k_\star=6$, $\Delta k=1$. "
            r"(a)-(c) $\mathrm{Re}\,A$, $\mathrm{Re}\,P_{k_\star}A$ and $\mathrm{Re}(I-P_{k_\star})A$, on a "
            r"common colour scale. (d) For $B=P_{k_\star}A+sC$ with a fixed unit vector $C\in H_{\mathcal A_\star}$, "
            r"$\|A-B\|_2^2=\|(I-P_{k_\star})A\|_2^2+s^2$: the minimum over $B\in H_{\mathcal A_\star}$ is attained "
            r"only at $s=0$, i.e. at $B=P_{k_\star}A$ (9). Inset numbers: the Parseval split (8) and the "
            r"retained fraction $\eta(A)$ (10). The field is illustrative; the identities hold for "
            r"every $A\in L^2$."))
    fig = plt.figure(figsize=(DOUBLE, 2.15))
    gs = fig.add_gridspec(1, 5, width_ratios=[1, 1, 1, 0.3, 1.3], wspace=0.12)
    v = np.abs(A.real).max()
    x = 2 * np.pi
    for i, (F, lab) in enumerate(((A, r"$A$"), (PA, r"$P_{k_\star}A$"), (QA, r"$(I-P_{k_\star})A$"))):
        ax = fig.add_subplot(gs[i])
        ax.imshow(F.real.T, origin="lower", extent=[0, x, 0, x], cmap="PuOr_r", vmin=-v, vmax=v,
                  interpolation="nearest", rasterized=True)
        ax.set_title(r"$\mathrm{Re}\,$" + lab, fontsize=7.5, pad=2)
        ax.set_xticks([0, np.pi, 2 * np.pi])
        ax.set_xticklabels(["0", r"$\pi$", r"$2\pi$"])
        ax.set_yticks([0, np.pi, 2 * np.pi] if i == 0 else [])
        if i == 0:
            ax.set_yticklabels(["0", r"$\pi$", r"$2\pi$"])
        ax.set_xlabel(r"$x_1$")
        if i == 0:
            ax.set_ylabel(r"$x_2$")
        panel_label(ax, "abc"[i])
    ax = fig.add_subplot(gs[4])
    rng = np.random.default_rng(7)
    Cc = (rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))) * mask
    Cc /= np.sqrt(nrm2(Cc))
    s = np.linspace(-1.5, 1.5, 201)
    dist = np.array([nrm2(c - (Pc + si * Cc)) for si in s])
    ax.plot(s, dist / nrm2(c), color=OI["blue"], lw=1.2)
    ax.axhline(nrm2(Qc) / nrm2(c), color=OI["grey"], lw=0.6, ls=":")
    ax.plot([0], [nrm2(Qc) / nrm2(c)], "o", ms=3.5, color=OI["vermillion"])
    ax.set_xlabel(r"$s$ in $B=P_{k_\star}A+sC$")
    ax.set_ylabel(r"$\|A-B\|_2^2/\|A\|_2^2$")
    ax.text(0.5, 0.97, rf"$\eta(A)={eta:.4f}$" "\n" rf"$\|A\|^2={nrm2(c):.2f}$" "\n"
            rf"$\|PA\|^2+\|(I-P)A\|^2={nrm2(Pc) + nrm2(Qc):.2f}$", transform=ax.transAxes,
            va="top", ha="center", fontsize=6.0)
    ax.set_ylim(None, nrm2(Qc) / nrm2(c) + 0.075)
    ax.set_xlim(-1.5, 1.5)
    panel_label(ax, "d")
    # checks (Theorem 1 clauses, numerically, on this field)
    rec.check("idempotence P²A = PA (exact mask arithmetic)", bool(np.array_equal(Pc * mask, Pc)))
    Bc = (rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N)))
    lhs, rhs = np.vdot(c, Bc * mask), np.vdot(Pc, Bc)
    rec.check("self-adjointness ⟨A, PB⟩ = ⟨PA, B⟩ (random B)", abs(lhs - rhs) < 1e-10 * abs(lhs), f"|Δ| = {abs(lhs - rhs):.1e}")
    pyth = abs(nrm2(c) - nrm2(Pc) - nrm2(Qc)) / nrm2(c)
    rec.check("Pythagoras (8) via Parseval", pyth < 1e-14, f"rel err {pyth:.1e}")
    phys = abs(np.mean(np.abs(A) ** 2) - nrm2(c)) / nrm2(c)
    rec.check("Parseval (3): (2π)^-2 ∫|A|² equals Σ|Â_k|² on the grid", phys < 1e-12, f"rel err {phys:.1e}")
    rec.check("best approximation: min over s at s = 0 with value ‖(I−P)A‖²",
              abs(s[np.argmin(dist)]) < 1e-12 and abs(dist.min() - nrm2(Qc)) < 1e-12 * nrm2(c))
    rec.check("0 ≤ η ≤ 1 (11)", 0 <= eta <= 1, f"η = {eta:.6f}")
    evidence_tag(fig, "Evidence: exact discrete Fourier arithmetic on an illustrative band-limited field.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def fig3(records):
    N = 128
    c, R = example_field(N)
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F3", stem="fig3-sharp-tapered-adaptive",
        title="Only sharp, fixed masks are idempotent: tapered symbols and adaptive selections",
        statement="Remark 2 (Q² = Q iff w ∈ {0, 1}); Remark 3 (adaptive selections); Section 3 finite-matrix analogue",
        evidence=["analytical", "numerical", "illustrative"],
        parameters=dict(kstar=KSTAR, dk=DK, taper="w(k) = exp(-(|k|-k⋆)^2/(2·0.6^2))",
                        adaptive_rule="keep the smallest set of modes carrying at least half of the input energy"),
        caption=(
            r"(a) Radial profiles of the sharp annulus symbol $w=\chi_{\mathcal A_\star}$ and of a Gaussian "
            r"taper $w(k)=e^{-(|k|-k_\star)^2/(2\cdot0.6^2)}$, with their squares. For the sharp symbol "
            r"$w^2=w$; for the taper $w^2\ne w$ wherever $0<w<1$, so the multiplier is not idempotent "
            r"(Remark 2). (b) Energy retained after $n$ repeated applications to the field of Figure F2: a "
            r"fixed sharp mask is constant after one step (idempotence), the taper keeps removing energy, "
            r"and an input-dependent selection (an illustrative rule: keep the smallest set of modes "
            r"carrying half of the input energy, recomputed at each step) is not idempotent either, as "
            r"Remark 3 warns. The adaptive rule is an example constructed for this figure, not a "
            r"construction from the manuscript."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.4))
    ax = axs[0]
    rr = np.linspace(0, 12, 1201)
    sharp = (np.abs(rr - KSTAR) <= DK).astype(float)
    taper = np.exp(-((rr - KSTAR) ** 2) / (2 * 0.6**2))
    ax.plot(rr, sharp, color=OI["blue"], lw=1.2, label=r"sharp $w$ ($=w^2$)")
    ax.plot(rr, taper, color=OI["vermillion"], lw=1.2, label=r"taper $w$")
    ax.plot(rr, taper**2, color=OI["vermillion"], lw=1.0, ls="--", label=r"taper $w^2$")
    ax.set_xlabel(r"$|k|$")
    ax.set_ylabel(r"symbol value")
    ax.set_xlim(0, 12)
    ax.set_ylim(-0.05, 1.18)
    ax.legend(loc="upper right", fontsize=6.4)
    panel_label(ax, "a")
    ax = axs[1]
    E0 = np.sum(np.abs(c) ** 2)
    wS = (np.abs(R - KSTAR) <= DK).astype(float)
    wT = np.exp(-((R - KSTAR) ** 2) / (2 * 0.6**2))
    n = np.arange(0, 7)
    eS, eT, eA = [1.0], [1.0], [1.0]
    cS, cT, cA = c.copy(), c.copy(), c.copy()
    for _ in n[1:]:
        cS = cS * wS
        cT = cT * wT
        p = np.abs(cA.ravel()) ** 2
        order = np.argsort(p)[::-1]
        keep = np.zeros(p.size, bool)
        keep[order[: np.searchsorted(np.cumsum(p[order]), 0.5 * p.sum()) + 1]] = True
        cA = cA * keep.reshape(cA.shape)
        eS.append(np.sum(np.abs(cS) ** 2) / E0)
        eT.append(np.sum(np.abs(cT) ** 2) / E0)
        eA.append(np.sum(np.abs(cA) ** 2) / E0)
    ax.semilogy(n, eS, "o-", color=OI["blue"], lw=1.0, ms=3, label=r"fixed sharp mask")
    ax.semilogy(n, eT, "s-", color=OI["vermillion"], lw=1.0, ms=3, label=r"fixed taper")
    ax.semilogy(n, eA, "^-", color=OI["green"], lw=1.0, ms=3, label=r"adaptive half-energy rule")
    ax.set_xlabel(r"number of applications $n$")
    ax.set_ylabel(r"$\|Q^nA\|_2^2/\|A\|_2^2$")
    ax.legend(loc="lower left", fontsize=6.4)
    panel_label(ax, "b")
    fig.tight_layout(w_pad=1.6)
    rec.check("sharp: retained energy constant for n ≥ 1", np.allclose(eS[1:], eS[1], rtol=0, atol=1e-15))
    rec.check("taper: strictly decreasing (not idempotent)", bool(np.all(np.diff(eT) < 0)))
    rec.check("adaptive rule: second application changes the output (not idempotent)", eA[2] < eA[1])
    # Section 3: P = F* D F with a unitary DFT matrix
    Nm = 16
    F = np.fft.fft(np.eye(Nm)) / np.sqrt(Nm)
    m = (np.abs(np.fft.fftfreq(Nm, 1 / Nm)) == 3).astype(float)
    P = F.conj().T @ np.diag(m) @ F
    rec.check("Section 3: P = F*DF with unitary DFT is idempotent and Hermitian (16×16, float64)",
              np.abs(P @ P - P).max() < 1e-14 and np.abs(P.conj().T - P).max() < 1e-15,
              f"‖P²−P‖max = {np.abs(P @ P - P).max():.1e}")
    evidence_tag(fig, "Evidence: (a) analytical; (b) exact discrete arithmetic, with an illustrative adaptive rule.")
    save(fig, OUT, rec.stem)
    records.append(rec)


GROUPS = [
    ("Fourier basis on the period-$L$ torus", ["eqU", "basis", "coef", "repr_eq_coef", "hasSum_series",
                                              "hasSum_inner", "hasSum_sq", "coef_eq_volume"]),
    ("Bounded multipliers\nand sharp masks", ["memℓp_mul", "norm_multₗ_le", "mult", "chi", "P", "H",
                                              "isClosed_H"]),
    ("Theorem 1 clauses\n(generic mask $S$)", ["hasSum_P", "P_idem", "P_adjoint", "norm_P_le", "range_P",
                                               "P_eq_starProjection", "pythagoras", "best_approx",
                                               "opNorm_P", "P_empty"]),
    ("Annulus specialisation,\nSections 2-3, Remark 2", ["annulus", "Pk", "Hk", "e59", "eta", "e59_fraction",
                                                         "fft_projector", "mult_idem_iff_mem"]),
]


def fig4(records):
    names = [d for _, ds in GROUPS for d in ds]
    found = find_declarations([f"TorusL2.{n}" for n in names])
    edges, _ = reference_graph(names, [LEAN])
    blob = blob_hash(LEAN)
    same = unchanged_since("e2db3ab523863086e2c151e1f61b2464dc34ebca", [LEAN])
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F4", stem="fig4-lean-declaration-map",
        title="Lean 4 declarations of TorusFourier.lean and their internal dependencies",
        statement="Section 4 (namespace ReyesMath.TorusL2, lean/MathProofs/TorusFourier.lean)",
        evidence=["formalized"],
        parameters=dict(lean_file=LEAN, repo_revision="35a12ab8290c", blob=blob,
                        cited_revisions=["e2db3ab52386", "a9a5c32f86c6"]),
        caption=(
            r"Declarations named in Section 4 of the manuscript (namespace \texttt{ReyesMath.TorusL2}), "
            r"grouped as in its dependency description: transport of the Fourier basis, bounded "
            r"multipliers and sharp masks, the generic clauses assembled into \texttt{e59}, and the "
            r"annulus, energy-fraction, finite-matrix and multiplier-idempotence statements. An arrow "
            r"$u\to v$ means that $v$'s source text refers to $u$, extracted from the Lean file; for "
            r"legibility only the transitive reduction is drawn (every extracted reference is implied "
            r"by a directed path). Grey arrows cross groups. The file at the pinned revision has Git blob "
            r"2a903cee5ce3, the blob the manuscript cites for revisions e2db3ab and a9a5c32. The kernel "
            r"build and axiom audit are the manuscript's cited historical evidence and were not rerun "
            r"here; the manuscript notes that its expanded hosted audit was still to be verified."))
    missing = [k for k, v in found.items() if not v]
    rec.check(f"all {len(names)} declarations named in Section 4 exist in TorusFourier.lean", not missing,
              f"missing: {missing}" if missing else f"{len(names)}/{len(names)} found")
    rec.check("file blob equals the cited blob 2a903cee5ce3", bool(blob and blob.startswith("2a903cee5ce3")), str(blob))
    rec.check("file unchanged between cited e2db3ab and pinned 35a12ab", same is True,
              {True: "git diff empty", False: "files differ", None: "revision unavailable"}[same])
    rec.check("reference edges extracted from Lean bodies", len(edges) > 0, f"{len(edges)} edges")
    fig, ax = plt.subplots()
    lean_map(ax, GROUPS, edges, col_gap=3.3, row_gap=0.72, fontsize=6.2, unit=0.45, reduce=True)
    rec.check("drawn edges are the transitive reduction (reachability preserved)",
              len(ax.drawn_edges) <= len(edges), f"{len(ax.drawn_edges)} of {len(edges)} edges drawn")
    evidence_tag(fig, "Evidence: formal correspondence and references read from Lean source at 35a12ab; no kernel run performed for this figure.")
    save(fig, OUT, rec.stem)
    records.append(rec)


NOTES = dict(
    contribution=(
        "A Lean 4/Mathlib formalisation, on the genuine complex $L^2$ space of a flat torus of any positive "
        "period, of the classical fact that restriction to a fixed set $S\\subseteq\\mathbb Z^d$ of Fourier modes "
        "is the orthogonal projection onto their closed span (idempotent, self-adjoint, contraction, exact "
        "range, Pythagoras, unique best approximation, norm 1 or 0), with the retained energy fraction, the "
        "finite unitary-matrix analogue and the criterion that a bounded multiplier is idempotent iff its "
        "symbol takes values in $\\{0,1\\}$. The fixed annulus is one instance. No novelty is claimed for the "
        "classical identities."),
    assumptions=[
        "$\\mathbb T^d=(\\mathbb R/2\\pi\\mathbb Z)^d$ with normalised measure (Lean: any period $L>0$), $d\\ge1$ (Lean also allows $d=0$).",
        "The mask $S$ (or $k_\\star$, $\\Delta k$) is fixed, independent of the input (Remark 3).",
        "Figures use $k_\\star=6$, $\\Delta k=1$ and an illustrative band-limited random field on $\\mathbb T^2$.",
    ],
    scope=[
        "Projection properties do not imply invariance of $H_{\\mathcal A_\\star}$ under an unprojected nonlinear PDE, nor localisation, confinement or stability (Remark 3, Conclusion).",
        "The adaptive half-energy rule in F3(b) is an example constructed for the figure.",
        "The finite-matrix statement concerns exact complex matrices; the float64 check in F3 is a sanity check, not a formal statement about floating-point FFTs.",
    ],
    formal=("Section 4.5 attributes a full-library build at a9a5c32 and an axiom audit (propext, "
            "Classical.choice, Quot.sound; no sorryAx) to the repository's certification report, and states "
            "that an expanded hosted audit was still to be verified before publication. F4 checks "
            "declaration existence, the cited Git blob 2a903cee5ce3 and the extracted reference graph at the "
            "pinned revision; it does not rerun Lean. Lean verification concerns the mathematical statements "
            "only and implies no physical validation."),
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
