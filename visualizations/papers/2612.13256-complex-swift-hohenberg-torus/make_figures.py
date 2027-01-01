"""Figures for aiXiv:2612.13256 (v4).

The complex Swift–Hohenberg equation ∂_t A = (r − aΔ − bΔ²)A − β|A|²A on a flat
torus T^d_L (1 ≤ d ≤ 3): negative-gradient-flow identity, dissipation law,
centered representation, dispersion relation, lattice-shell qualifications
and the energy lower bound (Theorem 1, Sections 3–6), with the Lean 4
declaration map of Section 7.

The manuscript presents these identities as classical; the figures do not
claim novelty.  The dissipation and non-invariance figures are numerical
illustrations of identities that the manuscript proves for regular solutions;
the manuscript does not assert global well-posedness, and the simulations are
not part of any proof.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

from common.style import (OI, DOUBLE, FigureRecord, save, panel_label, evidence_tag,  # noqa: E402
                          write_records)
from common.dag import lean_map  # noqa: E402
from common.readme import render  # noqa: E402
from common.swift_hohenberg import SH  # noqa: E402
from common.lean_check import find_declarations, reference_graph  # noqa: E402

AIXIV = "2612.13256"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"

# Manuscript example (Section 5): d = 1, L = 2π, a = 4, b = 1  ->  k⋆² = 2.
A_, B_ = 4.0, 1.0
R_ = -2.5          # illustrative; the manuscript's example does not fix r.  μ = r + a²/(4b) = 1.5
BETA = 1.0
MU = R_ + A_**2 / (4 * B_)
KS2 = A_ / (2 * B_)


def lam(k):
    return R_ + A_ * k**2 - B_ * k**4


def fig1(records):
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-dispersion-and-lattice",
        title="Continuum dispersion relation versus admissible torus modes",
        statement="Section 5: λ(k) = r + a|k|² − b|k|⁴ = μ − b(|k|² − k⋆²)², growing band (23), "
                  "lattice maximiser and the shell with no lattice mode (d = 1, L = 2π, a = 4, b = 1)",
        evidence=["analytical", "illustrative"],
        parameters=dict(a=A_, b=B_, r=R_, mu=MU, kstar2=KS2, L_example="2*pi", beta=BETA),
        caption=(
            r"(a) Linear growth rate $\lambda(k)=r+ak^2-bk^4=\mu-b(k^2-k_\star^2)^2$ for the "
            r"manuscript's example $d=1$, $a=4$, $b=1$ (so $k_\star^2=a/(2b)=2$), with the "
            r"illustrative value $r=-2.5$ ($\mu=r+a^2/(4b)=1.5$). The continuum maximum $\mu$ "
            r"is attained on the shell $|k|=k_\star=\sqrt2$, and modes grow in the band "
            r"$|k^2-k_\star^2|<\sqrt{\mu/b}$ (shaded). Markers are the admissible modes "
            r"$k_n=2\pi n/L$: on $L=2\pi$ ($k_n=n$) no mode lies on the shell, and the fastest "
            r"lattice mode $n=\pm1$ grows at $\lambda(1)=0.5<\mu$. (b) Fastest available lattice "
            r"growth rate $\max_n\lambda(k_n)$ as a function of the period $L$. It equals $\mu$ "
            r"exactly when some $k_n$ lies on the shell, i.e. $L\in 2\pi\mathbb{N}/\sqrt2$, and "
            r"is otherwise strictly smaller; a maximising lattice mode always exists because "
            r"$\lambda(k_n)\to-\infty$."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.6), gridspec_kw=dict(wspace=0.3))
    ax = axs[0]
    k = np.linspace(0, 2.3, 800)
    band = np.sqrt(np.clip(KS2 - np.sqrt(MU / B_), 0, None)), np.sqrt(KS2 + np.sqrt(MU / B_))
    ax.axvspan(*band, color=OI["sky"], alpha=0.22, lw=0, label=r"growing band $\lambda>0$")
    ax.plot(k, lam(k), color=OI["blue"], label=r"$\lambda(k)$, continuum")
    ax.axhline(0, color=OI["grey"], lw=0.4)
    ax.axhline(MU, color=OI["grey"], lw=0.6, ls=":")
    ax.text(0.03, MU + 0.12, r"$\mu=r+a^2/(4b)$", fontsize=7, color=OI["grey"])
    ax.axvline(np.sqrt(KS2), color=OI["vermillion"], lw=0.8, ls="--")
    ax.text(np.sqrt(KS2) + 0.03, -3.6, r"$k_\star=\sqrt{2}$", color=OI["vermillion"], fontsize=7)
    n = np.arange(0, 3)
    ax.plot(n, lam(n.astype(float)), "o", color=OI["black"], ms=4.5, zorder=5,
            label=r"$L=2\pi$: $k_n=n$")
    Lb = 6 * np.pi
    kn = 2 * np.pi * np.arange(0, 8) / Lb
    ax.plot(kn, lam(kn), "s", mfc="white", mec=OI["orange"], ms=3.5, zorder=4,
            label=r"$L=6\pi$: $k_n=n/3$")
    ax.set_xlim(0, 2.3)
    ax.set_ylim(-4, 2.2)
    ax.set_xlabel(r"wavenumber $|k|$")
    ax.set_ylabel(r"growth rate $\lambda$")
    ax.legend(loc="lower left", fontsize=6.8)
    panel_label(ax, "a")
    rec.check("λ(k) = μ − b(k² − k⋆²)² (completion of the square, eq. 22)",
              np.allclose(lam(k), MU - B_ * (k**2 - KS2) ** 2, atol=1e-12))
    rec.check("no integer n with n² = 2 (shell missed on L = 2π)",
              all(m * m != 2 for m in range(0, 100)))
    rec.check("fastest lattice mode on L=2π is n=±1 with λ=0.5",
              np.argmax(lam(np.arange(0, 50.0))) == 1 and abs(lam(1.0) - 0.5) < 1e-12)

    ax = axs[1]
    Ls = np.linspace(0.5, 12 * np.pi, 6000)
    best = np.array([lam(2 * np.pi * np.arange(0, int(L) + 4) / L).max() for L in Ls])
    ax.plot(Ls / np.pi, best, color=OI["blue"], lw=1.0, label=r"$\max_n \lambda(2\pi n/L)$")
    ax.axhline(MU, color=OI["vermillion"], ls="--", lw=0.8, label=r"continuum maximum $\mu$")
    Lhit = 2 * np.pi * np.arange(1, 9) / np.sqrt(KS2)
    ax.plot(Lhit / np.pi, np.full_like(Lhit, MU), "v", color=OI["vermillion"], ms=3.5,
            label=r"$L\in 2\pi\mathbb{N}/k_\star$")
    ax.plot([2], [lam(1.0)], "o", color=OI["black"], ms=4)
    ax.annotate(r"$L=2\pi$", (2, lam(1.0)), (2.6, -0.6), fontsize=7,
                arrowprops=dict(arrowstyle="-", lw=0.5, color=OI["grey"]))
    ax.set_xlabel(r"torus period $L/\pi$")
    ax.set_ylabel(r"fastest lattice growth rate")
    ax.set_xlim(0, 12)
    ax.set_ylim(-1.6, 1.9)
    ax.legend(loc="lower right", fontsize=6.8)
    panel_label(ax, "b")
    rec.check("max_n λ(k_n) ≤ μ for every sampled L", np.all(best <= MU + 1e-12))
    rec.check("max_n λ(k_n) = μ at L = 2πm/k⋆",
              all(abs(lam(2 * np.pi * np.arange(0, 60) / L).max() - MU) < 1e-9 for L in Lhit))
    evidence_tag(fig, "Evidence: analytical dispersion relation (eq. 22) evaluated exactly; r = −2.5 and the periods shown are illustrative.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def simulate_dissipation(L=16 * np.pi, N=256, T=40.0, h=0.005, seed=20270101):
    sh = SH(L, N, R_, A_, B_, BETA, d=1)
    rng = np.random.default_rng(seed)
    A0 = 0.05 * (rng.standard_normal(N) + 1j * rng.standard_normal(N))
    c0 = sh.to_coef(A0)
    c0[np.abs(np.fft.fftfreq(N, 1 / N)) > 16] = 0          # smooth datum, |k| <= 2
    nsteps = int(round(T / h))
    ts, Es, D, snaps = [], [], [], []

    def cb(n, c):
        ts.append(n * h)
        Es.append(sh.energy(c))
        D.append(sh.l2sq(sh.rhs(c)))                     # ||∂_t A||²
        if n % 40 == 0:
            snaps.append(np.abs(sh.to_grid(c)))

    sh.run(c0, h, nsteps, every=1, callback=cb)
    return sh, np.array(ts), np.array(Es), np.array(D), np.array(snaps)


def fig2(records):
    sh, t, E, D, snaps = simulate_dissipation()
    lower = -sh.vol / (2 * BETA) * max(MU, 0) ** 2
    # cumulative trapezoid of 2||∂tA||²
    cum = np.concatenate([[0], np.cumsum(0.5 * (D[1:] + D[:-1]) * np.diff(t))])
    resid = np.abs(E + 2 * cum - E[0]) / np.abs(E).max()
    dEdt = np.gradient(E, t, edge_order=2)
    rel_rate = np.abs(dEdt[5:-5] + 2 * D[5:-5]).max() / (2 * D).max()
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-energy-dissipation",
        title="Energy descent, dissipation balance and the energy floor (numerical illustration)",
        statement="Theorem 1, identities (7)–(8); Corollary 1, bound (24)",
        evidence=["numerical", "analytical"],
        parameters=dict(d=1, L="16*pi", N=256, r=R_, a=A_, b=B_, beta=BETA, dt=0.005, T=40,
                        scheme="Fourier pseudo-spectral ETDRK4", seed=20270101,
                        initial_datum="complex Gaussian noise, amplitude 0.05, Fourier indices |n| <= 16 (|k| <= 2)"),
        caption=(
            r"Pseudo-spectral ETDRK4 solution of $\partial_tA=(r-a\Delta-b\Delta^2)A-\beta|A|^2A$ "
            r"on $\mathbb{T}^1_L$, $L=16\pi$, with $a=4$, $b=1$, $r=-2.5$, $\beta=1$ and a "
            r"band-limited random initial datum (seed fixed). (a) Space–time plot of $|A|$. "
            r"(b) Energy $E[A(t)]$ decreases monotonically and stays above the floor "
            r"$-|\Omega|\mu_+^2/(2\beta)$ of Corollary 1. (c) Relative defect of the integrated "
            r"balance (8), $|E(t)+2\int_0^t\|\partial_sA\|_2^2ds-E(0)|/\max|E|$, which measures "
            r"discretisation error only (time step $5\times10^{-3}$). The manuscript proves "
            r"(7)–(8) for solutions with the stated regularity and does not assert global "
            r"well-posedness or convergence; the computation illustrates the identity and is "
            r"not part of its proof."))
    rec.check("E(t) non-increasing along the computed trajectory", np.all(np.diff(E) <= 1e-10),
              f"max increment {np.diff(E).max():.2e}")
    rec.check("E(t) ≥ −|Ω|μ₊²/(2β) (Corollary 1)", E.min() >= lower, f"min E = {E.min():.3f} ≥ {lower:.3f}")
    rec.check("integrated balance (8) defect < 1e-5 (relative)", resid.max() < 1e-5,
              f"max defect {resid.max():.2e}")
    rec.check("pointwise dE/dt = −2||∂tA||² (finite-difference, interior)", rel_rate < 1e-3,
              f"max relative deviation {rel_rate:.2e}")
    fig = plt.figure(figsize=(DOUBLE, 2.5))
    gs = fig.add_gridspec(1, 3, width_ratios=[1.15, 1, 1], wspace=0.62)
    ax = fig.add_subplot(gs[0])
    x = np.linspace(0, sh.L, sh.N, endpoint=False)
    tt = np.arange(len(snaps)) * 40 * 0.005
    im = ax.pcolormesh(x / np.pi, tt, snaps, shading="auto", cmap="cividis", rasterized=True)
    cb = fig.colorbar(im, ax=ax, pad=0.02)
    cb.set_label(r"$|A(x,t)|$")
    ax.set_xlabel(r"$x/\pi$")
    ax.set_ylabel(r"$t$")
    panel_label(ax, "a")
    ax = fig.add_subplot(gs[1])
    ax.plot(t, E, color=OI["blue"], label=r"$E[A(t)]$")
    ax.axhline(lower, color=OI["vermillion"], ls="--", lw=0.9, label=r"$-|\Omega|\mu_+^2/(2\beta)$")
    ax.set_xlabel(r"$t$")
    ax.set_ylabel(r"energy")
    ax.set_ylim(lower * 1.12, max(E[0], 0) + 0.15 * abs(lower))
    ax.legend(loc="upper right", fontsize=6.8)
    panel_label(ax, "b")
    ax = fig.add_subplot(gs[2])
    ax.semilogy(t[1:], np.maximum(resid[1:], 1e-16), color=OI["green"])
    ax.set_xlabel(r"$t$")
    ax.set_ylabel(r"relative balance defect")
    ax.set_ylim(1e-14, 1e-4)
    panel_label(ax, "c")
    evidence_tag(fig, "Evidence: numerical illustration (ETDRK4, fixed seed) of identities (7)–(8) and bound (24); not part of any proof.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def fig3(records):
    L, N, h = 2 * np.pi, 64, 1e-4
    sh = SH(L, N, R_, A_, B_, BETA, d=1)
    x = np.linspace(0, L, N, endpoint=False)
    c0 = sh.to_coef(np.exp(1j * x) + np.exp(-1j * x))
    ts, a3, spec = [], [], {}

    def cb(n, c):
        ts.append(n * h)
        a3.append(c[3])
        if n in (0, 2000, 10000):
            spec[n] = np.abs(np.fft.fftshift(c))

    sh.run(c0, h, 10000, every=1, callback=cb)
    ts, a3 = np.array(ts), np.array(a3)
    w = ts <= 1e-3
    slope = np.polyfit(ts[w], a3.real[w], 3)[2] + 1j * np.polyfit(ts[w], a3.imag[w], 3)[2]
    rhs3 = sh.rhs(c0)[3]
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F3", stem="fig3-shell-non-invariance",
        title="A finite lattice shell is not invariant: generation of the mode 3n",
        statement="Section 5, nonlinear non-invariance of a finite shell (A₀ = e^{ik_n·x} + e^{−ik_n·x}); Lean: coef_rhs_two_mode, shell_not_invariant",
        evidence=["analytical", "numerical"],
        parameters=dict(d=1, L="2*pi", N=N, n=1, r=R_, a=A_, b=B_, beta=BETA, dt=h),
        caption=(
            r"Datum $A_0=e^{ix}+e^{-ix}$ on $\mathbb{T}^1_{2\pi}$ (shell $|n|=1$), $a=4$, $b=1$, "
            r"$r=-2.5$, $\beta=1$. (a) The Fourier coefficient $\hat A_3(t)$ starts at zero with "
            r"right derivative equal to the coefficient $-\beta$ of $-\beta|A_0|^2A_0="
            r"-\beta(e^{3ix}+3e^{ix}+3e^{-ix}+e^{-3ix})$ at $3n$ (dashed line: $-\beta t$, the "
            r"exact first-order term). Since $|k_{3n}|^2=9|k_n|^2$, the solution leaves the shell. "
            r"(b) Coefficient moduli $|\hat A_m|$ at $t=0$, $0.2$ and $1$: the modes $\pm3$, "
            r"then $\pm5,\dots$ are populated. The manuscript proves non-invariance of the shell "
            r"as a subspace from the initial derivative, conditional on existence of a regular "
            r"solution; panel (a)'s dashed line is that analytical statement, the curves are "
            r"numerical."))
    rec.check("RHS coefficient at 3n equals −β exactly", abs(rhs3 - (-BETA)) < 1e-12, f"{rhs3:.3e}")
    rec.check("numerical initial slope of Â₃ ≈ −β (cubic fit, t ≤ 1e-3)", abs(slope - (-BETA)) < 1e-4, f"slope {slope.real:.5f}{slope.imag:+.1e}i")
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.5), gridspec_kw=dict(wspace=0.3))
    ax = axs[0]
    m = ts <= 0.04
    ax.plot(ts[m], a3.real[m], color=OI["blue"], label=r"$\mathrm{Re}\,\hat A_3(t)$")
    ax.plot(ts[m], a3.imag[m], color=OI["green"], label=r"$\mathrm{Im}\,\hat A_3(t)$")
    ax.plot(ts[m], -BETA * ts[m], color=OI["vermillion"], ls="--", lw=0.9, label=r"$-\beta t$ (initial slope)")
    ax.axhline(0, color=OI["grey"], lw=0.4)
    ax.set_xlabel(r"$t$")
    ax.set_ylabel(r"coefficient of $e^{3ix}$")
    ax.set_xlim(0, 0.04)
    ax.set_ylim(-0.045, 0.004)
    ax.legend(loc="lower left", fontsize=6.8)
    panel_label(ax, "a")
    ax = axs[1]
    modes = np.arange(-N // 2, N // 2)
    for (n_, col, mk, lab) in [(0, OI["black"], "o", r"$t=0$"), (2000, OI["orange"], "s", r"$t=0.2$"),
                               (10000, OI["blue"], "^", r"$t=1$")]:
        v = spec[n_]
        sel = (np.abs(modes) <= 9) & (v > 1e-14)
        ax.semilogy(modes[sel], v[sel], mk, color=col, ms=3.5, mfc="white" if n_ else col, label=lab)
    ax.set_xlabel(r"Fourier index $m$")
    ax.set_ylabel(r"$|\hat A_m(t)|$")
    ax.set_xlim(-9.5, 9.5)
    ax.set_ylim(1e-10, 3)
    ax.set_xticks(range(-9, 10, 3))
    ax.legend(loc="lower center", fontsize=6.8, ncol=3)
    panel_label(ax, "b")
    evidence_tag(fig, "Evidence: analytical initial slope (Section 5) compared with a numerical ETDRK4 solution; parameters illustrative.")
    save(fig, OUT, rec.stem)
    records.append(rec)


GROUPS = [
    ("Theorem 1: (6), (7), (8),\nequality criterion", ["DE_eq", "hasDerivWithinAt_Ec", "rhs_eq_neg_wirt", "e13", "balance_interval"]),
    ("Real gradient (16),\nhalf-energy flow (17)", ["real_gradient", "half_gradient", "half_flow"]),
    ("Centred form, exact\nenergy equality (21)", ["centred_operator", "rhs_centred", "norm_shiftOp_sq", "energySH_eq", "centred_first_variation"]),
    ("Section 5: dispersion,\nshells, two-mode datum", ["linearization", "coef_linear", "lamq_eq", "preferred_shell", "growing_band",
                                                       "lattice_maximiser", "shell_not_attained", "coef_rhs_two_mode", "shell_not_invariant"]),
    ("Corollary 1: (24), (25)", ["energy_lower", "finite_dissipation"]),
]


def fig4(records):
    names = [d for _, ds in GROUPS for d in ds]
    found = find_declarations(["BandPass." + n for n in names])
    edges, where = reference_graph(names, ["lean/MathProofs/BandPassFlow.lean"])
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F4", stem="fig4-lean-declaration-map",
        title="Correspondence between manuscript statements and Lean 4 declarations",
        statement="Section 7 declaration map (namespace ReyesMath.BandPass, MathProofs/BandPassFlow.lean)",
        evidence=["formalized"],
        parameters=dict(lean_file="lean/MathProofs/BandPassFlow.lean", repo_revision="35a12ab8290c",
                        certified_revision_cited="a9a5c32f86c6"),
        caption=(
            r"Lean 4 declarations (namespace \texttt{ReyesMath.BandPass}, module "
            r"\texttt{MathProofs/BandPassFlow.lean}) listed in Section 7 of the manuscript, grouped "
            r"under the statements they correspond to. Arrows mean that the body of the target "
            r"declaration refers to the source declaration, extracted from the Lean source at the "
            r"pinned revision; grey arrows cross groups. The map records correspondence and internal "
            r"use only. Kernel checking of these declarations is the manuscript's cited historical "
            r"build at revision a9a5c32; it was not rerun here. Verification covers the stated "
            r"mathematical identities under their hypotheses, not novelty, physical derivation or "
            r"existence of global solutions (\texttt{finite\_dissipation} is conditional on a "
            r"global regular solution)."))
    missing = [k for k, v in found.items() if not v]
    rec.check("all 24 declarations named in Section 7 exist in BandPassFlow.lean", not missing,
              f"missing: {missing}" if missing else "24/24 found")
    rec.check("reference edges extracted from Lean bodies", len(edges) > 0, f"{len(edges)} edges")
    fig, ax = plt.subplots()
    lean_map(ax, GROUPS, edges, col_gap=3.35, row_gap=0.72, fontsize=6.2, unit=0.45,
             columns=[0, 1, 2, 3, 1])
    evidence_tag(fig, "Evidence: formal correspondence and references read from Lean source at 35a12ab; no kernel run performed for this figure.")
    save(fig, OUT, rec.stem)
    records.append(rec)
    return edges


NOTES = dict(
    contribution=(
        "An exposition, with explicit real versus Wirtinger normalisation and explicit Sobolev "
        "hypotheses, of the classical Lyapunov structure of the complex Swift–Hohenberg equation "
        "$\\partial_tA=(r-a\\Delta-b\\Delta^2)A-\\beta|A|^2A$ on $\\mathbb{T}^d_L$, $1\\le d\\le3$: "
        "$\\partial_tA=-\\delta E/\\delta\\bar A$ and $\\frac{d}{dt}E[A(t)]=-2\\|\\partial_tA\\|_2^2$ "
        "(Theorem 1), the centred form with an exact energy equality, the dispersion relation "
        "$\\lambda(k)=\\mu-b(|k|^2-k_\\star^2)^2$ with its torus-lattice qualifications, and the "
        "energy floor $-|\\Omega|\\mu_+^2/(2\\beta)$ (Corollary 1). The manuscript states that these "
        "identities are known; its contribution is the normalisation, the lattice qualifications "
        "and a Lean 4 formalisation with a declaration-level map."),
    assumptions=[
        "Theorem 1: arbitrary real $r,a,b,\\beta$; $A\\in C^1([0,T];H^2)\\cap C([0,T];H^4)$ solving (4) in $L^2$.",
        "Centred identities: $b\\ne0$. Positive preferred shell: $a,b>0$. Energy floor: $b,\\beta>0$.",
        "Shell non-invariance: $\\beta\\ne0$, a nonzero lattice mode, and existence of a regular solution.",
        "Figures use the manuscript's example $a=4$, $b=1$ (and $L=2\\pi$ where stated) with illustrative $r=-2.5$, $\\beta=1$.",
    ],
    scope=[
        "The manuscript does not assert global well-posedness, convergence to a steady state, or derivation of the amplitude equation from a more fundamental model; neither do the figures.",
        "F2 and F3 are numerical illustrations of proved identities; discretisation error is reported, and the simulations are not evidence for any unproved claim.",
        "The published aiXiv record 2612.13260 is a companion that overlaps this paper almost entirely (see the repository's RELATIONSHIP.md); its figures are complementary, not independent evidence.",
    ],
    formal=("Section 7 cites Lean 4.23.0 / Mathlib v4.23.0 builds at revision a9a5c32 for the modules "
            "`MathProofs/BandPassFlow.lean` and `MathProofs/TorusFourier.lean`. F4 checks that every "
            "declaration named in Section 7 exists in the source at the pinned revision and extracts "
            "references between them; it does not rerun the kernel. Lean verification concerns the "
            "mathematical statements only and implies no physical validation."),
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
