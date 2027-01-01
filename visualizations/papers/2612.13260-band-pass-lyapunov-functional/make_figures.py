"""Figures for aiXiv:2612.13260 (v2; published title "E14: The Band-Pass Lyapunov Functional
Generates the E13 Flow").

Band-pass energy E[A] = ∫(−r|A|² − a|∇A|² + b|ΔA|² + (β/2)|A|⁴) on T^d (1 ≤ d ≤ 3) generates
∂_t A = (r − aΔ − bΔ²)A − β|A|²A as its negative complex L² gradient flow, with
dE/dt = −2‖∂_tA‖² (Theorem 1), the centered representation (Proposition 1), the linear
symbol (3.1)-(3.2), the lower bound −μ₊²|Ω|/(2β) (Proposition 2) and the sign caveat of
Section 5 item 5.

This record overlaps aiXiv:2612.13256 (same Lyapunov structure; see the repository's
RELATIONSHIP.md).  These figures are chosen to complement, not duplicate, that paper's
figures: a 2D simulation instead of 1D, and pointwise-versus-integrated energy densities.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

from common.style import OI, DOUBLE, FigureRecord, save, panel_label, evidence_tag, write_records  # noqa: E402
from common.readme import render  # noqa: E402
from common.swift_hohenberg import SH  # noqa: E402

AIXIV = "2612.13260"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"

A_, B_, R_, BETA = 2.0, 1.0, -0.5, 1.0     # k⋆² = a/2b = 1, μ = r + a²/4b = 0.5 (illustrative)
KS2 = A_ / (2 * B_)
MU = R_ + A_**2 / (4 * B_)


def densities(L=6 * np.pi, N=512):
    x = np.linspace(0, L, N, endpoint=False)
    k = 2 * np.pi * np.fft.fftfreq(N, d=L / N)
    A = np.exp(1j * x) * (1 + 0.5 * np.cos(x / 3)) + 0.3 * np.exp(-2j * x / 3)
    c = np.fft.fft(A)
    dA = np.fft.ifft(1j * k * c)
    d2A = np.fft.ifft(-(k**2) * c)
    e_unc = -R_ * np.abs(A) ** 2 - A_ * np.abs(dA) ** 2 + B_ * np.abs(d2A) ** 2 + BETA / 2 * np.abs(A) ** 4
    e_cen = -MU * np.abs(A) ** 2 + B_ * np.abs(d2A + KS2 * A) ** 2 + BETA / 2 * np.abs(A) ** 4
    return x, L, e_unc, e_cen


def fig1(records):
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-densities-floor-and-sign",
        title="Centered and uncentered energies, the pointwise floor, and the sign requirement",
        statement="Proposition 1 (2.1)-(2.2); Proposition 2 proof (pointwise bound); symbol (3.1)-(3.2); Section 5 item 5",
        evidence=["analytical", "illustrative"],
        parameters=dict(a=A_, b=B_, r=R_, beta=BETA, kstar2=KS2, mu=MU, L_a="6*pi", N_a=512,
                        field_a="e^{ix}(1 + 0.5 cos(x/3)) + 0.3 e^{-2ix/3}"),
        caption=(
            r"Illustrative parameters $a=2$, $b=1$, $r=-0.5$, $\beta=1$ ($k_\star^2=1$, $\mu=0.5$). "
            r"(a) For the smooth field $A=e^{ix}(1+\frac12\cos\frac x3)+0.3e^{-2ix/3}$ on "
            r"$\mathbb T^1_{6\pi}$, the uncentered density of (1.1) and the centered density of (2.2) "
            r"differ pointwise (they differ by a periodic total derivative), but their running "
            r"integrals (lower panel) agree at $x=L$, as Proposition 1 states: the equivalence uses periodic "
            r"integration by parts. (b) The pointwise lower bound used in Proposition 2, "
            r"$\frac\beta2s^2-\mu s\ge-\mu_+^2/(2\beta)$ for $s=|A|^2\ge0$, shown for $\mu<0$, $\mu=0$ and "
            r"$\mu>0$; equality holds at $s=\mu_+/\beta$. (c) Linear symbol $\lambda(k)=\mu-b(k^2-k_\star^2)^2$ "
            r"of the declared flow, with ultraviolet damping, against the opposite sign "
            r"$\mu+b(k^2-k_\star^2)^2$ excluded in Section 5, which amplifies high frequencies."))
    fig = plt.figure(figsize=(DOUBLE, 2.6))
    gs = fig.add_gridspec(1, 3, wspace=0.42)
    sub = gs[0].subgridspec(2, 1, height_ratios=[1.6, 1], hspace=0.12)
    ax = fig.add_subplot(sub[0])
    x, L, eu, ec = densities()
    ax.plot(x / np.pi, eu, color=OI["blue"], lw=1.0, label=r"uncentered (1.1)")
    ax.plot(x / np.pi, ec, color=OI["vermillion"], lw=1.0, ls="--", label=r"centered (2.2)")
    ax.set_ylabel(r"density")
    ax.set_xlim(0, 6)
    ax.set_ylim(-2.6, 9.8)
    ax.tick_params(labelbottom=False)
    ax.legend(loc="upper center", fontsize=6.0, ncol=2, handlelength=1.5, columnspacing=0.8)
    panel_label(ax, "a")
    dx = L / len(x)
    ins = fig.add_subplot(sub[1], sharex=ax)
    ins.plot(x / np.pi, np.cumsum(eu) * dx, color=OI["blue"], lw=1.0)
    ins.plot(x / np.pi, np.cumsum(ec) * dx, color=OI["vermillion"], lw=1.0, ls="--")
    ins.set_xlabel(r"$x/\pi$")
    ins.set_ylabel(r"$\int_0^x$")
    axs = [None, fig.add_subplot(gs[1]), fig.add_subplot(gs[2])]
    ax = axs[1]
    s = np.linspace(0, 2.5, 400)
    for mu, c in zip([-0.5, 0.0, 0.8], [OI["blue"], OI["black"], OI["vermillion"]]):
        f = BETA / 2 * s**2 - mu * s
        floor = -max(mu, 0) ** 2 / (2 * BETA)
        ax.plot(s, f, color=c, lw=1.2, label=rf"$\mu={mu:g}$")
        ax.axhline(floor, color=c, lw=0.6, ls=":")
        ax.plot([max(mu, 0) / BETA], [floor], "o", ms=3, color=c)
    ax.set_xlabel(r"$s=|A|^2$")
    ax.set_ylabel(r"$\beta s^2/2-\mu s$")
    ax.set_ylim(-0.5, 1.5)
    ax.set_xlim(0, 2.5)
    ax.legend(loc="upper left", fontsize=6.5)
    panel_label(ax, "b")
    ax = axs[2]
    kk = np.linspace(0, 2.0, 400)
    ax.plot(kk, MU - B_ * (kk**2 - KS2) ** 2, color=OI["blue"], lw=1.2, label=r"declared: $-b(\Delta+k_\star^2)^2$")
    ax.plot(kk, MU + B_ * (kk**2 - KS2) ** 2, color=OI["vermillion"], lw=1.2, ls="--",
            label=r"opposite: $+b(\Delta+k_\star^2)^2$")
    ax.axhline(0, color=OI["grey"], lw=0.5)
    ax.axvline(np.sqrt(KS2), color=OI["grey"], lw=0.5, ls=":")
    ax.set_xlabel(r"$|k|/k_\star$")
    ax.set_ylabel(r"growth rate")
    ax.set_ylim(-6, 6)
    ax.set_xlim(0, 2)
    ax.legend(loc="lower left", fontsize=6.0)
    panel_label(ax, "c")
    Eu, Ec = np.sum(eu) * dx, np.sum(ec) * dx
    rec.check("∫ uncentered density = ∫ centered density (Proposition 1)", abs(Eu - Ec) / abs(Eu) < 1e-12,
              f"E = {Eu:.12f} vs {Ec:.12f}")
    rec.check("densities differ pointwise (equivalence is integral, not pointwise)",
              float(np.max(np.abs(eu - ec))) > 0.1, f"max |Δe| = {np.max(np.abs(eu - ec)):.3f}")
    ss = np.linspace(0, 50, 500001)
    ok = all((BETA / 2 * ss**2 - mu * ss).min() >= -max(mu, 0) ** 2 / (2 * BETA) - 1e-15 for mu in (-0.5, 0, 0.8, 3.0))
    rec.check("pointwise bound β/2 s² − μs ≥ −μ₊²/(2β) on a dense grid (four μ)", ok)
    import sympy as sp
    r_, a_, b_, q = sp.symbols("r a b q", real=True)
    mu_, ks2 = r_ + a_**2 / (4 * b_), a_ / (2 * b_)
    rec.check("sympy: r + a q − b q² ≡ μ − b(q − k⋆²)² (3.2)", sp.simplify(r_ + a_ * q - b_ * q**2 - (mu_ - b_ * (q - ks2) ** 2)) == 0)
    evidence_tag(fig, "Evidence: analytical identities; (a) evaluated spectrally for an illustrative field.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def simulate(L=12 * np.pi, N=96, T=50.0, h=0.01, seed=20270102):
    sh = SH(L, N, R_, A_, B_, BETA, d=2)
    rng = np.random.default_rng(seed)
    A0 = 0.1 * (rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N)))
    c0 = sh.to_coef(A0)
    c0[sh.k2 > 4.0] = 0.0                       # band-limited smooth datum, |k| ≤ 2
    nsteps = int(round(T / h))
    ts, Es, D, snaps = [], [], [], {}
    keep = {0: 0, int(5 / h): 5, int(15 / h): 15, nsteps: int(T)}

    def cb(n, c):
        ts.append(n * h)
        Es.append(sh.energy(c))
        D.append(sh.l2sq(sh.rhs(c)))
        if n in keep:
            snaps[keep[n]] = np.real(sh.to_grid(c))

    sh.run(c0, h, nsteps, every=1, callback=cb)
    return sh, np.array(ts), np.array(Es), np.array(D), snaps


def fig2(records):
    L, N, T, h, seed = 12 * np.pi, 96, 50.0, 0.01, 20270102
    sh, t, E, D, snaps = simulate(L, N, T, h, seed)
    floor = -sh.vol * max(MU, 0) ** 2 / (2 * BETA)
    from scipy.integrate import cumulative_simpson
    cum = cumulative_simpson(D, x=t, initial=0.0)      # ∫_0^t ‖∂_sA‖² ds, O(Δt⁴) quadrature
    resid = np.abs(E + 2 * cum - E[0]) / np.abs(E).max()
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-two-dimensional-dissipation",
        title="Lyapunov descent on the two-dimensional torus (numerical illustration)",
        statement="Theorem 1 (1.5)-(1.6); Proposition 2 (4.1)",
        evidence=["numerical", "analytical"],
        parameters=dict(d=2, L="12*pi", N=N, r=R_, a=A_, b=B_, beta=BETA, dt=h, T=T, seed=seed,
                        scheme="Fourier pseudo-spectral ETDRK4",
                        initial_datum="complex Gaussian noise amplitude 0.1, Fourier support |k| <= 2"),
        caption=(
            r"Pseudo-spectral ETDRK4 solution of $\partial_tA=(r-a\Delta-b\Delta^2)A-\beta|A|^2A$ on "
            r"$\mathbb T^2_L$, $L=12\pi$ ($96^2$ modes, $\Delta t=0.01$), $a=2$, $b=1$, $r=-0.5$, $\beta=1$, "
            r"from a band-limited random datum (fixed seed). (a)-(c) $\mathrm{Re}\,A$ at $t=5,15,50$; the "
            r"selected length scale is near $2\pi/k_\star$. (d) $E[A(t)]$ (left axis) is non-increasing "
            r"and stays above the bound $-\mu_+^2|\Omega|/(2\beta)$ of Proposition 2 (dashed); the "
            r"relative defect of the integrated identity (1.6) (right axis, grey; time integral by "
            r"cumulative Simpson quadrature) measures discretisation error only. The manuscript proves (1.5)-(1.6) for solutions with "
            r"$A\in C^1([0,T];H^4)$; it does not assert global existence or convergence to an "
            r"equilibrium, and this computation is not part of any proof."))
    fig = plt.figure(figsize=(DOUBLE, 2.2))
    gs = fig.add_gridspec(1, 5, width_ratios=[1, 1, 1, 0.28, 1.5], wspace=0.3)
    vmax = max(np.abs(snaps[k]).max() for k in (5, 15, 50))
    for i, tk in enumerate((5, 15, 50)):
        ax = fig.add_subplot(gs[i])
        ax.imshow(snaps[tk].T, origin="lower", extent=[0, L / np.pi, 0, L / np.pi], cmap="PuOr_r",
                  vmin=-vmax, vmax=vmax, interpolation="nearest", rasterized=True)
        ax.set_title(rf"$t={tk}$", fontsize=7.5, pad=2)
        ax.set_xticks([0, 6, 12])
        ax.set_yticks([0, 6, 12] if i == 0 else [])
        ax.set_xlabel(r"$x/\pi$")
        if i == 0:
            ax.set_ylabel(r"$y/\pi$")
        panel_label(ax, "abc"[i])
    ax = fig.add_subplot(gs[4])
    ax.plot(t, E, color=OI["blue"], lw=1.2)
    ax.axhline(floor, color=OI["vermillion"], lw=0.9, ls="--")
    ax.text(T * 0.97, floor * 0.97, r"$-\mu_+^2|\Omega|/(2\beta)$", ha="right", va="bottom", fontsize=6.5,
            color=OI["vermillion"])
    ax.set_xlabel(r"$t$")
    ax.set_ylabel(r"$E[A(t)]$")
    ax.set_xlim(0, T)
    ax.set_ylim(floor * 1.1, max(E[0], 0) + 0.1 * abs(floor))
    panel_label(ax, "d")
    ax2 = ax.twinx()
    ax2.semilogy(t[1:], np.maximum(resid[1:], 1e-16), color=OI["grey"], lw=0.7)
    ax2.set_ylim(1e-12, 1e-2)
    ax2.set_ylabel(r"defect of (1.6)", color=OI["grey"])
    ax2.tick_params(axis="y", colors=OI["grey"], labelsize=6.5)
    rec.check("E(t) non-increasing along the computed trajectory", bool(np.all(np.diff(E) <= 1e-10)),
              f"max increment {np.diff(E).max():.2e}")
    rec.check("E(t) ≥ −μ₊²|Ω|/(2β) (Proposition 2)", E.min() >= floor, f"min E = {E.min():.3f} ≥ {floor:.3f}")
    rec.check("integrated identity (1.6) relative defect < 1e-5", resid.max() < 1e-5, f"max defect {resid.max():.2e}")
    evidence_tag(fig, "Evidence: numerical illustration (ETDRK4, fixed seed) of (1.5)-(1.6) and (4.1); not part of any proof.")
    save(fig, OUT, rec.stem)
    records.append(rec)


NOTES = dict(
    contribution=(
        "The band-pass energy $E[A]=\\int(-r|A|^2-a|\\nabla A|^2+b|\\Delta A|^2+\\frac\\beta2|A|^4)$ on a flat torus "
        "$\\mathbb T^d$, $1\\le d\\le3$, generates $\\partial_tA=(r-a\\Delta-b\\Delta^2)A-\\beta|A|^2A$ as its negative complex "
        "$L^2$ gradient flow, with $\\frac{d}{dt}E=-2\\|\\partial_tA\\|^2$ (Theorem 1); it equals the centered "
        "Swift-Hohenberg energy (Proposition 1); the linear symbol is maximised on $|k|=k_\\star$; and "
        "$E\\ge-\\mu_+^2|\\Omega|/(2\\beta)$ for $\\beta>0$ (Proposition 2)."),
    assumptions=[
        "$\\Omega=\\mathbb T^d$, $1\\le d\\le3$, periodic; $r\\in\\mathbb R$, $a,b>0$, $\\beta\\ge0$ (Proposition 2: $\\beta>0$).",
        "Theorem 1's dissipation identity: $A\\in C^1([0,T];H^4(\\Omega;\\mathbb C))$ solving (1.4).",
        "Figures use illustrative $a=2$, $b=1$, $r=-0.5$, $\\beta=1$.",
    ],
    scope=[
        "The manuscript does not derive the amplitude model from a separate physical action and does not prove convergence to an equilibrium; the figures do not suggest otherwise.",
        "This aiXiv record overlaps 2612.13256 almost entirely (the repository's RELATIONSHIP.md records the relationship); its figures are complementary illustrations of the same results, not independent evidence.",
        "The aiXiv v2 title differs from the local source title line (\"... Generates the Band-Pass Flow\"); the mathematical content is identical.",
    ],
)


def build():
    records = []
    fig1(records)
    fig2(records)
    write_records(HERE, AIXIV, records)
    render(HERE, AIXIV, records, NOTES)
    return records


if __name__ == "__main__":
    for r in build():
        print(r.figure_id, r.status, [(c.name, c.passed, c.detail) for c in r.checks])
