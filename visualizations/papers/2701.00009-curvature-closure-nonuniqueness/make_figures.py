"""Figures for aiXiv:2701.00009 (v1).

N_ε[ψ] = −(Δψ)ψ̄ / (|ψ|² + ε²e^{−2α|ψ|²}).  Theorem 2.1: the family D_{ε,λ}(s) = s + ε²e^{−2αs}(1 + λs/(S₀+s))
gives pairwise distinct operators with all the listed structural properties.  Theorem 3.1: on
Ω = (0, π)², ψ± = c(f ± ig), f = sin x sin 2y, g = sin 2x sin y, c = √(2m)/π have equal mass, Dirichlet
data and curvature image, but are not related by a constant phase.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

from common.style import OI, DOUBLE, FigureRecord, save, panel_label, evidence_tag, write_records  # noqa: E402
from common.readme import render  # noqa: E402

AIXIV = "2701.00009"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
EPS, ALPHA, S0, MASS = 0.5, 1.0, 1.0, 1.0


def Dl(s, lam, eps=EPS, al=ALPHA, S0=S0):
    return s + eps**2 * np.exp(-2 * al * s) * (1 + lam * s / (S0 + s))


def N_at0(lam, d=1, eps=EPS, al=ALPHA, S0=S0):
    """(8): N_{ε,λ}[1 + |x|²](0)."""
    return -2 * d / (1 + eps**2 * np.exp(-2 * al) * (1 + lam / (S0 + 1)))


def fig1(records):
    lams = [0, 0.5, 1, 2, 5]
    cols = [OI["black"], OI["sky"], OI["blue"], OI["orange"], OI["vermillion"]]
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-closure-family",
        title="An infinite family of admissible closures: distinct denominators, distinct curvature values, same limit",
        statement="Theorem 2.1, (5)-(8)",
        evidence=["analytical"],
        parameters=dict(eps=EPS, alpha=ALPHA, S0=S0, lambda_values=lams, d_test=1),
        caption=(
            r"(a) Denominators $D_{\varepsilon,\lambda}(s)=s+\varepsilon^2e^{-2\alpha s}\bigl(1+\lambda s/(S_0+s)\bigr)$ of (5) for "
            r"$\varepsilon=0.5$, $\alpha=1$, $S_0=1$ and $\lambda\in\{0,0.5,1,2,5\}$; $\lambda=0$ is the canonical M6B "
            r"denominator (1). All equal $\varepsilon^2$ at $s=0$, stay above $\varepsilon^2e^{-2\alpha s}$ (dotted) and "
            r"differ for every $s>0$ (7). (b) The value (8) of $N_{\varepsilon,\lambda}[1+|x|^2]$ at $x=0$ in $d=1$ as a "
            r"function of $\lambda$, for several $\varepsilon$: strictly increasing in $\lambda$, so the operators are "
            r"pairwise distinct. (c) The same value against $\varepsilon$: for each $\lambda$ it tends to the "
            r"unregularized quotient $-\Delta\psi/\psi=-2d$ (colours as in (a)) as $\varepsilon\downarrow0$, property 4 of Theorem 2.1. "
            r"The listed properties therefore do not select a unique closure (Remark 2.2: an additional "
            r"principle could)."))
    fig, axs = plt.subplots(1, 3, figsize=(DOUBLE, 2.4))
    ax = axs[0]
    s = np.linspace(0, 2.5, 800)
    for lam, c in zip(lams, cols):
        ax.plot(s, Dl(s, lam), color=c, lw=1.2, label=rf"$\lambda={lam:g}$")
    ax.plot(s, EPS**2 * np.exp(-2 * ALPHA * s), color=OI["grey"], lw=0.8, ls=":")
    ax.set_xlabel(r"$s=|\psi|^2$")
    ax.set_ylabel(r"$D_{\varepsilon,\lambda}(s)$")
    ax.set_xlim(0, 2.5)
    ax.set_ylim(0, 2.8)
    ax.legend(loc="upper left", fontsize=6.2)
    panel_label(ax, "a")
    ax = axs[1]
    L = np.linspace(0, 20, 400)
    for e, c in zip([0.25, 0.5, 1.0, 2.0], [OI["sky"], OI["blue"], OI["orange"], OI["vermillion"]]):
        ax.plot(L, N_at0(L, eps=e), color=c, lw=1.2)
        ax.text(20.5, N_at0(20.0, eps=e), rf"$\varepsilon={e:g}$", fontsize=6.3, color=c, va="center")
    ax.set_xlim(0, 27)
    ax.set_xlabel(r"family index $\lambda$")
    ax.set_ylabel(r"$N_{\varepsilon,\lambda}[1+x^2](0)$")
    panel_label(ax, "b")
    ax = axs[2]
    E = np.logspace(-3, 0.5, 300)
    for lam, c in zip(lams, cols):
        ax.semilogx(E, N_at0(lam, eps=E), color=c, lw=1.2)
    ax.axhline(-2, color=OI["grey"], lw=0.7, ls="--")
    ax.text(1.2e-3, -1.93, r"$-\Delta\psi/\psi=-2$", fontsize=6.6, color=OI["grey"])
    ax.text(1.2e-3, -0.55, r"colours: $\lambda$ as in (a)", fontsize=6.3)
    ax.set_xlabel(r"$\varepsilon$")
    ax.set_ylabel(r"$N_{\varepsilon,\lambda}[1+x^2](0)$")
    panel_label(ax, "c")
    fig.tight_layout(w_pad=1.0)
    ss = np.linspace(1e-6, 50, 20001)
    rec.check("D_{ε,λ}(0) = ε² for all λ", all(abs(Dl(0.0, l) - EPS**2) < 1e-15 for l in lams))
    rec.check("D_{ε,λ}(s) ≥ ε²e^{−2αs} > 0", all(np.all(Dl(ss, l) >= EPS**2 * np.exp(-2 * ALPHA * ss)) for l in lams))
    s7 = np.linspace(1e-6, 5, 5001)
    rec.check("(7): denominators pairwise distinct for s ∈ (0, 5]",
              all(np.all(np.abs(Dl(s7, a) - Dl(s7, b)) > 0) for i, a in enumerate(lams) for b in lams[i + 1:]))
    rec.check("(7): difference equals (λ₁ − λ₂)ε²e^{−2αs}s/(S₀ + s)",
              max(float(np.max(np.abs(Dl(s7, a) - Dl(s7, b) - (a - b) * EPS**2 * np.exp(-2 * ALPHA * s7) * s7 / (S0 + s7))))
                  for a in lams for b in lams) < 1e-14)
    rec.check("(8) strictly increasing in λ (hence injective)", all(np.all(np.diff(N_at0(L, eps=e)) > 0) for e in [0.25, 0.5, 1, 2]))
    import sympy as sp
    X, e_, a_, l_, S_ = sp.symbols("x epsilon alpha lambda S_0", positive=True)
    psi = 1 + X**2
    s_ = psi**2
    Nexpr = -sp.diff(psi, X, 2) * psi / (s_ + e_**2 * sp.exp(-2 * a_ * s_) * (1 + l_ * s_ / (S_ + s_)))
    rec.check("sympy: (8) from definition (6) with ψ = 1 + x², d = 1",
              sp.simplify(Nexpr.subs(X, 0) - (-2 / (1 + e_**2 * sp.exp(-2 * a_) * (1 + l_ / (S_ + 1))))) == 0)
    rec.check("ε → 0 limit is −2d", all(abs(N_at0(l, eps=1e-6) + 2) < 1e-10 for l in lams))
    evidence_tag(fig, "Evidence: analytical formulas (5)-(8) evaluated for sampled parameters.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def fields(n, m=MASS):
    """Cell-centred grid on (0, π)² with n interior points per side (Dirichlet ghost values 0)."""
    h = np.pi / (n + 1)
    x = np.arange(1, n + 1) * h
    X, Y = np.meshgrid(x, x, indexing="xy")
    c = np.sqrt(2 * m) / np.pi
    f = np.sin(X) * np.sin(2 * Y)
    g = np.sin(2 * X) * np.sin(Y)
    return X, Y, h, c * (f + 1j * g), c * (f - 1j * g), c


def lap_fd(u, h):
    p = np.pad(u, 1)
    return (p[2:, 1:-1] + p[:-2, 1:-1] + p[1:-1, 2:] + p[1:-1, :-2] - 4 * u) / h**2


def Ncan(psi, lap, eps=EPS, al=ALPHA):
    s = np.abs(psi) ** 2
    return -(lap * np.conj(psi)) / (s + eps**2 * np.exp(-2 * al * s))


def Fm(A, eps=EPS, al=ALPHA):
    return 5 * A / (A + eps**2 * np.exp(-2 * al * A))


def fig2(records):
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-dirichlet-counterexample",
        title="Two fields on (0, π)² with equal mass, Dirichlet data and curvature image, not related by a phase",
        statement="Theorem 3.1, (10)-(14)",
        evidence=["analytical", "numerical"],
        parameters=dict(eps=EPS, alpha=ALPHA, m=MASS, domain="(0, pi)^2", fd_grids=[16, 32, 64, 128, 256, 512]),
        caption=(
            r"Theorem 3.1 with $\varepsilon=0.5$, $\alpha=1$, $m=1$. (a, b) Phase $\arg\psi_\pm$ of "
            r"$\psi_\pm=c(f\pm ig)$, $f=\sin x\sin2y$, $g=\sin2x\sin y$, $c=\sqrt{2m}/\pi$ (cyclic colour map, "
            r"lightness scaled by $|\psi_\pm|$). At $P=(\pi/2,\pi/4)$ both equal $c$, while at $Q=(\pi/4,\pi/2)$ they are "
            r"$\pm ic$, so no constant phase maps one to the other. (c) The common curvature image "
            r"$F_m=5A_m/(A_m+\varepsilon^2e^{-2\alpha A_m})$, $A_m=|\psi_\pm|^2$, of (13). (d) Independent check: "
            r"$N_\varepsilon[\psi_\pm]$ computed with a second-order five-point Laplacian on $n\times n$ grids agrees with "
            r"$F_m$ at rate $h^2$; the two discrete images differ from each other only at roundoff level, because the discrete "
            r"Laplacian maps $\psi_-$ to the conjugate of its image of $\psi_+$."))
    fig, axs = plt.subplots(1, 4, figsize=(DOUBLE, 2.15), gridspec_kw=dict(width_ratios=[1, 1.13, 1.13, 1.15]))
    X, Y, h, pp, pm, c = fields(300)
    P, Q = (np.pi / 2, np.pi / 4), (np.pi / 4, np.pi / 2)
    from matplotlib.colors import hsv_to_rgb  # noqa: F401
    tw = plt.get_cmap("twilight_shifted")
    for ax, psi, lab, let in [(axs[0], pp, r"$\arg\psi_+$", "a"), (axs[1], pm, r"$\arg\psi_-$", "b")]:
        rgb = tw((np.angle(psi) + np.pi) / (2 * np.pi))[..., :3]
        amp = np.abs(psi) / np.abs(psi).max()
        rgb = 1 - (1 - rgb) * amp[..., None] ** 0.5
        ax.imshow(rgb, origin="lower", extent=[0, np.pi, 0, np.pi], interpolation="bilinear")
        for (px, py), nm in [(P, "P"), (Q, "Q")]:
            ax.plot(px, py, "o", ms=3.2, mfc="white", mec="black", mew=0.6)
            ax.text(px + 0.1, py + 0.08, nm, fontsize=7)
        ax.set_title(lab, fontsize=8, pad=3)
        ax.set_xticks([0, np.pi / 2, np.pi])
        ax.set_xticklabels(["0", r"$\pi/2$", r"$\pi$"], fontsize=6.5)
        ax.set_yticks([0, np.pi / 2, np.pi])
        ax.set_yticklabels(["0", r"$\pi/2$", r"$\pi$"], fontsize=6.5)
        ax.set_xlabel(r"$x$", labelpad=1)
        panel_label(ax, let)
    axs[0].set_ylabel(r"$y$", labelpad=3)
    from matplotlib.cm import ScalarMappable
    from matplotlib.colors import Normalize
    cbp = fig.colorbar(ScalarMappable(Normalize(-np.pi, np.pi), tw), ax=axs[1], fraction=0.046, pad=0.03)
    cbp.set_ticks([-np.pi, 0, np.pi])
    cbp.set_ticklabels([r"$-\pi$", "0", r"$\pi$"])
    cbp.ax.tick_params(labelsize=6)
    ax = axs[2]
    A = np.abs(pp) ** 2
    im = ax.imshow(Fm(A), origin="lower", extent=[0, np.pi, 0, np.pi], cmap="cividis", interpolation="bilinear")
    ax.set_title(r"$F_m=N_\varepsilon[\psi_\pm]$", fontsize=8, pad=3)
    ax.set_xticks([0, np.pi / 2, np.pi])
    ax.set_xticklabels(["0", r"$\pi/2$", r"$\pi$"], fontsize=6.5)
    ax.set_yticks([])
    ax.set_xlabel(r"$x$", labelpad=1)
    cb = fig.colorbar(im, ax=ax, fraction=0.046, pad=0.03)
    cb.ax.tick_params(labelsize=6)
    panel_label(ax, "c")
    ax = axs[3]
    ns = [16, 32, 64, 128, 256, 512]
    errs, diffs, hs = [], [], []
    for n in ns:
        Xn, Yn, hn, a, b, _ = fields(n)
        Na, Nb = Ncan(a, lap_fd(a, hn)), Ncan(b, lap_fd(b, hn))
        exact = Fm(np.abs(a) ** 2)
        errs.append(np.max(np.abs(Na - exact)))
        diffs.append(np.max(np.abs(Na - Nb)))
        hs.append(hn)
    hs, errs, diffs = map(np.array, (hs, errs, diffs))
    ax.loglog(hs, errs, "o-", color=OI["blue"], ms=3, lw=1.0, label=r"$\max|N_\varepsilon^h[\psi_+]-F_m|$")
    ax.loglog(hs, np.maximum(diffs, 1e-17), "s-", color=OI["vermillion"], ms=3, lw=1.0,
              label=r"$\max|N_\varepsilon^h[\psi_+]-N_\varepsilon^h[\psi_-]|$")
    ax.loglog(hs, errs[0] * (hs / hs[0]) ** 2, color=OI["grey"], lw=0.7, ls=":", label=r"$\propto h^2$")
    ax.set_xlabel(r"grid spacing $h$")
    ax.set_ylim(1e-20, 10)
    ax.legend(loc="lower left", fontsize=5.4)
    panel_label(ax, "d")
    fig.tight_layout(w_pad=1.4)
    # checks
    import sympy as sp
    x, y = sp.symbols("x y")
    f = sp.sin(x) * sp.sin(2 * y)
    g = sp.sin(2 * x) * sp.sin(y)
    rec.check("sympy: Δf = −5f and Δg = −5g (10)",
              sp.simplify(sp.diff(f, x, 2) + sp.diff(f, y, 2) + 5 * f) == 0 and sp.simplify(sp.diff(g, x, 2) + sp.diff(g, y, 2) + 5 * g) == 0)
    mm = sp.symbols("m", positive=True)
    cc = sp.sqrt(2 * mm) / sp.pi
    rec.check("sympy: ‖ψ±‖² = m (14)", sp.simplify(sp.integrate(cc**2 * (f**2 + g**2), (x, 0, sp.pi), (y, 0, sp.pi)) - mm) == 0)
    rec.check("sympy: f, g vanish on ∂Ω", all(sp.simplify(e) == 0 for e in [f.subs(x, 0), f.subs(x, sp.pi), f.subs(y, 0), f.subs(y, sp.pi),
                                                                           g.subs(x, 0), g.subs(x, sp.pi), g.subs(y, 0), g.subs(y, sp.pi)]))
    cp = float(np.sqrt(2 * MASS) / np.pi)
    vals = []
    for (px, py) in (P, Q):
        fv, gv = np.sin(px) * np.sin(2 * py), np.sin(2 * px) * np.sin(py)
        vals.append((cp * (fv - 1j * gv)) / (cp * (fv + 1j * gv)))
    rec.check("ψ−/ψ+ = 1 at P and −1 at Q (no constant phase)", abs(vals[0] - 1) < 1e-15 and abs(vals[1] + 1) < 1e-15,
              f"{vals[0]:.3g}, {vals[1]:.3g}")
    rate = np.polyfit(np.log(hs[2:]), np.log(errs[2:]), 1)[0]
    rec.check("finite-difference N_ε[ψ+] converges to F_m at second order", abs(rate - 2) < 0.05, f"observed order {rate:.3f}")
    rec.check("discrete images of ψ+ and ψ− agree to roundoff", float(diffs.max()) < 1e-10, f"max {diffs.max():.1e}")
    rec.check("F_m is real (imaginary part of N_ε[ψ+] from the exact Laplacian vanishes)",
              float(np.max(np.abs(Ncan(pp, -5 * pp).imag))) < 1e-15 and float(np.max(np.abs(Ncan(pp, -5 * pp).real - Fm(A)))) < 1e-14)
    evidence_tag(fig, "Evidence: analytical counterexample (sympy-verified); finite-difference cross-check.")
    save(fig, OUT, rec.stem)
    records.append(rec)


NOTES = dict(
    contribution=(
        "Two exact counterexamples for the regularized nonlinear curvature closure "
        "$N_\\varepsilon[\\psi]=-(\\Delta\\psi)\\bar\\psi/(|\\psi|^2+\\varepsilon^2e^{-2\\alpha|\\psi|^2})$: an infinite family of "
        "pairwise distinct operators sharing positivity, smoothness, node safety, global phase invariance and "
        "the unregularized limit (Theorem 2.1), and two smooth Dirichlet fields on $(0,\\pi)^2$ with the same mass "
        "and curvature image that are not related by a constant phase (Theorem 3.1)."),
    assumptions=[
        "$\\varepsilon>0$, $\\alpha\\in\\mathbb R$; Theorem 2.1 additionally fixes $S_0>0$; Theorem 3.1 uses $\\Omega=(0,\\pi)^2$, homogeneous Dirichlet data and mass $m>0$.",
        "Figures: $\\varepsilon=0.5$, $\\alpha=1$, $S_0=1$, $m=1$.",
    ],
    scope=[
        "The counterexamples concern closure uniqueness and injectivity of the stationary map only; they do not imply nonuniqueness for any time-dependent initial-value problem (Remark 4.2).",
        "Existence for an arbitrary prescribed forcing is not established; uniqueness could follow from an additional principle (Remark 2.2).",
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
