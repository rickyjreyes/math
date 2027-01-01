"""Figures for aiXiv:2612.13257 (v2).

Sharp L^2 resolvent bound for L = r + a(Δ + k⋆²)² on R^d (r > 0, a ≥ 0, k⋆ ≥ 0):
0 < G(k) = 1/(r + a(|k|² − k⋆²)²) ≤ 1/r with equality exactly on the shell |k| = k⋆
(Theorem 1), ‖L⁻¹‖ = 1/r approached but not attained for a > 0 (Proposition 1,
Remark 1), band selectivity (18)–(19), the periodic-box norm (20), and the classical
one-dimensional elastic-foundation Green function (22)–(23) showing that positivity of
the multiplier is not pointwise positivity of the kernel.  Section 6 maps these to Lean 4
declarations.

The manuscript presents the mathematics as classical; the figures do not claim novelty.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from scipy.integrate import quad  # noqa: E402
import sympy as sp  # noqa: E402

from common.style import (OI, DOUBLE, FigureRecord, save, panel_label, evidence_tag,  # noqa: E402
                          write_records)
from common.dag import lean_map  # noqa: E402
from common.readme import render  # noqa: E402
from common.lean_check import find_declarations, reference_graph, unchanged_since  # noqa: E402

AIXIV = "2612.13257"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
CERT_REV = "a9a5c32f86c6d417c24fedd9863e2f9b0402d009"
LEAN_FILES = ["lean/MathProofs/FourierMultiplierL2.lean", "lean/MathProofs/E16TorusRemark.lean",
              "lean/MathProofs/E58Certification.lean", "lean/MathProofs/E58GreenFunction.lean"]

R0, KS = 1.0, 1.0     # illustrative units r = 1, k⋆ = 1 (the statements hold for all r > 0, k⋆ ≥ 0)


def G(k, r=R0, a=1.0, ks=KS):
    return 1.0 / (r + a * (k**2 - ks**2) ** 2)


# ----------------------------------------------------------------------------------------
def fig1(records):
    avals = [0.0, 0.5, 2.0, 8.0]
    cols = [OI["grey"], OI["sky"], OI["blue"], OI["vermillion"]]
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-reciprocal-symbol",
        title="Reciprocal symbol: sharp bound, shell equality and band selectivity",
        statement="Theorem 1 (4)-(5); band selectivity (18)-(19)",
        evidence=["analytical"],
        parameters=dict(r=R0, kstar=KS, a_values=avals, a_heatmap=2.0),
        caption=(
            r"Reciprocal symbol $G(k)=1/(r+a(|k|^2-k_\star^2)^2)$ of $L=r+a(\Delta+k_\star^2)^2$ in "
            r"units $r=1$, $k_\star=1$. (a) Radial profiles for $a\in\{0,0.5,2,8\}$: $0<G\le1/r$, "
            r"with equality exactly on the shell $|k|=k_\star$ when $a>0$ and $G\equiv1/r$ when $a=0$ "
            r"(Theorem 1). (b) The same functions against the detuning $\delta=||k|^2-k_\star^2|$ "
            r"on logarithmic axes: $G$ decreases strictly in $\delta$ (18) and $G(\delta)\sim1/(a\delta^2)$ "
            r"as $\delta\to\infty$ (19, dotted). (c) $G$ on the plane $(k_1,k_2)$ for $a=2$; the "
            r"maximum $1/r$ is attained only on the circle $|k|=k_\star$ (dashed), a set of Lebesgue "
            r"measure zero. All curves are evaluated from the closed-form symbol; no approximation "
            r"is involved."))
    fig, axs = plt.subplots(1, 3, figsize=(DOUBLE, 2.35), gridspec_kw=dict(width_ratios=[1, 1, 1.02]))
    # (a)
    ax = axs[0]
    k = np.linspace(0, 2.2, 1201)
    for a, c in zip(avals, cols):
        ax.plot(k, G(k, a=a), color=c, lw=1.1, label=rf"$a={a:g}$")
    ax.axhline(1 / R0, color=OI["black"], lw=0.6, ls=(0, (4, 2)))
    ax.axvline(KS, color=OI["black"], lw=0.5, ls=":")
    ax.text(2.15, 1 / R0 + 0.03, r"$1/r$", ha="right", va="bottom", fontsize=7)
    ax.text(KS + 0.04, 0.03, r"$|k|=k_\star$", fontsize=7)
    ax.set_xlabel(r"$|k|/k_\star$")
    ax.set_ylabel(r"$r\,G(k)$")
    ax.set_xlim(0, 2.2)
    ax.set_ylim(0, 1.12)
    ax.legend(loc="upper right", bbox_to_anchor=(1.0, 0.93), fontsize=6.5, handlelength=1.4)
    panel_label(ax, "a")
    # (b)
    ax = axs[1]
    dl = np.logspace(-2.5, 2, 600)
    for a, c in zip(avals[1:], cols[1:]):
        ax.loglog(dl, 1 / (R0 + a * dl**2), color=c, lw=1.1)
        big = dl > np.sqrt(R0 / a) * 2
        ax.loglog(dl[big], 1 / (a * dl[big] ** 2), color=c, lw=0.8, ls=":")
    ax.axhline(1 / R0, color=OI["black"], lw=0.6, ls=(0, (4, 2)))
    ax.set_xlabel(r"detuning $\delta=||k|^2-k_\star^2|/k_\star^2$")
    ax.set_ylabel(r"$r\,G$")
    ax.set_ylim(1e-4, 2)
    ax.text(3e-3, 0.45, r"$1/r$", fontsize=7)
    ax.text(12, 3e-2, r"$1/(a\delta^2)$", fontsize=7)
    panel_label(ax, "b")
    # (c)
    ax = axs[2]
    x = np.linspace(-2, 2, 401)
    K1, K2 = np.meshgrid(x, x)
    Z = G(np.hypot(K1, K2), a=2.0)
    im = ax.pcolormesh(K1, K2, Z, cmap="cividis", shading="auto", vmin=0, vmax=1, rasterized=True)
    th = np.linspace(0, 2 * np.pi, 400)
    ax.plot(KS * np.cos(th), KS * np.sin(th), color="white", lw=0.8, ls=(0, (3, 2)))
    ax.set_aspect("equal")
    ax.set_xlabel(r"$k_1/k_\star$")
    ax.set_ylabel(r"$k_2/k_\star$")
    cb = fig.colorbar(im, ax=ax, fraction=0.046, pad=0.03)
    cb.set_label(r"$r\,G(k)$, $a=2$")
    cb.ax.tick_params(labelsize=6.5)
    panel_label(ax, "c")
    fig.tight_layout(w_pad=1.2)

    # checks
    dense = np.linspace(0, 3, 300001)
    ok = True
    for a in avals[1:]:
        g = G(dense, a=a)
        ok &= g.max() <= 1 / R0 + 1e-15
    rec.check("0 < G ≤ 1/r on a dense radial grid (a = 0.5, 2, 8)", ok and (G(dense, a=8).min() > 0))
    am = np.abs(dense[np.argmax(G(dense, a=2.0))] - KS)
    rec.check("argmax of G lies on the shell (to grid resolution 1e-5)", am <= 1e-5, f"|argmax − k⋆| = {am:.1e}")
    d0 = np.linspace(0.05, 5, 50)
    h = 1e-6
    fd = (1 / (R0 + 2 * (d0 + h) ** 2) - 1 / (R0 + 2 * (d0 - h) ** 2)) / (2 * h)
    ex = -(2 * 2 * d0) / (R0 + 2 * d0**2) ** 2
    err = np.max(np.abs(fd - ex) / np.abs(ex))
    rec.check("dG/dδ matches −2aδ/(r+aδ²)² (18), central differences", err < 1e-6, f"max rel err {err:.1e}")
    tail = (1 / (R0 + 2 * 1e4**2)) * (2 * 1e4**2)
    rec.check("G(δ)·aδ² → 1 (19), value at δ = 1e4", abs(tail - 1) < 1e-8, f"{tail:.12f}")
    evidence_tag(fig, "Evidence: analytical (closed-form symbol evaluated on a grid).")
    save(fig, OUT, rec.stem)
    records.append(rec)


# ----------------------------------------------------------------------------------------
def near_shell_ratio(eps, r=R0, a=1.0, ks=KS):
    """‖L⁻¹f_ε‖/‖f_ε‖ for f̂_ε = indicator of E_ε in d = 2.  In d = 2, dk = π d(|k|²), so the
    ratio squared is the average of G² over q = |k|² ∈ (max(0, k⋆²−ε), k⋆²+ε)."""
    lo, hi = max(0.0, ks**2 - eps), ks**2 + eps
    f = lambda q: 1.0 / (r + a * (q - ks**2) ** 2) ** 2  # noqa: E731
    val, _ = quad(f, lo, hi, points=[ks**2], epsabs=0, epsrel=1e-13, limit=200)
    return np.sqrt(val / (hi - lo))


def closed_form_ratio(eps, r=R0, a=1.0):
    """Closed form of the same average when ε ≤ k⋆² (symmetric interval)."""
    F = lambda t: t / (2 * r * (r + a * t * t)) + np.arctan(t * np.sqrt(a / r)) / (2 * r * np.sqrt(a * r))  # noqa: E731
    return np.sqrt((F(eps) - F(-eps)) / (2 * eps))


def lattice_max(L, d, r=R0, a=1.0, ks=KS):
    m = int(np.ceil(ks * L / (2 * np.pi))) + 2
    n = np.arange(-m, m + 1)
    if d == 1:
        q = (2 * np.pi * n / L) ** 2
    else:
        N1, N2 = np.meshgrid(n, n)
        q = (2 * np.pi / L) ** 2 * (N1**2 + N2**2)
    return np.max(1.0 / (r + a * (q - ks**2) ** 2))


def fig2(records):
    a = 1.0
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-norm-approach-and-periodic-box",
        title="Operator norm 1/r: approached by near-shell inputs on R^d, attained on the torus only at resonant periods",
        statement="Proposition 1 (10), (12)-(14); Remark 1 (non-attainment); periodic box (20)",
        evidence=["analytical", "numerical"],
        parameters=dict(r=R0, a=a, kstar=KS, d_continuum=2, L_range=[2, 20], d_torus=[1, 2]),
        caption=(
            r"(a) Norm ratio $\|L^{-1}f_\varepsilon\|_2/\|f_\varepsilon\|_2$ for the near-shell "
            r"inputs of Proposition 1 with $\hat f_\varepsilon=\mathbf 1_{E_\varepsilon}$, "
            r"$E_\varepsilon=\{||k|^2-k_\star^2|<\varepsilon\}$, in $d=2$ ($r=a=k_\star=1$), computed by "
            r"adaptive quadrature of $\int_{E_\varepsilon}G^2/|E_\varepsilon|$ (and, for "
            r"$\varepsilon\le k_\star^2$, in closed form). It lies between the lower bound "
            r"$1/(r+a\varepsilon^2)$ of (14) and $1/r$, tends to $1/r$ as $\varepsilon\downarrow0$, "
            r"and is strictly below $1/r$ for every $\varepsilon>0$, consistent with Remark 1: the norm "
            r"is approached but not attained. The kink at $\varepsilon=k_\star^2$ is where $E_\varepsilon$ "
            r"changes from an annulus to a disc. (b) On the periodic box $\mathbb T^d_L$ the norm is "
            r"$\max_{k\in\Lambda}G(k)$ with $\Lambda=(2\pi/L)\mathbb Z^d$ (20). It equals $1/r$ exactly "
            r"at the periods where a lattice vector lies on the shell, $L=2\pi|n|/k_\star$ with $|n|^2$ "
            r"an integer (d=1) or a sum of two squares (d=2) (markers), and is strictly smaller "
            r"otherwise."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.45), gridspec_kw=dict(width_ratios=[1, 1.35]))
    ax = axs[0]
    eps = np.logspace(-3, 1, 120)
    rat = np.array([near_shell_ratio(e, a=a) for e in eps])
    ax.semilogx(eps, R0 * rat, color=OI["blue"], lw=1.3, label=r"$\|L^{-1}f_\varepsilon\|/\|f_\varepsilon\|$")
    ax.semilogx(eps, R0 / (R0 + a * eps**2), color=OI["orange"], lw=1.0, ls="--",
                label=r"lower bound $1/(r+a\varepsilon^2)$ (14)")
    ax.axhline(1.0, color=OI["black"], lw=0.6, ls=(0, (4, 2)))
    ax.text(1.2e-3, 1.02, r"$\|L^{-1}\|=1/r$ (not attained)", fontsize=6.8, va="bottom")
    ax.set_xlabel(r"shell half-width $\varepsilon$")
    ax.set_ylabel(r"ratio $\times\,r$")
    ax.set_ylim(0, 1.12)
    ax.legend(loc="lower left", fontsize=6.4)
    panel_label(ax, "a")

    ax = axs[1]
    Ls = np.linspace(2, 20, 7201)
    m1 = np.array([lattice_max(L, 1, a=a) for L in Ls])
    m2 = np.array([lattice_max(L, 2, a=a) for L in Ls])
    ax.plot(Ls, R0 * m2, color=OI["vermillion"], lw=2.4, alpha=0.55, solid_capstyle="butt",
            label=r"$d=2$")
    ax.plot(Ls, R0 * m1, color=OI["blue"], lw=0.9, label=r"$d=1$")
    res1 = [2 * np.pi * n / KS for n in (1, 2, 3)]
    s2 = sorted({i * i + j * j for i in range(0, 5) for j in range(0, 5) if 0 < i * i + j * j})
    res2 = [2 * np.pi * np.sqrt(s) / KS for s in s2 if 2 * np.pi * np.sqrt(s) / KS <= 20]
    ax.plot(res2, [1.0] * len(res2), "o", ms=3.2, mfc="white", mec=OI["vermillion"], mew=0.9)
    ax.plot(res1, [1.0] * len(res1), "o", ms=2.0, color=OI["blue"])
    ax.axhline(1.0, color=OI["black"], lw=0.6, ls=(0, (4, 2)))
    ax.set_xlabel(r"period $L$ (units $1/k_\star$)")
    ax.set_ylabel(r"$r\,\|L^{-1}\|_{L^2(\mathbb{T}^d_L)}$")
    ax.set_xlim(2, 20)
    ax.set_ylim(0, 1.12)
    ax.legend(loc="lower right", fontsize=6.5)
    panel_label(ax, "b")
    fig.tight_layout(w_pad=1.5)

    rec.check("ratio in [1/(r+aε²), 1/r) for all ε on the grid",
              bool(np.all(rat >= 1 / (R0 + a * eps**2) - 1e-14) and np.all(rat < 1 / R0)),
              f"max ratio·r = {rat.max():.12f}")
    small = eps <= KS**2
    cf = np.array([closed_form_ratio(e, a=a) for e in eps[small]])
    dev = np.max(np.abs(cf - rat[small]) / cf)
    rec.check("quadrature agrees with closed form (ε ≤ k⋆²)", dev < 1e-10, f"max rel dev {dev:.1e}")
    at = [lattice_max(L, 1, a=a) for L in res1] + [lattice_max(L, 2, a=a) for L in res2]
    rec.check("lattice max equals 1/r at resonant periods", max(abs(np.array(at) - 1 / R0)) < 1e-12,
              f"{len(at)} resonant periods, max |max G − 1/r| = {max(abs(np.array(at) - 1 / R0)):.1e}")
    nonres = Ls[np.min(np.abs(Ls[:, None] - np.array(res2)[None, :]), axis=1) > 1e-2]
    vals = np.array([lattice_max(L, 2, a=a) for L in nonres])
    rec.check("lattice max strictly below 1/r away from resonant periods (d = 2)",
              bool(np.all(vals < 1 / R0)), f"{len(nonres)} periods, max r·maxG = {vals.max():.6f}")
    evidence_tag(fig, "Evidence: (a) numerical quadrature of an exact formula, cross-checked in closed form; (b) exact lattice maximisation.")
    save(fig, OUT, rec.stem)
    records.append(rec)


# ----------------------------------------------------------------------------------------
def green(x, r, a):
    b = (r / a) ** 0.25
    t = b * np.abs(x) / np.sqrt(2)
    return np.exp(-t) * (np.cos(t) + np.sin(t)) / (2 * np.sqrt(2) * a**0.25 * r**0.75)


def fig3(records):
    r, a = 1.0, 1.0
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F3", stem="fig3-green-function",
        title="Positive multiplier, sign-changing kernel: the d = 1, k⋆ = 0 Green function",
        statement="Section 5, equations (21)-(23); Lean E58Green.sign_change, not_pointwise_bound",
        evidence=["analytical", "numerical"],
        parameters=dict(d=1, kstar=0, r=r, a=a, fft_box=400.0, fft_N=2**15),
        caption=(
            r"Classical Green function of $L=r+a\,d^4/dx^4$ on $\mathbb R$ ($d=1$, $k_\star=0$), "
            r"$g(x)=(2\sqrt2a^{1/4}r^{3/4})^{-1}e^{-t}(\cos t+\sin t)$, $t=b|x|/\sqrt2$, $b=(r/a)^{1/4}$ "
            r"(22). (a) $r\,g$ for $r=a=1$ (line) and the inverse discrete Fourier transform of "
            r"$1/(r+ak^4)$ on a periodic box of length 400 (markers, every 40th point). Although "
            r"$\hat g(k)=1/(r+ak^4)>0$ for all $k$, $g$ changes sign; at $t=\pi$, "
            r"$g=-(2\sqrt2a^{1/4}r^{3/4})^{-1}e^{-\pi}<0$. (b) $r\,g(0)=(r/a)^{1/4}/(2\sqrt2)$ against "
            r"$r/a$: the Fourier bound $G\le1/r$ gives no pointwise bound, since $g(0)>1/r$ exactly when "
            r"$r>64a$ (23). As the manuscript notes, this comparison is between quantities of "
            r"different physical dimension and holds only in fixed units or nondimensional "
            r"variables. The manuscript's formal kernel results cover $k_\star=0$ only."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.45), gridspec_kw=dict(width_ratios=[1.35, 1]))
    ax = axs[0]
    c = (r / a) ** 0.25 / np.sqrt(2)
    x = np.linspace(-12, 12, 2001)
    gx = green(x, r, a)
    # numerical inverse Fourier transform on a large periodic box
    Lb, N = 400.0, 2**15
    xs = (np.arange(N) - N // 2) * (Lb / N)
    k = 2 * np.pi * np.fft.fftfreq(N, d=Lb / N)
    gnum = np.real(np.fft.fftshift(np.fft.ifft(1.0 / (r + a * k**4)))) * N / Lb
    sel = np.abs(xs) <= 12
    ax.axhline(0, color=OI["grey"], lw=0.5)
    ax.plot(x, r * gx, color=OI["blue"], lw=1.3, label=r"closed form (22)")
    ax.plot(xs[sel][::40], r * gnum[sel][::40], "o", ms=2.4, mfc="none", mec=OI["vermillion"], mew=0.7,
            label=r"inverse FFT of $1/(r+ak^4)$")
    xp = np.pi / c
    gp = green(xp, r, a)
    for s in (-1, 1):
        ax.plot([s * xp], [r * gp], "s", ms=3.2, color=OI["black"])
    ax.annotate(r"$t=\pi$: $g<0$", xy=(xp, r * gp), xytext=(xp + 1.2, r * gp - 0.09), fontsize=6.8,
                arrowprops=dict(arrowstyle="-", lw=0.5, color=OI["black"]))
    ax.set_xlabel(r"$x$ (units with $r=a=1$)")
    ax.set_ylabel(r"$r\,g(x)$")
    ax.set_xlim(-12, 12)
    ax.set_ylim(-0.14, 0.42)
    ax.legend(loc="upper right", fontsize=6.4)
    panel_label(ax, "a")

    ax = axs[1]
    ra = np.logspace(0, 4, 400)
    ax.loglog(ra, ra**0.25 / (2 * np.sqrt(2)), color=OI["blue"], lw=1.3, label=r"$r\,g(0)=(r/a)^{1/4}/(2\sqrt{2})$")
    ax.axhline(1.0, color=OI["black"], lw=0.6, ls=(0, (4, 2)))
    ax.axvline(64, color=OI["vermillion"], lw=0.8, ls=":")
    ax.fill_between(ra, 1e-3, 1e3, where=ra > 64, color=OI["vermillion"], alpha=0.08, lw=0)
    ax.text(120, 0.42, r"$r>64a$:" "\n" r"$g(0)>1/r$", fontsize=6.8, color=OI["vermillion"])
    ax.text(1.3, 1.08, r"$r\,g(0)=1$", fontsize=6.8)
    ax.set_xlabel(r"$r/a$ (fixed units)")
    ax.set_ylabel(r"$r\,g(0)$")
    ax.set_ylim(0.3, 4)
    ax.set_xlim(1, 1e4)
    from matplotlib.ticker import FixedLocator, NullLocator, FormatStrFormatter
    ax.yaxis.set_major_locator(FixedLocator([0.3, 0.5, 1, 2, 4]))
    ax.yaxis.set_minor_locator(NullLocator())
    ax.yaxis.set_major_formatter(FormatStrFormatter("%g"))
    ax.legend(loc="upper left", fontsize=6.4)
    panel_label(ax, "b")
    fig.tight_layout(w_pad=1.5)

    dev = np.max(np.abs(gnum[sel] - green(xs[sel], r, a)))
    kmax = np.pi * N / Lb
    trunc = 1.0 / (3 * np.pi * a * kmax**3)   # ∫_{|k|>kmax} dk / (2π a k⁴): spectral truncation
    rec.check("closed form (22) equals the inverse FFT of 1/(r+ak⁴) within the truncation estimate "
              "k_max⁻³/(3πa) (box 400, N = 2^15)", dev <= 1.2 * trunc,
              f"max |Δg| = {dev:.2e}, truncation estimate {trunc:.2e}")
    rec.check("g(π/c) = −(2√2 a^{1/4} r^{3/4})^{-1} e^{-π} < 0",
              abs(gp + np.exp(-np.pi) / (2 * np.sqrt(2))) < 1e-15 and gp < 0, f"g = {gp:.6f}")
    # symbolic: a h'''' + r h = 0 off the origin, matching conditions (Section 5)
    X, A_, Rs = sp.symbols("x a r", positive=True)
    cc = (Rs / A_) ** sp.Rational(1, 4) / sp.sqrt(2)
    hh = sp.exp(-cc * X) * (sp.cos(cc * X) + sp.sin(cc * X))
    ode = sp.simplify(A_ * sp.diff(hh, X, 4) + Rs * hh)
    d1 = sp.simplify(sp.diff(hh, X).subs(X, 0))
    d3 = sp.simplify(sp.diff(hh, X, 3).subs(X, 0) - 4 * cc**3)
    Cn = 1 / (2 * sp.sqrt(2) * A_ ** sp.Rational(1, 4) * Rs ** sp.Rational(3, 4))
    jump = sp.simplify(A_ * Cn * 8 * cc**3 - 1)
    rec.check("sympy: a h'''' + r h = 0 for x > 0, h'(0+) = 0, h'''(0+) = 4c³, a·C·8c³ = 1",
              ode == 0 and d1 == 0 and d3 == 0 and jump == 0)
    crit = sp.solve(sp.Eq((Rs) ** sp.Rational(1, 4) / (2 * sp.sqrt(2)), 1), Rs)
    rec.check("r g(0) = 1 exactly at r/a = 64", crit == [64], f"solution {crit}")
    evidence_tag(fig, "Evidence: analytical closed form; numerical inverse FFT cross-check; symbolic verification of the ODE and jump.")
    save(fig, OUT, rec.stem)
    records.append(rec)


# ----------------------------------------------------------------------------------------
GROUPS = [
    ("Theorem 1: (4), (5)", ["G_le", "G_eq_iff", "exists_shell", "theorem_e58"]),
    ("Proposition 1, Remark 1:\nresolvent, (10), non-attainment",
     ["solves_iff", "Linv", "bw_sq_le_ell", "resolvent", "near_shell", "not_attained",
      "attained_of_a_zero"]),
    ("(16): coercivity on the\ntyped $H^4$ domain", ["Lh4", "coercivity"]),
    ("(18)-(20): band selectivity,\nperiodic box", ["band_selectivity", "LinvT", "opNorm_multT",
                                                    "periodic_box"]),
    ("Section 5: (22), (23),\nsign change", ["fourier_hG", "pair_sum", "fourier_g", "inversion",
                                             "distrib", "ode", "sign_change", "not_pointwise_bound"]),
    ("Section 7: parameter\nfailure cases", ["scope"]),
]
NS = {n: ("E58Green" if g.startswith("Section 5") else "E58Cert") for g, ds in GROUPS for n in ds}


def fig4(records):
    names = [d for _, ds in GROUPS for d in ds]
    found = find_declarations([f"{NS[n]}.{n}" for n in names])
    edges, _ = reference_graph(names, LEAN_FILES[2:])
    same = unchanged_since(CERT_REV, LEAN_FILES)
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F4", stem="fig4-lean-declaration-map",
        title="Correspondence between manuscript statements and Lean 4 declarations",
        statement="Section 6.6 summary of exported statements (namespaces ReyesMath.E58Cert, ReyesMath.E58Green)",
        evidence=["formalized"],
        parameters=dict(lean_files=LEAN_FILES, repo_revision="35a12ab8290c",
                        certified_revision_cited=CERT_REV[:12]),
        caption=(
            r"Lean 4 declarations named in Section 6 (namespaces \texttt{ReyesMath.E58Cert} and "
            r"\texttt{ReyesMath.E58Green}, modules \texttt{E58Certification.lean} and "
            r"\texttt{E58GreenFunction.lean}), grouped under the statements they correspond to; a few "
            r"supporting declarations discussed in Sections 6.2-6.5 are included. Arrows mean that "
            r"the body of the target refers to the source, extracted from the Lean source; grey arrows "
            r"cross groups. The four modules are byte-identical at the cited certified revision "
            r"a9a5c32 and at the pinned revision 35a12ab. Kernel checking is the manuscript's cited "
            r"historical build and was not rerun here. The formal kernel results cover $d=1$, "
            r"$k_\star=0$ only; no nonzero-shell kernel theorem, nonlinear PDE theorem or physical "
            r"claim is formalized."))
    missing = [k for k, v in found.items() if not v]
    rec.check(f"all {len(names)} declarations exist in the pinned Lean source", not missing,
              f"missing: {missing}" if missing else f"{len(names)}/{len(names)} found")
    rec.check("reference edges extracted from Lean bodies", len(edges) > 0, f"{len(edges)} edges")
    rec.check("Lean modules unchanged between certified a9a5c32 and pinned 35a12ab", same is True,
              {True: "git diff empty", False: "files differ", None: "certified revision unavailable"}[same])
    fig, ax = plt.subplots()
    lean_map(ax, GROUPS, edges, col_gap=3.2, row_gap=0.72, fontsize=6.2, unit=0.45,
             columns=[0, 1, 2, 3, 2, 0])
    evidence_tag(fig, "Evidence: formal correspondence and references read from Lean source at 35a12ab; no kernel run performed for this figure.")
    save(fig, OUT, rec.stem)
    records.append(rec)


NOTES = dict(
    contribution=(
        "A Lean 4/Mathlib formalisation, with explicit normalisations and hypotheses, of classical "
        "facts about $L=r+a(\\Delta+k_\\star^2)^2$ on $\\mathbb R^d$ with $r>0$, $a\\ge0$, $k_\\star\\ge0$: "
        "$0<G(k)\\le1/r$ with equality exactly on $|k|=k_\\star$ (Theorem 1); $\\|L^{-1}\\|_{L^2\\to L^2}=1/r$, "
        "approached by near-shell inputs but not attained when $a>0$ (Proposition 1, Remark 1); the "
        "coercivity proof (16); band selectivity (18)-(19); the periodic-box norm (20); and the "
        "classical $d=1$, $k_\\star=0$ Green function (22) showing that multiplier positivity is not "
        "kernel positivity, with the fixed-unit comparison (23)."),
    assumptions=[
        "$r>0$, $a\\ge0$, $k_\\star\\ge0$, $d\\ge1$; Fourier convention $\\hat u(k)=\\int e^{-ik\\cdot x}u\\,dx$.",
        "Kernel formula (22): $d=1$, $k_\\star=0$, $r>0$, $a>0$. Comparison (23) is in fixed units only.",
        "Periodic box: $\\mathbb T^d_L$, $\\Lambda=(2\\pi/L)\\mathbb Z^d$, $L>0$.",
        "Figures use illustrative units $r=1$, $k_\\star=1$ (F1, F2) and $r=a=1$ (F3); the statements hold for all admissible parameters.",
    ],
    scope=[
        "The manuscript states that the bounded linear response does not by itself establish nonlinear pattern stability, spatial localisation or physical wavelength selection; the figures make no such claim.",
        "F2(a) plots an exactly defined ratio evaluated by quadrature; it illustrates, and does not replace, the proof of non-attainment.",
        "F3 illustrates only the $k_\\star=0$ kernel; no statement about nonzero-shell kernels is implied.",
    ],
    formal=("Section 6 cites Lean v4.23.0 / Mathlib builds at revision a9a5c32 for "
            "`FourierMultiplierL2.lean`, `E16TorusRemark.lean`, `E58Certification.lean` and "
            "`E58GreenFunction.lean`. F4 checks that the named declarations exist at the pinned revision, "
            "that the four modules are unchanged since a9a5c32, and extracts references between "
            "declarations; it does not rerun the kernel. Lean verification concerns the mathematical "
            "statements only and implies no physical validation."),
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
