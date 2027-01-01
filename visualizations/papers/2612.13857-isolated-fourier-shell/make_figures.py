"""Figures for aiXiv:2612.13857 (v1).

A square-integrable function on R^d whose Fourier transform is supported on one shell
|ξ| = k₀ vanishes (Theorem 1), so the free Helmholtz equation and P(−Δ)u = λu have no nonzero
L² solutions (Corollaries 2-3); modulated wave packets u_R show that a fixed carrier does not
fix the envelope scale (Proposition 5).
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from scipy.integrate import quad  # noqa: E402

from common.style import OI, DOUBLE, FigureRecord, save, panel_label, evidence_tag, write_records  # noqa: E402
from common.readme import render  # noqa: E402

AIXIV = "2612.13857"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
K0, RHO = 8.0, 1.0


def fhat(xi, rho=RHO):
    """Smooth bump with compact support in (−ρ, ρ); f = inverse FT is Schwartz."""
    xi = np.asarray(xi, float)
    s = xi / rho
    out = np.zeros_like(xi)
    m = np.abs(s) < 1
    out[m] = np.exp(-1.0 / (1 - s[m] ** 2))
    return out


def f_of_x(x):
    """f(x) = (2π)^{-1/2} ∫ f̂(ξ) e^{ixξ} dξ (f̂ even, so f is real and even); quadrature."""
    xi = np.linspace(-RHO, RHO, 4001)
    w = fhat(xi)
    dxi = xi[1] - xi[0]
    return (np.cos(np.outer(x, xi)) @ w) * dxi / np.sqrt(2 * np.pi)


def fig1(records):
    Rs = [1.0, 2.0, 4.0]
    cols = [OI["vermillion"], OI["blue"], OI["green"]]
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-carrier-versus-envelope",
        title="Fixed carrier k₀, free envelope scale R: the wave-packet family of Proposition 5",
        statement="Proposition 5, (14)-(19)",
        evidence=["analytical", "numerical", "illustrative"],
        parameters=dict(d=1, k0=K0, rho=RHO, R_values=Rs, fhat="exp(-1/(1-(xi/rho)^2)) on |xi| < rho"),
        caption=(
            r"Proposition 5 in $d=1$ with carrier $k_0=8$, $\omega_0=+1$, and $f$ the inverse Fourier transform "
            r"of the smooth bump $\hat f(\xi)=e^{-1/(1-\xi^2)}$ on $|\xi|<\rho=1$ ($f$ is Schwartz). "
            r"(a) $\mathrm{Re}\,u_R$ and the envelope $|u_R|=R^{-1/2}|f(x/R)|$ for $R=1,2,4$ (offset vertically). "
            r"(b) $|\hat u_R(\xi)|=R^{1/2}|\hat f(R(\xi-k_0))|$, supported in $B(k_0,\rho/R)$ (17), so every "
            r"component satisfies $||\xi|-k_0|<\rho/R$ (19). (c) Over a range of $R$, $\|u_R\|_2$ stays equal to "
            r"$\|f\|_2$ (15) while $\||x|u_R\|_2=R\,\||x|f\|_2$ grows linearly (18) and the bandwidth $\rho/R$ "
            r"shrinks. The packets are kinematic constructions and are not claimed to solve any equation; "
            r"each has spectral content off the exact shell, consistent with Theorem 1."))
    fig, axs = plt.subplots(1, 3, figsize=(DOUBLE, 2.5), gridspec_kw=dict(width_ratios=[1.25, 1, 1]))
    x = np.linspace(-30, 30, 6001)
    fx = f_of_x(x)
    ax = axs[0]
    for i, (R, c) in enumerate(zip(Rs, cols)):
        env = R ** -0.5 * f_of_x(x / R)
        off = -i * 0.55
        ax.plot(x, env * np.cos(K0 * x) + off, color=c, lw=0.5)
        ax.plot(x, env + off, color=OI["black"], lw=0.7)
        ax.plot(x, -env + off, color=OI["black"], lw=0.7)
        ax.text(28, off + 0.12, rf"$R={R:g}$", ha="right", fontsize=6.8, color=c)
    ax.set_xlim(-30, 30)
    ax.set_yticks([])
    ax.set_xlabel(r"$x$")
    ax.set_ylabel(r"$\mathrm{Re}\,u_R$, $\pm|u_R|$ (offset)")
    panel_label(ax, "a")
    ax = axs[1]
    xi = np.linspace(K0 - 1.4, K0 + 1.4, 2001)
    for R, c in zip(Rs, cols):
        ax.plot(xi, R**0.5 * fhat(R * (xi - K0)), color=c, lw=1.2, label=rf"$R={R:g}$")
        ax.axvspan(K0 - RHO / R, K0 + RHO / R, color=c, alpha=0.06, lw=0)
    ax.axvline(K0, color=OI["black"], lw=0.5, ls=":")
    ax.set_xlabel(r"$\xi$")
    ax.set_ylabel(r"$|\hat u_R(\xi)|$")
    ax.set_xlim(K0 - 1.4, K0 + 1.4)
    ax.legend(loc="upper right", fontsize=6.3)
    panel_label(ax, "b")
    ax = axs[2]
    Rg = np.logspace(-0.3, 0.9, 12)
    dx = x[1] - x[0]
    xx = np.linspace(-400, 400, 80001)
    dxx = xx[1] - xx[0]
    n2, mom = [], []
    for R in Rg:
        u = R ** -0.5 * f_of_x(xx / R)
        n2.append(np.sqrt(np.sum(u**2) * dxx))
        mom.append(np.sqrt(np.sum((xx * u) ** 2) * dxx))
    n2, mom = np.array(n2), np.array(mom)
    f0 = np.sqrt(np.sum(f_of_x(xx) ** 2) * dxx)
    xf = np.sqrt(np.sum((xx * f_of_x(xx)) ** 2) * dxx)
    ax.loglog(Rg, n2 / f0, "o-", color=OI["black"], ms=2.5, lw=0.9, label=r"$\|u_R\|_2/\|f\|_2$")
    ax.loglog(Rg, mom / xf, "s-", color=OI["blue"], ms=2.5, lw=0.9, label=r"$\||x|u_R\|_2/\||x|f\|_2$")
    ax.loglog(Rg, RHO / Rg, color=OI["orange"], lw=1.0, ls="--", label=r"bandwidth $\rho/R$")
    ax.set_xlabel(r"envelope scale $R$")
    ax.legend(loc="upper left", fontsize=6.0)
    ax.set_ylim(0.1, 20)
    from matplotlib.ticker import FixedLocator, NullLocator, FormatStrFormatter
    ax.xaxis.set_major_locator(FixedLocator([0.5, 1, 2, 4, 8]))
    ax.xaxis.set_minor_locator(NullLocator())
    ax.xaxis.set_major_formatter(FormatStrFormatter("%g"))
    panel_label(ax, "c")
    fig.tight_layout(w_pad=1.0)
    del dx, fx
    rec.check("(15) ‖u_R‖₂ = ‖f‖₂ (quadrature, 12 values of R)", float(np.max(np.abs(n2 / f0 - 1))) < 1e-6,
              f"max rel dev {np.max(np.abs(n2 / f0 - 1)):.1e}")
    rec.check("(18) ‖|x|u_R‖₂ = R‖|x|f‖₂", float(np.max(np.abs(mom / xf / Rg - 1))) < 1e-4,
              f"max rel dev {np.max(np.abs(mom / xf / Rg - 1)):.1e}")
    rec.check("(17) û_R vanishes outside B(k₀, ρ/R)",
              all(np.all(fhat(R * (xi[np.abs(xi - K0) >= RHO / R] - K0)) == 0) for R in Rs))
    # Plancherel check for f (unitary convention (1))
    pl = abs(f0**2 - quad(lambda s: fhat(np.array([s]))[0] ** 2, -RHO, RHO, epsabs=0, epsrel=1e-12)[0]) / f0**2
    rec.check("Plancherel ‖f‖₂ = ‖f̂‖₂ (unitary convention)", pl < 1e-6, f"rel dev {pl:.1e}")
    evidence_tag(fig, "Evidence: identities (15)-(18) are analytical; curves evaluated by quadrature for one illustrative f.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def fig2(records):
    sig = 0.6
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-null-shells",
        title="Why shells carry no L² mass, and the shells of a polynomial dispersion relation",
        statement="Theorem 1 proof (6)-(8); Corollary 3 (13)",
        evidence=["analytical", "numerical", "illustrative"],
        parameters=dict(d=2, k0=2.0, sigma=sig, P="t^3 - 11.25 t^2 + 35.25 t", lam=25.0),
        caption=(
            r"(a) Corollary 3 with the illustrative nonconstant polynomial $P(t)=t^3-11.25t^2+35.25t$ and "
            r"$\lambda=25$, so $P(t)-\lambda=(t-1)(t-4)(t-6.25)$: the symbol $P(|\xi|^2)-\lambda$ on "
            r"$\mathbb R^2$ (diverging colours) vanishes exactly on the three shells $|\xi|=1,2,2.5$ (white), "
            r"which contain the Fourier support of any distributional solution (13). (b) For a fixed "
            r"$L^2$ function on $\mathbb R^2$ ($\hat u$ a Gaussian of width $\sigma=0.6$ centred at $(2,0)$), the "
            r"$L^2$ mass in the tube $\{||\xi|-k_0|<\delta\}$ around $k_0=2$ and the tube's area $4\pi k_0\delta$ both "
            r"tend to zero linearly as $\delta\to0$, computed by quadrature; the shell itself has measure zero, "
            r"which is the mechanism of (6)-(8). The function and polynomial are illustrative."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE * 0.85, 2.7))
    ax = axs[0]
    g = np.linspace(-3, 3, 601)
    X, Y = np.meshgrid(g, g)
    t = X**2 + Y**2
    Z = (t - 1) * (t - 4) * (t - 6.25)
    vm = 15
    im = ax.pcolormesh(X, Y, np.clip(Z, -vm, vm), cmap="PuOr_r", vmin=-vm, vmax=vm, shading="auto", rasterized=True)
    th = np.linspace(0, 2 * np.pi, 400)
    for rr in (1, 2, 2.5):
        ax.plot(rr * np.cos(th), rr * np.sin(th), color="white", lw=1.0)
    ax.set_aspect("equal")
    ax.set_xlabel(r"$\xi_1$")
    ax.set_ylabel(r"$\xi_2$")
    cb = fig.colorbar(im, ax=ax, fraction=0.046, pad=0.03)
    cb.set_label(r"$P(|\xi|^2)-\lambda$ (clipped)")
    cb.ax.tick_params(labelsize=6.5)
    panel_label(ax, "a")
    ax = axs[1]
    k0 = 2.0
    c = np.array([2.0, 0.0])

    def dens(r, th):
        return np.exp(-((r * np.cos(th) - c[0]) ** 2 + (r * np.sin(th) - c[1]) ** 2) / (2 * sig**2)) ** 2

    total = np.pi * sig**2          # ∫ e^{-|ξ-c|²/σ²} dξ
    ds = np.logspace(-4, 0, 30)
    mass = []
    for dl in ds:
        val, _ = quad(lambda r: r * quad(lambda th: dens(r, th), -np.pi, np.pi, epsabs=0, epsrel=1e-11)[0],
                      k0 - dl, k0 + dl, epsabs=0, epsrel=1e-11)
        mass.append(val / total)
    mass = np.array(mass)
    ax.loglog(ds, mass, color=OI["blue"], lw=1.2, label=r"mass fraction in tube")
    ax.loglog(ds, 4 * np.pi * k0 * ds, color=OI["orange"], lw=1.0, ls="--", label=r"tube area $4\pi k_0\delta$")
    ax.loglog(ds, ds, color=OI["grey"], lw=0.7, ls=":", label=r"slope 1")
    ax.set_xlabel(r"tube half-width $\delta$")
    ax.set_ylabel(r"measure / mass")
    ax.legend(loc="upper left", fontsize=6.3)
    panel_label(ax, "b")
    fig.tight_layout(w_pad=1.2)
    import sympy as sp
    tt = sp.symbols("t")
    rec.check("sympy: P(t) − 25 = (t − 1)(t − 4)(t − 6.25)",
              sp.expand(tt**3 - sp.Rational(45, 4) * tt**2 + sp.Rational(141, 4) * tt - 25 - (tt - 1) * (tt - 4) * (tt - sp.Rational(25, 4))) == 0)
    rec.check("tube mass → 0 monotonically as δ → 0", bool(np.all(np.diff(mass) > 0)) and mass[0] < 1e-3,
              f"mass at δ = 1e-4: {mass[0]:.2e}")
    sl = np.polyfit(np.log(ds[:10]), np.log(mass[:10]), 1)[0]
    rec.check("small-δ slope of tube mass is 1", abs(sl - 1) < 0.01, f"slope {sl:.4f}")
    evidence_tag(fig, "Evidence: (a) analytical factorisation; (b) quadrature for one illustrative L² function.")
    save(fig, OUT, rec.stem)
    records.append(rec)


NOTES = dict(
    contribution=(
        "If $u\\in L^2(\\mathbb R^d)$ and $\\operatorname{supp}\\hat u\\subseteq\\{|\\xi|=k_0\\}$ then $u=0$, because the shell is "
        "Lebesgue-null and Plancherel holds (Theorem 1). Consequently the free Helmholtz equation and "
        "$P(-\\Delta)u=\\lambda u$ with nonconstant polynomial $P$ have no nonzero $L^2$ solutions (Corollaries 2-3). "
        "Modulated wave packets $u_R$ show that a fixed carrier wavenumber leaves the envelope scale free "
        "(Proposition 5)."),
    assumptions=[
        "$d\\ge1$, $k_0\\ge0$, $u\\in L^2(\\mathbb R^d;\\mathbb C)$, unitary Fourier transform (1); support in the distributional or essential sense.",
        "Proposition 5: $k_0>0$, $f\\in\\mathcal S$ nonzero with $\\operatorname{supp}\\hat f\\subset B(0,\\rho)$.",
        "Figures: $d=1$, $k_0=8$, $\\rho=1$ (F1); $d=2$ illustrative polynomial and Gaussian (F2).",
    ],
    scope=[
        "Whole-space, linear, homogeneous statements only: no conclusion about nonlinear localised states, trapped states, or bounded/periodic-domain modes (Section 4).",
        "The wave packets are kinematic constructions, not solutions of a stated equation.",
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
