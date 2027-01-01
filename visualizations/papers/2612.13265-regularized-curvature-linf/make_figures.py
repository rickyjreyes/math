"""Figures for aiXiv:2612.13265 (v3).

Corrected regularized curvature Θ_ε[ψ] = −Δψ · R_ε(ψ), R_ε(z) = z̄ / (|z|² + ε² e^{−2α|z|²}):
the reciprocal is globally bounded, sup|R_ε| ≤ M_{ε,α} = max{1, e^{2α₊}/ε²} (10), so
‖Θ_ε[ψ]‖_∞ ≤ C_{n,s} M_{ε,α} ‖ψ‖_{H^s} for s > n/2 + 2 (Theorem 1).  Remarks: fixed ε only
(Remark 3), the older complex denominator ψ + εe^{−α|ψ|²} can vanish (Remark 4).
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from scipy.optimize import brentq  # noqa: E402

from common.style import OI, DOUBLE, FigureRecord, save, panel_label, evidence_tag, write_records  # noqa: E402
from common.readme import render  # noqa: E402

AIXIV = "2612.13265"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"


def absR(t, eps, alpha):
    with np.errstate(over="ignore"):     # e^{-2αt²} = inf for α < 0, large t: |R| → 0 correctly
        return t / (t**2 + eps**2 * np.exp(-2 * alpha * t**2))


def M(eps, alpha):
    return max(1.0, np.exp(2 * max(alpha, 0.0)) / eps**2)


def fig1(records):
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-regularized-reciprocal",
        title="The regularized reciprocal is bounded by M_{ε,α}; the older complex denominator can vanish",
        statement="Bound (10) with M_{ε,α} of (3); Remark 4",
        evidence=["analytical", "finite-check"],
        parameters=dict(eps_values=[0.3, 1.0], alpha_values=[-1.0, 0.0, 1.0], grid_eps=[0.02, 3], grid_alpha=[-3, 3],
                        remark4=dict(eps=0.3, alpha=1.0)),
        caption=(
            r"(a) $|R_\varepsilon(z)|=|z|/(|z|^2+\varepsilon^2e^{-2\alpha|z|^2})$ as a function of $|z|$ for "
            r"$\varepsilon=0.3$ and $\alpha\in\{-1,0,1\}$, with the bound $M_{\varepsilon,\alpha}=\max\{1,e^{2\alpha_+}/\varepsilon^2\}$ "
            r"of (3) (dashed, same colour). $R_\varepsilon(0)=0$, so zeros of $\psi$ produce no singularity, "
            r"and $|R_\varepsilon(z)|\sim1/|z|$ for large $|z|$. (b) Ratio $\sup_z|R_\varepsilon(z)|/M_{\varepsilon,\alpha}$ on a "
            r"$(\varepsilon,\alpha)$ grid, computed by dense sampling in $|z|$: it never exceeds 1, as (10) "
            r"states; the bound is not sharp. (c) Remark 4: along the negative real axis $\psi=-t$, the older "
            r"complex denominator $\psi+\varepsilon e^{-\alpha|\psi|^2}$ vanishes at $t_*$ with "
            r"$t_*=\varepsilon e^{-\alpha t_*^2}$ (here $\varepsilon=0.3$, $\alpha=1$), whereas "
            r"$D_\varepsilon=|\psi|^2+\varepsilon^2e^{-2\alpha|\psi|^2}$ stays positive."))
    fig, axs = plt.subplots(1, 3, figsize=(DOUBLE, 2.45), gridspec_kw=dict(width_ratios=[1, 1.05, 1]))
    ax = axs[0]
    t = np.logspace(-3, 2, 2000)
    eps = 0.3
    for al, c in zip([-1.0, 0.0, 1.0], [OI["blue"], OI["black"], OI["vermillion"]]):
        ax.loglog(t, absR(t, eps, al), color=c, lw=1.2, label=rf"$\alpha={al:g}$")
        ax.axhline(M(eps, al), color=c, lw=0.7, ls="--")
    ax.loglog(t[t > 3], 1 / t[t > 3], color=OI["grey"], lw=0.7, ls=":")
    ax.text(8, 0.35, r"$1/|z|$", fontsize=6.8, color=OI["grey"])
    ax.set_xlabel(r"$|z|$")
    ax.set_ylabel(r"$|R_\varepsilon(z)|$, $\varepsilon=0.3$")
    ax.set_ylim(1e-3, 2e2)
    ax.legend(loc="center left", bbox_to_anchor=(0.0, 0.6), fontsize=6.3,
              title=r"dashed: $M_{\varepsilon,\alpha}$", title_fontsize=6)
    panel_label(ax, "a")
    ax = axs[1]
    E = np.logspace(np.log10(0.02), np.log10(3), 60)
    A = np.linspace(-3, 3, 61)
    tt = np.concatenate([np.logspace(-6, 3, 20000)])
    ratio = np.array([[absR(tt, e, a).max() / M(e, a) for e in E] for a in A])
    im = ax.pcolormesh(E, A, ratio, cmap="cividis", vmin=0, vmax=1, shading="auto", rasterized=True)
    ax.set_xscale("log")
    ax.set_xlabel(r"$\varepsilon$")
    ax.set_ylabel(r"$\alpha$")
    cb = fig.colorbar(im, ax=ax, fraction=0.05, pad=0.03)
    cb.set_label(r"$\sup|R_\varepsilon|/M_{\varepsilon,\alpha}$")
    cb.ax.tick_params(labelsize=6.5)
    panel_label(ax, "b")
    rec.check("sup|R_ε| ≤ M_{ε,α} on a 60 × 61 grid (ε ∈ [0.02, 3], α ∈ [−3, 3])", float(ratio.max()) <= 1 + 1e-12,
              f"max ratio {ratio.max():.4f}")
    ax = axs[2]
    al4 = 1.0
    ts = np.linspace(0, 1.0, 1001)
    old = np.abs(-ts + eps * np.exp(-al4 * ts**2))
    new = ts**2 + eps**2 * np.exp(-2 * al4 * ts**2)
    tstar = brentq(lambda s: s - eps * np.exp(-al4 * s**2), 1e-9, 1.0)
    ax.plot(ts, old, color=OI["vermillion"], lw=1.2, label=r"$|\psi+\varepsilon e^{-\alpha|\psi|^2}|$ (older)")
    ax.plot(ts, new, color=OI["blue"], lw=1.2, label=r"$D_\varepsilon(\psi)$ (corrected)")
    ax.plot([tstar], [0], "o", ms=3.5, color=OI["vermillion"])
    ax.annotate(r"$t_*$", (tstar, 0), xytext=(tstar - 0.1, 0.04), fontsize=7)
    ax.set_xlabel(r"$t$, with $\psi=-t$")
    ax.set_ylabel(r"denominator size")
    ax.set_xlim(0, 1)
    ax.set_ylim(-0.02, 0.6)
    ax.legend(loc="upper left", fontsize=6.0)
    panel_label(ax, "c")
    fig.tight_layout(w_pad=1.0)
    rec.check("older denominator has a real zero t* = ε e^{−α t*²}", abs(-tstar + eps * np.exp(-al4 * tstar**2)) < 1e-12,
              f"t* = {tstar:.6f}")
    rec.check("corrected denominator D_ε stays positive on the sampled ray", float(new.min()) > 0,
              f"min {new.min():.4f}")
    rec.check("R_ε(0) = 0", absR(np.array([0.0]), 0.3, 1.0)[0] == 0.0)
    evidence_tag(fig, "Evidence: analytical bound (10); (b) dense sampling on a parameter grid.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def fig2(records):
    x0, alpha = 0.5, 0.0
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-nodal-example-fixed-epsilon",
        title="Bounded for each fixed ε, but not uniformly as ε → 0: a one-dimensional nodal example",
        statement="Theorem 1 (n = 1) through the proof chain (8)-(10); Remark 3 (fixed regularization)",
        evidence=["analytical", "illustrative"],
        parameters=dict(n=1, psi="(x - 0.5) exp(-x^2/2)", alpha=alpha, eps_values=[0.3, 0.1, 0.03]),
        caption=(
            r"Illustrative field $\psi(x)=(x-\tfrac12)e^{-x^2/2}\in H^s(\mathbb R)$ for every $s$, with a node at "
            r"$x=\tfrac12$, and $\alpha=0$. (a) The unregularized quotient $-\psi''/\psi$ is singular at the "
            r"node; $\Theta_\varepsilon[\psi]=-\psi''\,R_\varepsilon(\psi)$ is bounded for each fixed $\varepsilon>0$ "
            r"(Theorem 1). (b) $\|\Theta_\varepsilon[\psi]\|_\infty$ against $\varepsilon$, with the intermediate bound "
            r"$\|\psi''\|_\infty M_{\varepsilon,\alpha}$ from (8)-(10) of the proof (dashed), which holds for every "
            r"$\varepsilon$; the Sobolev constant $C_{n,s}$ is not evaluated. The supremum grows like $\varepsilon^{-1}$ "
            r"for this field (dotted reference), so there is no estimate uniform as $\varepsilon\downarrow0$ "
            r"(Remark 3). All quantities are evaluated from closed forms on a fine grid."))
    x = np.linspace(-6, 6, 240001)
    psi = (x - x0) * np.exp(-x**2 / 2)
    d2 = (x**3 - x0 * x**2 - 3 * x + x0) * np.exp(-x**2 / 2)        # ψ''
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.45))
    ax = axs[0]
    with np.errstate(divide="ignore", invalid="ignore"):
        naive = -d2 / psi
    m = np.abs(x - x0) > 0.004
    xm = np.where(m, x, np.nan)
    ax.plot(xm, np.where(m, naive, np.nan), color=OI["grey"], lw=0.9, label=r"$-\psi''/\psi$")
    for e, c in zip([0.3, 0.1, 0.03], [OI["sky"], OI["blue"], OI["vermillion"]]):
        th = -d2 * psi / (psi**2 + e**2 * np.exp(-2 * alpha * psi**2))
        ax.plot(x, th, color=c, lw=1.1, label=rf"$\Theta_\varepsilon$, $\varepsilon={e:g}$")
    ax.axvline(x0, color=OI["black"], lw=0.5, ls=":")
    ax.set_xlim(-1.5, 2.5)
    ax.set_ylim(-25, 25)
    ax.set_xlabel(r"$x$")
    ax.set_ylabel(r"curvature")
    ax.legend(loc="lower left", fontsize=6.1)
    panel_label(ax, "a")
    ax = axs[1]
    E = np.logspace(-3, 1, 60)
    sup = np.array([np.max(np.abs(d2 * psi / (psi**2 + e**2 * np.exp(-2 * alpha * psi**2)))) for e in E])
    bnd = np.abs(d2).max() * np.array([M(e, alpha) for e in E])
    ax.loglog(E, sup, color=OI["blue"], lw=1.2, label=r"$\|\Theta_\varepsilon[\psi]\|_\infty$")
    ax.loglog(E, bnd, color=OI["orange"], lw=1.0, ls="--", label=r"$\|\psi''\|_\infty M_{\varepsilon,\alpha}$")
    ref = sup[0] * E[0] / E
    ax.loglog(E, ref, color=OI["grey"], lw=0.7, ls=":", label=r"$\propto\varepsilon^{-1}$")
    ax.set_xlabel(r"$\varepsilon$")
    ax.set_ylabel(r"sup norm")
    ax.legend(loc="upper right", fontsize=6.3)
    panel_label(ax, "b")
    fig.tight_layout(w_pad=1.6)
    # checks
    import sympy as sp
    X = sp.symbols("x", real=True)
    ps = (X - sp.Rational(1, 2)) * sp.exp(-X**2 / 2)
    rec.check("sympy: closed form of ψ'' is correct", sp.simplify(sp.diff(ps, X, 2) - (X**3 - X**2 / 2 - 3 * X + sp.Rational(1, 2)) * sp.exp(-X**2 / 2)) == 0)
    rec.check("‖Θ_ε‖∞ ≤ ‖ψ''‖∞ M_{ε,α} for all 60 sampled ε", bool(np.all(sup <= bnd * (1 + 1e-12))))
    sl = np.polyfit(np.log(E[:15]), np.log(sup[:15]), 1)[0]
    rec.check("observed small-ε slope of ‖Θ_ε‖∞ is −1 (no uniform bound)", abs(sl + 1) < 0.02, f"slope {sl:.4f}")
    evidence_tag(fig, "Evidence: closed-form evaluation for one illustrative field; the general bound is analytical.")
    save(fig, OUT, rec.stem)
    records.append(rec)


NOTES = dict(
    contribution=(
        "For $\\varepsilon>0$, $\\alpha\\in\\mathbb R$ and $\\psi\\in H^s(\\mathbb R^n;\\mathbb C)$ with $s>n/2+2$, the corrected "
        "regularized curvature $\\Theta_\\varepsilon[\\psi]=-\\Delta\\psi\\,\\bar\\psi/(|\\psi|^2+\\varepsilon^2e^{-2\\alpha|\\psi|^2})$ is "
        "essentially bounded, with $\\|\\Theta_\\varepsilon[\\psi]\\|_\\infty\\le C_{n,s}M_{\\varepsilon,\\alpha}\\|\\psi\\|_{H^s}$, "
        "$M_{\\varepsilon,\\alpha}=\\max\\{1,e^{2\\alpha_+}/\\varepsilon^2\\}$, in every dimension; the regularized reciprocal is "
        "bounded globally, including at zeros of $\\psi$."),
    assumptions=[
        "$n\\ge1$, $\\varepsilon>0$ fixed, $\\alpha\\in\\mathbb R$, $s>n/2+2$, $\\psi\\in H^s(\\mathbb R^n;\\mathbb C)$; unitary Fourier transform.",
        "Figures: F1 uses $\\varepsilon=0.3$ and a parameter grid; F2 uses the illustrative field $(x-\\frac12)e^{-x^2/2}$, $\\alpha=0$.",
    ],
    scope=[
        "The bound is for fixed $\\varepsilon$ and gives no uniform estimate as $\\varepsilon\\downarrow0$; it does not establish existence, uniqueness or stability of any flow involving $\\Theta_\\varepsilon$ (Remark 3).",
        "It applies to the modulus-squared regularizer only; the older complex denominator can vanish (Remark 4).",
        "F2's $\\varepsilon^{-1}$ growth is a property of the chosen field.",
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
