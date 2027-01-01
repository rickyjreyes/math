"""Figures for aiXiv:2701.00003 (v1).

E(ψ) = c₁∫|∇ψ|² + c₂∫F(|ψ|²)|Δψ|², F(s) = s/(s + ε²e^{−2αs})².  The fixed-mass infimum is 0 and
not attained in every dimension (Theorem 1); for 1 ≤ d ≤ 4, λ ↦ E(ψ_λ), ψ_λ = λ^{d/2}ψ(λx), is
strictly increasing (Theorem 2), controlled by the bracket in (14).  For d > 4 the argument does
not apply (Remark 3).
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from scipy.integrate import quad  # noqa: E402
from scipy.special import gamma  # noqa: E402

from common.style import OI, DOUBLE, FigureRecord, save, panel_label, evidence_tag, write_records  # noqa: E402
from common.readme import render  # noqa: E402

AIXIV = "2701.00003"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
EPS, ALPHA, C1, C2, MASS = 0.5, 1.0, 1.0, 1.0, 1.0
DCOL = {1: OI["blue"], 2: OI["green"], 3: OI["orange"], 4: OI["vermillion"], 5: OI["purple"], 6: OI["grey"]}


def A(s, eps=EPS, al=ALPHA):
    return eps**2 * np.exp(-2 * al * s)


def F(s, eps=EPS, al=ALPHA):
    return s / (s + A(s, eps, al)) ** 2


def Fp(s, eps=EPS, al=ALPHA):
    a = A(s, eps, al)
    return (a - s + 4 * al * s * a) / (s + a) ** 3


def bracket(s, d, eps=EPS, al=ALPHA):
    a = A(s, eps, al)
    return 4 - d + 2 * d * a * (1 + 2 * al * s) / (s + a)


def fig1(records):
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-weight-and-dilation-bracket",
        title="The bounded weight F and the dilation bracket of (14) in dimensions 1-6",
        statement="Definition (1); asymptotics (7); identity (14)-(15); Remark 3",
        evidence=["analytical", "finite-check"],
        parameters=dict(eps_values=[0.25, 0.5, 1.0], alpha_values=[0, 1], bracket=dict(eps=EPS, alpha=ALPHA, d=list(range(1, 7)))),
        caption=(
            r"(a) The weight $F(s)=s/(s+\varepsilon^2e^{-2\alpha s})^2$ of (1) for $\varepsilon\in\{0.25,0.5,1\}$ with "
            r"$\alpha=1$ (solid) and $\alpha=0$ (dashed), with the asymptotes $s/\varepsilon^4$ ($s\downarrow0$) and "
            r"$1/s$ ($s\to\infty$) of (7) for $\varepsilon=0.5$; $F$ is bounded, which is all that Theorem 1 uses. "
            r"(b) The bracket $4-d+2dA(1+2\alpha s)/(s+A)$, $A=\varepsilon^2e^{-2\alpha s}$, in the identity "
            r"$4F+dsF'=F\cdot[\,\cdot\,]$ of (14), for $\varepsilon=0.5$, $\alpha=1$ and $d=1,\dots,6$. For $d\le4$ it is "
            r"positive for all $s\ge0$ (15), giving strict spreading (Theorem 2). For $d=5,6$ it tends to "
            r"$4-d<0$ (dotted), so the argument does not apply (Remark 3); this is not a proof that "
            r"minimizers exist there."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.55))
    ax = axs[0]
    s = np.logspace(-4, 3, 1500)
    for e, c in zip([0.25, 0.5, 1.0], [OI["blue"], OI["black"], OI["vermillion"]]):
        ax.loglog(s, F(s, e, 1.0), color=c, lw=1.2, label=rf"$\varepsilon={e:g}$")
        ax.loglog(s, F(s, e, 0.0), color=c, lw=0.8, ls="--")
    ax.loglog(s[s < 0.02], s[s < 0.02] / EPS**4, color=OI["grey"], lw=0.7, ls=":")
    ax.loglog(s[s > 5], 1 / s[s > 5], color=OI["grey"], lw=0.7, ls=":")
    ax.text(3e-4, 2.5e-2, r"$s/\varepsilon^4$", fontsize=6.8, color=OI["grey"])
    ax.text(60, 4e-2, r"$1/s$", fontsize=6.8, color=OI["grey"])
    ax.set_xlabel(r"$s=|\psi|^2$")
    ax.set_ylabel(r"$F(s)$")
    ax.set_ylim(1e-4, 30)
    ax.legend(loc="lower center", fontsize=6.3, title=r"solid $\alpha=1$, dashed $\alpha=0$", title_fontsize=6)
    panel_label(ax, "a")
    ax = axs[1]
    s2 = np.logspace(-3, 2, 1500)
    mins = {}
    for d in range(1, 7):
        b = bracket(s2, d)
        mins[d] = b.min()
        ax.semilogx(s2, b, color=DCOL[d], lw=1.2 if d <= 4 else 1.0, ls="-" if d <= 4 else "--", label=rf"$d={d}$")
        if d >= 5:
            ax.axhline(4 - d, color=DCOL[d], lw=0.6, ls=":")
    ax.axhline(0, color=OI["black"], lw=0.6)
    ax.set_xlabel(r"$s$")
    ax.set_ylabel(r"bracket in (14)")
    ax.legend(loc="upper right", fontsize=6.2, ncol=2)
    panel_label(ax, "b")
    fig.tight_layout(w_pad=1.6)
    import sympy as sp
    S, E_, AL, D = sp.symbols("s epsilon alpha d", positive=True)
    Aexp = E_**2 * sp.exp(-2 * AL * S)
    Fs = S / (S + Aexp) ** 2
    lhs = 4 * Fs + D * S * sp.diff(Fs, S)
    rhs = Fs * (4 - D + 2 * D * Aexp * (1 + 2 * AL * S) / (S + Aexp))
    rec.check("sympy: identity (14) 4F + dsF' = F·bracket", sp.simplify(lhs - rhs) == 0)
    rec.check("sympy: derivative formula (13)", sp.simplify(sp.diff(Fs, S) - (Aexp - S + 4 * AL * S * Aexp) / (S + Aexp) ** 3) == 0)
    rec.check("bracket > 0 for d = 1..4 on the sampled range", all(mins[d] > 0 for d in range(1, 5)),
              ", ".join(f"d={d}: {mins[d]:.3g}" for d in range(1, 5)) + " (bracket tends to 4 - d as s grows)")
    rec.check("bracket becomes negative for d = 5, 6", mins[5] < 0 and mins[6] < 0)
    ss = np.logspace(-8, 8, 20001)
    rec.check("F bounded: sup F finite, F ~ s/ε⁴ and ~ 1/s at the ends",
              abs(F(ss[0]) * EPS**4 / ss[0] - 1) < 1e-6 and abs(F(ss[-1]) * ss[-1] - 1) < 1e-6,
              f"M_F ≈ {F(ss).max():.4f} (ε = {EPS}, α = {ALPHA})")
    evidence_tag(fig, "Evidence: analytical identities (sympy-verified); curves for sampled parameters.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def gaussian_terms(d):
    """ψ = a e^{−|x|²/2} on R^d with ‖ψ‖² = MASS.  Returns ‖∇ψ‖², and (ρ, B) as radial functions."""
    a2 = MASS / np.pi ** (d / 2)
    S = 2 * np.pi ** (d / 2) / gamma(d / 2)
    grad2 = a2 * S * quad(lambda r: r**2 * np.exp(-r**2) * r ** (d - 1), 0, np.inf)[0]
    rho = lambda r: a2 * np.exp(-r**2)  # noqa: E731
    B = lambda r: a2 * (r**2 - d) ** 2 * np.exp(-r**2)  # noqa: E731
    lap2 = S * quad(lambda r: B(r) * r ** (d - 1), 0, np.inf)[0]
    return grad2, rho, B, S, lap2


def energy(lam, d, deriv=False):
    grad2, rho, B, S, _ = gaussian_terms(d)
    if not deriv:
        I = quad(lambda r: F(lam**d * rho(r)) * B(r) * S * r ** (d - 1), 0, 12, limit=200, epsabs=0, epsrel=1e-11)[0]
        return C1 * lam**2 * grad2 + C2 * lam**4 * I
    I = quad(lambda r: (4 * F(lam**d * rho(r)) + d * lam**d * rho(r) * Fp(lam**d * rho(r))) * B(r) * S * r ** (d - 1),
             0, 12, limit=200, epsabs=0, epsrel=1e-11)[0]
    return 2 * C1 * lam**2 * grad2 + C2 * lam**4 * I


def fig2(records):
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-gaussian-dilation-energy",
        title="Mass-preserving dilation of a Gaussian drives the energy to zero and, for d ≤ 4, strictly increases it in λ",
        statement="Theorem 1 via (10)-(12); Theorem 2 via (16)-(17)",
        evidence=["analytical", "numerical", "illustrative"],
        parameters=dict(c1=C1, c2=C2, eps=EPS, alpha=ALPHA, m=MASS, psi="Gaussian a exp(-|x|^2/2)", d=[1, 2, 3, 4],
                        lam_range=[1e-3, 1e2]),
        caption=(
            r"Illustration with $c_1=c_2=1$, $\varepsilon=0.5$, $\alpha=1$ and the Gaussian $\psi=a\,e^{-|x|^2/2}$ of mass "
            r"$m=1$. (a) $|\psi_\lambda|^2$ in $d=1$ for $\lambda=\frac14,\frac12,1,2$: the dilation (5) preserves "
            r"mass (10) while spreading ($\lambda<1$) or concentrating ($\lambda>1$). (b) $E(\psi_\lambda)$ from the "
            r"exact scaling formula (11), evaluated by radial quadrature for $d=1,\dots,4$, with the bound (12) "
            r"$c_1\lambda^2\|\nabla\psi\|^2+c_2M_F\lambda^4\|\Delta\psi\|^2$ (dashed) for $d=1$: $E\to0$ as $\lambda\downarrow0$, "
            r"so $I_d(m)=0$ and no minimizer exists (Theorem 1, which holds for every $d$). (c) The ratio of "
            r"$\mathrm dE(\psi_\lambda)/\mathrm d\log\lambda$, computed from (16), to its lower bound "
            r"$2c_1\lambda^2\|\nabla\psi\|^2$ of (17): it stays at least 1, so the energy increases strictly "
            r"(Theorem 2). One radial profile is shown; the theorems cover all nonzero $\psi\in H^2$."))
    fig, axs = plt.subplots(1, 3, figsize=(DOUBLE, 2.45))
    ax = axs[0]
    x = np.linspace(-8, 8, 1601)
    a2 = MASS / np.sqrt(np.pi)
    masses = []
    for lam, c in zip([0.25, 0.5, 1, 2], [OI["sky"], OI["blue"], OI["black"], OI["vermillion"]]):
        rho = lam * a2 * np.exp(-(lam * x) ** 2)
        xw = np.linspace(-200, 200, 400001)
        masses.append(np.sum(lam * a2 * np.exp(-(lam * xw) ** 2)) * (xw[1] - xw[0]))
        ax.plot(x, rho, color=c, lw=1.1, label=rf"$\lambda={lam:g}$")
    ax.set_xlabel(r"$x$ ($d=1$)")
    ax.set_ylabel(r"$|\psi_\lambda(x)|^2$")
    ax.set_xlim(-8, 8)
    ax.legend(loc="upper right", fontsize=6.3)
    panel_label(ax, "a")
    ax = axs[1]
    lams = np.logspace(-3, 2, 151)
    Es, dEs = {}, {}
    for d in range(1, 5):
        Es[d] = np.array([energy(l, d) for l in lams])
        dEs[d] = np.array([energy(l, d, deriv=True) for l in lams])
        ax.loglog(lams, Es[d], color=DCOL[d], lw=1.2, label=rf"$d={d}$")
    grad2, _, _, _, lap2 = gaussian_terms(1)
    MF = F(np.logspace(-8, 8, 20001)).max()
    ub = C1 * lams**2 * grad2 + C2 * MF * lams**4 * lap2
    ax.loglog(lams, ub, color=DCOL[1], lw=0.7, ls="--", label=r"bound (12), $d=1$")
    ax.set_xlabel(r"dilation $\lambda$")
    ax.set_ylabel(r"$E(\psi_\lambda)$")
    ax.legend(loc="upper left", fontsize=6.0)
    panel_label(ax, "b")
    ax = axs[2]
    ratios = {}
    for d in range(1, 5):
        grad2 = gaussian_terms(d)[0]
        ratios[d] = dEs[d] / (2 * C1 * lams**2 * grad2)
        ax.semilogx(lams, ratios[d], color=DCOL[d], lw=1.2, label=rf"$d={d}$")
    ax.axhline(1, color=OI["black"], lw=0.6, ls="--")
    ax.set_xlabel(r"dilation $\lambda$")
    ax.set_ylabel(r"$\frac{\mathrm{d}E/\mathrm{d}\log\lambda}{2c_1\lambda^2\|\nabla\psi\|^2}$")
    ax.set_yscale("log")
    ax.legend(loc="upper left", fontsize=6.3)
    panel_label(ax, "c")
    fig.tight_layout(w_pad=1.0)
    rec.check("mass preserved under dilation (d = 1, quadrature)", float(np.max(np.abs(np.array(masses) - MASS))) < 1e-6)
    rec.check("E(ψ_λ) strictly increasing in λ for d = 1..4", all(np.all(np.diff(Es[d]) > 0) for d in range(1, 5)))
    rec.check("E(ψ_λ) ≤ bound (12) (d = 1)", bool(np.all(Es[1] <= ub * (1 + 1e-10))))
    rec.check("E(ψ_λ) → 0: E < 1e-5 at λ = 1e-3 for all d", all(Es[d][0] < 1e-5 for d in range(1, 5)),
              ", ".join(f"{Es[d][0]:.1e}" for d in range(1, 5)))
    rec.check("(17): dE/dlogλ ≥ 2c₁λ²‖∇ψ‖² at every sample", all(np.all(ratios[d] >= 1 - 1e-10) for d in range(1, 5)))
    # derivative (16) vs finite differences of (11)
    errs = []
    for d in (1, 3):
        for l in (0.1, 1.0, 5.0):
            h = 1e-4
            fd = (energy(l * np.exp(h), d) - energy(l * np.exp(-h), d)) / (2 * h)
            errs.append(abs(fd - energy(l, d, True)) / abs(fd))
    rec.check("(16) agrees with a finite-difference derivative of (11)", max(errs) < 1e-6, f"max rel err {max(errs):.1e}")
    # (11) vs direct evaluation of the dilated function in d = 1
    lam = 0.7
    xx = np.linspace(-40, 40, 400001)
    psil = np.sqrt(lam * a2) * np.exp(-(lam * xx) ** 2 / 2)
    dpsi = np.gradient(psil, xx)
    d2 = lam ** 0.5 * np.sqrt(a2) * lam**2 * ((lam * xx) ** 2 - 1) * np.exp(-(lam * xx) ** 2 / 2)
    Edir = C1 * np.sum(dpsi**2) * (xx[1] - xx[0]) + C2 * np.sum(F(psil**2) * d2**2) * (xx[1] - xx[0])
    rec.check("scaling formula (11) equals direct evaluation of E(ψ_λ) (d = 1, λ = 0.7)",
              abs(Edir - energy(lam, 1)) / energy(lam, 1) < 1e-6, f"rel dev {abs(Edir - energy(lam, 1)) / energy(lam, 1):.1e}")
    evidence_tag(fig, "Evidence: theorems are analytical; curves are quadrature for one illustrative profile.")
    save(fig, OUT, rec.stem)
    records.append(rec)


NOTES = dict(
    contribution=(
        "For $E(\\psi)=c_1\\int|\\nabla\\psi|^2+c_2\\int F(|\\psi|^2)|\\Delta\\psi|^2$ with the bounded weight "
        "$F(s)=s/(s+\\varepsilon^2e^{-2\\alpha s})^2$, the fixed-mass infimum on $H^2(\\mathbb R^d;\\mathbb C)$ is zero and "
        "not attained for every $d\\ge1$ (Theorem 1); for $1\\le d\\le4$ the energy is strictly increasing along "
        "mass-preserving dilation, so there is no local constrained $H^2$ minimizer (Theorem 2)."),
    assumptions=[
        "$c_1,c_2,\\varepsilon>0$, $\\alpha\\ge0$, mass $m>0$, whole space $\\mathbb R^d$, $\\psi\\in H^2$.",
        "Figures: $c_1=c_2=1$, $\\varepsilon=0.5$, $\\alpha=1$, $m=1$; F2 uses one Gaussian profile.",
    ],
    scope=[
        "Variational statements only: they do not exclude stationary saddle points and are not a scattering theorem (Remark 4).",
        "For $d>4$ the dilation argument does not establish monotonicity or absence of local minimizers (Remark 3).",
        "Additional focusing terms, confinement or boundaries are not covered.",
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
