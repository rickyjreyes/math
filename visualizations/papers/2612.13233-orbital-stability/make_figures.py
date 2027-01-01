"""Figures for aiXiv:2612.13233 (v1).

Orbital stability of the complete minimizing set for
    i u_t = (Δ + k²)² u − β|u|² u + γ|u|⁴ u   on R²,   β, γ, k > 0,
for masses 0 < m ≤ m_B = 3β / (γ σ),  σ = sqrt(k⁴ + 3β²/(32γ)).

Every plotted curve is an explicit formula from the manuscript (Lemma 2,
Lemma 3, Lemma 6, definition of m_B).  The only numerical operation is a
one-dimensional minimisation of the manuscript's explicit Gaussian trial
energy over the aspect ratio a/b; any admissible a/b gives a valid upper bound,
so the optimisation cannot overstate the result.  The trial-energy formula is
checked against an independent FFT quadrature before use.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.colors import LogNorm  # noqa: E402
from scipy.optimize import minimize_scalar  # noqa: E402

from common.style import (OI, SINGLE, DOUBLE, FigureRecord, save, panel_label,  # noqa: E402
                          evidence_tag, write_records)
from common.dag import draw_dag  # noqa: E402
from common.readme import render  # noqa: E402

AIXIV = "2612.13233"
OUT = Path(__file__).resolve().parent / "figures"

# Illustrative coefficients (the theorem holds for all β, γ, k > 0).
BETA, GAMMA, K = 1.0, 1.0, 1.0


def constants(beta=BETA, gamma=GAMMA, k=K):
    C0 = 3 * beta**2 / (16 * gamma)
    rho = k**4 + 3 * beta**2 / (32 * gamma)
    sigma = np.sqrt(rho)
    mB = 3 * beta / (gamma * sigma)
    return C0, rho, sigma, mB


def c2c4(m, a, b, beta=BETA, gamma=GAMMA, k=K):
    """Coefficients of H(u_R) = c2/R² + c4/R⁴ (Lemma 3)."""
    c2 = 2 * m * k**2 / a**2 - beta * m**2 / (4 * np.pi * a * b)
    c4 = m * (3 / (4 * a**4) + 1 / (2 * a**2 * b**2) + 3 / (4 * b**4)) \
        + gamma * m**3 / (9 * np.pi**2 * a**2 * b**2)
    return c2, c4


def trial_energy_fft(m, a, b, R, beta=BETA, gamma=GAMMA, k=K, L=48.0, N=768):
    """Independent evaluation of H(u_R) = ||(Δ+k²)u||² − (β/2)||u||₄⁴ + (γ/3)||u||₆⁶."""
    x = (np.arange(N) - N // 2) * (L / N)
    X, Y = np.meshgrid(x, x, indexing="ij")
    f = (np.pi * a * b) ** -0.5 * np.exp(-(X / R) ** 2 / (2 * a**2) - (Y / R) ** 2 / (2 * b**2))
    u = np.sqrt(m) / R * f * np.exp(1j * k * X)
    dx = L / N
    xi = 2 * np.pi * np.fft.fftfreq(N, d=dx)
    XI, ETA = np.meshgrid(xi, xi, indexing="ij")
    Au = np.fft.ifft2((k**2 - XI**2 - ETA**2) * np.fft.fft2(u))
    M = np.sum(np.abs(u) ** 2) * dx**2
    T = np.sum(np.abs(Au) ** 2) * dx**2
    Q = np.sum(np.abs(u) ** 4) * dx**2
    S = np.sum(np.abs(u) ** 6) * dx**2
    return M, T - beta / 2 * Q + gamma / 3 * S


def best_trial_bound(m):
    """min over aspect ratio of −c2²/(4 c4); c2, c4 are homogeneous so b = 1 w.l.o.g."""
    ratio_min = 8 * np.pi * K**2 / (BETA * m)     # c2 < 0  iff  a/b > this value

    def obj(logr):
        a = np.exp(logr)
        c2, c4 = c2c4(m, a, 1.0)
        return -c2**2 / (4 * c4) if c2 < 0 else 0.0

    res = minimize_scalar(obj, bounds=(np.log(ratio_min) + 1e-9, np.log(ratio_min) + 8),
                          method="bounded", options={"xatol": 1e-10})
    return res.fun, np.exp(res.x), ratio_min


def fig1(records):
    C0, rho, sigma, mB = constants()
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-coercivity-and-symbol",
        title="Pointwise coercivity of the cubic–quintic density and the fourth-order symbol",
        statement="Lemma 2 (coercivity at fixed mass); definition of T(u) = ||(Δ+k²)u||²",
        evidence=["analytical", "illustrative"],
        parameters=dict(beta=BETA, gamma=GAMMA, k=K),
        caption=(
            r"(a) Pointwise potential density $g(r)=-\frac{\beta}{2}r^2+\frac{\gamma}{3}r^3$, "
            r"$r=|u|^2$, and the linear minorant $-C_0 r$ with $C_0=3\beta^2/(16\gamma)$ from "
            r"Lemma 2. The gap $g(r)+C_0r=\frac{\gamma}{3}r\,(r-\frac{3\beta}{4\gamma})^2$ is "
            r"nonnegative and vanishes only at $r=0$ and $r=3\beta/(4\gamma)$; integrating gives "
            r"$H(u)\ge T(u)-C_0M(u)$. (b) Fourier symbol $(|\xi|^2-k^2)^2$ of $T$, compared with "
            r"the symbol $|\xi|^4$ of $D$; $T$ vanishes on the shell $|\xi|=k$, which is why "
            r"negative energy is reachable at every mass (Lemma 3). Coefficients "
            r"$\beta=\gamma=k=1$ are illustrative; the identities hold for all $\beta,\gamma,k>0$."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.5), gridspec_kw=dict(wspace=0.3))
    ax = axs[0]
    r = np.linspace(0, 2.0, 600)
    g = -BETA / 2 * r**2 + GAMMA / 3 * r**3
    ax.fill_between(r, -C0 * r, g, color=OI["sky"], alpha=0.25, lw=0,
                    label=r"gap $\frac{\gamma}{3}r(r-\frac{3\beta}{4\gamma})^2\geq 0$")
    ax.plot(r, g, color=OI["blue"], label=r"$g(r)=-\frac{\beta}{2}r^2+\frac{\gamma}{3}r^3$")
    ax.plot(r, -C0 * r, color=OI["vermillion"], ls="--", label=r"$-C_0 r,\ C_0=\frac{3\beta^2}{16\gamma}$")
    rt = 3 * BETA / (4 * GAMMA)
    ax.plot([rt], [-C0 * rt], "o", color=OI["black"], ms=3.5, zorder=5)
    ax.annotate(r"contact at $r=\frac{3\beta}{4\gamma}$", (rt, -C0 * rt), (1.05, -0.38),
                fontsize=7, arrowprops=dict(arrowstyle="-", lw=0.5, color=OI["grey"]))
    ax.axhline(0, color=OI["grey"], lw=0.4)
    ax.set_xlabel(r"$r=|u(x)|^2$")
    ax.set_ylabel("pointwise density")
    ax.set_xlim(0, 2.0)
    ax.set_ylim(-0.45, 0.35)
    ax.legend(loc="upper left")
    panel_label(ax, "a")
    # numerical confirmation of the square completion on a fine grid
    rr = np.linspace(0, 10, 200001)
    gap = (-BETA / 2 * rr**2 + GAMMA / 3 * rr**3) + C0 * rr
    ident = GAMMA / 3 * rr * (rr - 3 * BETA / (4 * GAMMA)) ** 2
    rec.check("square-completion identity (Lemma 2) on r∈[0,10]",
              np.max(np.abs(gap - ident)) < 1e-9, f"max |gap−identity| = {np.max(np.abs(gap-ident)):.2e}")
    rec.check("minorant g(r) ≥ −C0 r on r∈[0,10]", gap.min() >= -1e-12, f"min gap = {gap.min():.2e}")

    ax = axs[1]
    xi = np.linspace(0, 1.9, 600)
    ax.plot(xi, (xi**2 - K**2) ** 2, color=OI["blue"], label=r"$T$: $(|\xi|^2-k^2)^2$")
    ax.plot(xi, xi**4, color=OI["grey"], ls=":", label=r"$D$: $|\xi|^4$")
    ax.axvline(K, color=OI["vermillion"], lw=0.8, ls="--")
    ax.text(K + 0.03, 3.2, r"shell $|\xi|=k$", color=OI["vermillion"], fontsize=7)
    ax.set_xlabel(r"$|\xi|/k$")
    ax.set_ylabel(r"Fourier symbol $/\,k^4$")
    ax.set_xlim(0, 1.9)
    ax.set_ylim(0, 4)
    ax.legend(loc="upper left")
    panel_label(ax, "b")
    evidence_tag(fig, "Evidence: analytical identities (Lemma 2, definition of T); coefficients β=γ=k=1 illustrative.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def fig2(records):
    C0, rho, sigma, mB = constants()
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-energy-bracket",
        title="Rigorous two-sided bounds on the constrained infimum I(m)",
        statement="Lemma 3 (strict negativity, −C0 m ≤ I(m) < 0) with the explicit Gaussian trial family",
        evidence=["analytical", "numerical"],
        parameters=dict(beta=BETA, gamma=GAMMA, k=K, m_B=round(mB, 6), C0=C0),
        caption=(
            r"(a) Energy $H(u_R)=c_2/R^2+c_4/R^4$ of the anisotropic modulated Gaussian trial "
            r"state of Lemma 3 at mass $m=m_B/2$, with the aspect ratio $a/b$ chosen to minimise "
            r"the trial energy; the minimum $-c_2^2/(4c_4)<0$ is attained at "
            r"$R^2=-2c_4/c_2$. The dashed line is the coercivity floor $-C_0m$ (Lemma 2). "
            r"(b) For $0<m\le m_B$, $|I(m)|$ lies in the shaded band between the best Gaussian "
            r"trial value and $C_0m$ (log–log axes). The band is a rigorous enclosure because "
            r"every admissible trial state gives an upper bound on $I(m)$ and Lemma 2 gives the "
            r"lower bound. It is wide: the Gaussian family certifies negativity, which is all "
            r"Lemma 3 asserts, and is not an estimate of $I(m)$, which is not computed. "
            r"$\beta=\gamma=k=1$ (illustrative), $m_B\approx %.4f$. The trial-energy formula was "
            r"checked against FFT quadrature (relative error $<10^{-6}$)." % mB))
    # --- validation of the explicit Gaussian formula ---
    worst = 0.0
    for (m, a, b, R) in [(2.0, 1.3, 0.7, 1.5), (1.0, 2.0, 0.5, 1.2), (2.5, 0.9, 0.9, 2.0)]:
        M_num, H_num = trial_energy_fft(m, a, b, R)
        c2, c4 = c2c4(m, a, b)
        H_formula = c2 / R**2 + c4 / R**4
        worst = max(worst, abs(H_num - H_formula) / abs(H_formula), abs(M_num - m) / m)
    rec.check("Lemma 3 Gaussian energy formula vs FFT quadrature (3 parameter sets)",
              worst < 1e-6, f"max relative deviation {worst:.2e}")

    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.6), gridspec_kw=dict(wspace=0.32))
    ax = axs[0]
    m = mB / 2
    Ub, ratio, ratio_min = best_trial_bound(m)
    c2, c4 = c2c4(m, ratio, 1.0)
    Rstar = np.sqrt(-2 * c4 / c2)
    Hmin = -c2**2 / (4 * c4)
    R = np.linspace(0.6 * Rstar, 5 * Rstar, 800)
    H = c2 / R**2 + c4 / R**4
    ax.plot(R / Rstar, H / abs(Hmin), color=OI["blue"], label=r"$H(u_R)=c_2R^{-2}+c_4R^{-4}$")
    ax.axhline(0, color=OI["grey"], lw=0.4)
    ax.plot([1], [-1], "o", color=OI["black"], ms=3.5)
    ax.annotate(r"minimum $-c_2^2/(4c_4)<0$", (1, -1), (1.7, -0.75), fontsize=7,
                arrowprops=dict(arrowstyle="-", lw=0.5, color=OI["grey"]))
    ax.set_xlabel(r"trial scale $R/R_\ast$,  $R_\ast^2=-2c_4/c_2$")
    ax.set_ylabel(r"$H(u_R)\,/\,|\min_R H(u_R)|$")
    ax.set_ylim(-1.25, 1.6)
    ax.set_xlim(R[0] / Rstar, R[-1] / Rstar)
    ax.legend(loc="upper right")
    ax.text(0.97, 0.62, r"$m=m_B/2$" + "\n" + r"$a/b\approx%.1f$" % ratio, transform=ax.transAxes,
            ha="right", fontsize=7.5)
    panel_label(ax, "a")
    rec.check("c2 < 0 at the optimised aspect ratio (Lemma 3 condition a/b > 8πk²/(βm))",
              c2 < 0 and ratio > ratio_min, f"a/b = {ratio:.3f} > {ratio_min:.3f}")
    rec.check("minimum of c2/R²+c4/R⁴ equals −c2²/(4c4) at R²=−2c4/c2",
              abs(H.min() - Hmin) / abs(Hmin) < 1e-4, f"grid min {H.min():.6e} vs {Hmin:.6e}")

    ax = axs[1]
    ms = np.geomspace(0.05, mB, 160)
    up = np.array([best_trial_bound(mm)[0] for mm in ms])
    lo = -C0 * ms
    ax.fill_between(ms, -up, -lo, color=OI["sky"], alpha=0.35, lw=0,
                    label=r"enclosure of $|I(m)|$")
    ax.plot(ms, -lo, color=OI["vermillion"], ls="--", label=r"$C_0m$ (Lemma 2)")
    ax.plot(ms, -up, color=OI["blue"], label=r"$|$best Gaussian trial value$|$ (Lemma 3)")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.axvline(mB, color=OI["black"], lw=0.7)
    ax.text(mB * 0.93, 2e-14, r"$m_B$", fontsize=8, ha="right")
    ax.set_xlabel(r"mass $m$  (range of Theorem 1: $0<m\leq m_B$)")
    ax.set_ylabel(r"$|I(m)|$ bounds")
    ax.set_xlim(ms[0], mB * 1.02)
    ax.legend(loc="lower right")
    panel_label(ax, "b")
    rec.check("upper bound strictly negative and above the floor on (0, m_B]",
              np.all(up < 0) and np.all(up >= lo - 1e-12),
              f"max upper bound on [0.05,m_B] = {up.max():.3e}")
    evidence_tag(fig, "Evidence: analytical bounds (Lemmas 2–3) evaluated numerically; 1-D optimisation of an explicit trial formula. I(m) itself is not computed.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def fig3(records):
    C0, rho, sigma, mB = constants()
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F3", stem="fig3-mass-range-and-binding-factor",
        title="Admissible mass range m ≤ m_B and the strict-decrease factor of Lemma 6",
        statement="Definition of m_B; Lemma 6 (strictly decreasing specific energy), inequality (4)",
        evidence=["analytical", "illustrative"],
        parameters=dict(beta=BETA, gamma=GAMMA, k_range=[0, 2.5]),
        caption=(
            r"(a) Threshold $m_B=3\beta/\big(\gamma\sqrt{k^4+3\beta^2/(32\gamma)}\big)$ as a "
            r"function of the preferred wavenumber $k$, for three ratios $\beta^2/\gamma$. "
            r"Theorem 1 applies below each curve. The region above a curve is not covered by the "
            r"theorem; nothing is asserted there (in particular, no instability). "
            r"(b) The factor $\Phi(a,b)=1+\frac{b-a}{a}\big(1-\frac{a+b}{2m_B}\big)$ in "
            r"$e(b)\le\Phi(a,b)\,e(a)$, inequality (4), on its domain $0<a<b$, $a+b<2m_B$ "
            r"(shown for $\beta=\gamma=k=1$). Since $e(a)<0$ and $\Phi>1$, the specific energy "
            r"$e=I/a$ strictly decreases on $(0,m_B]$, which yields strict binding "
            r"(Proposition 7). Colour shows $\Phi-1$ on a logarithmic scale."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.6), gridspec_kw=dict(wspace=0.35))
    ax = axs[0]
    k = np.linspace(0, 2.5, 500)
    for (beta, gamma, col, lab) in [(1.0, 1.0, OI["blue"], r"$\beta=1,\ \gamma=1$"),
                                    (2.0, 1.0, OI["vermillion"], r"$\beta=2,\ \gamma=1$"),
                                    (1.0, 2.0, OI["green"], r"$\beta=1,\ \gamma=2$")]:
        mBk = 3 * beta / (gamma * np.sqrt(k**4 + 3 * beta**2 / (32 * gamma)))
        ax.plot(k, mBk, color=col, label=lab)
        if beta == 1 and gamma == 1:
            ax.fill_between(k, 0, mBk, color=col, alpha=0.12, lw=0)
    ax.text(0.25, 1.2, r"$0<m\leq m_B$:" + "\nTheorem 1 applies\n" + r"($\beta=\gamma=1$)",
            fontsize=7, color=OI["blue"])
    ax.set_yscale("log")
    ax.set_xlabel(r"preferred wavenumber $k$")
    ax.set_ylabel(r"$m_B$")
    ax.set_xlim(0, 2.5)
    ax.set_ylim(0.3, 40)
    ax.legend(loc="upper right")
    panel_label(ax, "a")

    ax = axs[1]
    n = 400
    a = np.linspace(1e-3, mB, n)
    A, B = np.meshgrid(a, np.linspace(1e-3, 2 * mB, n), indexing="xy")
    dom = (B > A) & (A + B < 2 * mB)
    Phi1 = np.where(dom, (B - A) / A * (1 - (A + B) / (2 * mB)), np.nan)
    pc = ax.pcolormesh(A, B, Phi1, norm=LogNorm(vmin=1e-3, vmax=1e2), cmap="cividis",
                       shading="auto", rasterized=True)
    cb = fig.colorbar(pc, ax=ax, pad=0.02)
    cb.set_label(r"$\Phi(a,b)-1$")
    aa = np.linspace(0, mB, 100)
    ax.plot(aa, aa, color=OI["black"], lw=0.6)
    ax.plot(aa, 2 * mB - aa, color=OI["black"], lw=0.6)
    ax.plot(aa[aa <= mB], np.minimum(mB, 2 * mB - aa)[aa <= mB] * 0 + mB, color=OI["vermillion"],
            lw=0.8, ls="--")
    ax.text(0.05 * mB, 1.03 * mB, r"$b=m_B$", color=OI["vermillion"], fontsize=7)
    ax.text(0.55 * mB, 0.42 * mB, r"$b=a$", fontsize=7, rotation=38)
    ax.text(0.62 * mB, 1.45 * mB, r"$a+b=2m_B$", fontsize=7, rotation=-38)
    ax.set_xlabel(r"$a$")
    ax.set_ylabel(r"$b$")
    ax.set_xlim(0, mB)
    ax.set_ylim(0, 2 * mB)
    panel_label(ax, "b")
    rec.check("Φ−1 > 0 on the whole domain of inequality (4)", np.nanmin(Phi1) > 0,
              f"min Φ−1 on grid = {np.nanmin(Phi1):.2e}")
    evidence_tag(fig, "Evidence: analytical formulas (definition of m_B, inequality (4)); coefficient values illustrative.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def proof_citations():
    r"""Direct citations in the manuscript source: for each proof (attached to the preceding
    lemma/proposition/theorem), the statements it cites by \ref, or through \eqref of an equation
    labelled inside that statement's environment or its proof."""
    import re
    from common.lean_check import MATH_ROOT
    from common.registry import PAPERS
    txt = (Path(MATH_ROOT) / PAPERS[AIXIV]["local_source"]).read_text()
    envs = [(m.start(), m.group(2)) for m in
            re.finditer(r"\\begin\{(lemma|proposition|theorem)\}(?:\[[^\]]*\])?\\label\{([^}]+)\}", txt)]
    owner_at = lambda pos: [lab for st, lab in envs if st < pos][-1]  # noqa: E731
    spans = {}
    for st, lab_ in envs:
        kind = re.match(r"\\begin\{(\w+)\}", txt[st:]).group(1)
        end = txt.index("\\end{" + kind + "}", st) + len(kind) + 6
        nxt = re.match(r"\s*\\begin\{proof\}", txt[end:])
        if nxt:
            end = txt.index("\\end{proof}", end)
        spans[lab_] = (st, end)
    eq_owner = {}
    for m in re.finditer(r"\\label\{(eq:[^}]+)\}", txt):
        inside = [lab_ for lab_, (a, b) in spans.items() if a < m.start() < b]
        if inside:
            eq_owner[m.group(1)] = inside[0]
    cites, proofs = {}, {}
    for m in re.finditer(r"\\begin\{proof\}(\[[^\]]*\])?(.*?)\\end\{proof\}", txt, re.S):
        own = "thm:main" if m.group(1) and "thm:main" in m.group(1) else owner_at(m.start())
        body = m.group(2)
        refs = set(re.findall(r"\\ref\{((?:lem|prop|thm)[^}]*)\}", body))
        refs |= {eq_owner[e] for e in re.findall(r"\\eqref\{(eq:[^}]+)\}", body) if e in eq_owner}
        # statement of the environment itself may use equations of earlier statements
        st = [m2 for m2 in envs if m2[1] == own]
        if st:
            start = st[0][0]
            stmt = txt[start:txt.index(r"\end{", start)]
            refs |= {eq_owner[e] for e in re.findall(r"\\eqref\{(eq:[^}]+)\}", stmt) if e in eq_owner}
        refs.discard(own)
        cites.setdefault(own, set()).update(refs)
        proofs[own] = proofs.get(own, "") + body
    return cites, proofs, txt


def fig4(records):
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F4", stem="fig4-proof-architecture",
        title="Logical architecture of the proof of Theorem 1",
        statement="Lemmas 2–6, Propositions 7, 8, 10, Theorem 1; Section 7 extensions",
        evidence=["analytical"],
        caption=(
            r"Dependency structure of the proof of Theorem 1 as written in the manuscript. "
            r"Arrows run from a result to the results whose proofs cite it directly (by reference or "
            r"through an equation it introduces); a direct citation already implied by a chain of arrows "
            r"is not drawn again. The arrows were checked against the LaTeX source. Grey boxes are "
            r"classical inputs cited by the manuscript. The dashed box collects the Section 7 "
            r"(GC01) extensions, which are separate analytical statements: the manuscript "
            r"records their Lean candidates as pending kernel verification, and they are not "
            r"part of Theorem 1. The stability conclusion concerns the entire minimizing set "
            r"$G_m$; it asserts no uniqueness, attraction or spectral nondegeneracy."))
    blue, lb = OI["blue"], "#E8F1F8"
    W = 2.15
    nodes = {
        "L2": dict(xy=(0, 2.2), label="Lemma 2\ncoercivity at fixed mass", fc=lb, ec=blue),
        "L4": dict(xy=(0, 0), label="Lemma 4\nexact dilation adjustment", fc=lb, ec=blue),
        "L3": dict(xy=(2.9, 2.2), label="Lemma 3\n$-C_0m\\leq I(m)<0$", fc=lb, ec=blue),
        "L5": dict(xy=(2.9, 0), label="Lemma 5\n$D\\leq\\rho M,\\ S/Q\\leq\\sigma M/4$", fc=lb, ec=blue),
        "L6": dict(xy=(5.8, 0), label="Lemma 6\n$e(a)=I(a)/a$ strictly\ndecreasing on $(0,m_B]$", fc=lb, ec=blue),
        "P7": dict(xy=(8.7, 0), label="Prop. 7\nstrict binding", fc=lb, ec=blue),
        "P8": dict(xy=(8.7, 1.75), label="Prop. 8\ncompactness modulo\ntranslations", fc=lb, ec=blue),
        "P10": dict(xy=(5.8, 3.6), label="Prop. 10\nglobal well-posedness,\nconservation of $M,H$", fc=lb, ec=blue),
        "T1": dict(xy=(11.8, 1.75), label="Theorem 1\n(i) negativity, binding\n(ii) compactness\n(iii) global flow\n(iv) orbital stability of $G_m$", fc="#FFF3DC", ec=OI["orange"], lw=1.0),
        "BL": dict(xy=(8.7, 3.6), label="Brezis-Lieb lemma;\nlocal Gagliardo-Nirenberg", fc="#F2F2F2", ec=OI["grey"]),
        "CL": dict(xy=(11.8, 3.6), label="Cazenave-Lions\nprinciple", fc="#F2F2F2", ec=OI["grey"]),
        "S7": dict(xy=(11.8, -0.15), label="Sec. 7 (GC01) extensions:\nisolated orbits, dilation identity,\nessential spectrum, vortex saddles", fc="white", ec=OI["purple"], ls="--"),
    }
    edges = [("L2", "L3"), ("L2", "P10"), ("L2", "P8", dict(rad=0.22)), ("L3", "L6"),
             ("L3", "P8"), ("L4", "L5"), ("L5", "L6"), ("L6", "P7"), ("P7", "P8"), ("BL", "P8"),
             ("P8", "T1"), ("P10", "T1"), ("CL", "T1"),
             ("T1", "S7", dict(ls="--", color=OI["purple"]))]
    cites, proofs, txt = proof_citations()
    lab = {"L2": "lem:coercivity", "L3": "lem:negative", "L4": "lem:dilation", "L5": "lem:ratio", "L6": "lem:e",
           "P7": "prop:binding", "P8": "prop:compact", "P10": "prop:global", "T1": "thm:main"}
    drawn = {(lab[e[0]], lab[e[1]]) for e in edges if e[0] in lab and e[1] in lab}
    direct = {(a, b) for b, refs in cites.items() for a in refs if a in lab.values() and b in lab.values()}
    import networkx as nx
    Gd = nx.DiGraph(list(drawn))
    implied = all((a, b) in drawn or (a in Gd and b in Gd and nx.has_path(Gd, a, b)) for a, b in direct)
    rec.check("every drawn arrow between manuscript statements is a direct citation in the LaTeX source",
              drawn <= direct, f"not cited: {sorted(drawn - direct)}" if not drawn <= direct else f"{len(drawn)} arrows")
    rec.check("every direct citation is drawn or implied by a chain of arrows", implied,
              f"{len(direct)} direct citations")
    rec.check("classical inputs appear in the cited proofs (Brezis-Lieb, Gagliardo-Nirenberg in Prop. 8; Cazenave-Lions for the final step of Thm 1(iv), Section 8)",
              "Brezis" in proofs["prop:compact"] and "Gagliardo" in proofs["prop:compact"] and "final conservation-plus-compactness step follows the classical Cazenave--Lions" in " ".join(txt.split()))
    rec.check("Section 7 (GC01) exists as a separate section after the proof of Theorem 1",
              txt.index(r"\label{sec:gc01-orbits}") > txt.index(r"Proof of Theorem~\ref{thm:main}(iv)"))
    fig, ax = plt.subplots()
    draw_dag(ax, nodes, edges, fontsize=6.6, unit=0.5)
    evidence_tag(fig, "Evidence: proof structure read from the manuscript; no formal verification is claimed for Theorem 1 in this manuscript.")
    save(fig, OUT, rec.stem)
    records.append(rec)


NOTES = dict(
    contribution=(
        "For the Hamiltonian flow $i\\partial_t u=(\\Delta+k^2)^2u-\\beta|u|^2u+\\gamma|u|^4u$ on "
        "$\\mathbb{R}^2$ with $\\beta,\\gamma,k>0$, the full mass-constrained minimizing set $G_m$ is "
        "orbitally stable in $H^2$ for $0<m\\le m_B=3\\beta/(\\gamma\\sigma)$, "
        "$\\sigma=\\sqrt{k^4+3\\beta^2/(32\\gamma)}$ (Theorem 1). The proof establishes "
        "$-C_0m\\le I(m)<0$ (Lemmas 2–3), strict binding through a strictly decreasing specific "
        "energy (Lemmas 4–6, Proposition 7), compactness of minimizing sequences modulo "
        "translations (Proposition 8) and global well-posedness with conservation "
        "(Proposition 10), then applies the Cazenave–Lions argument."),
    assumptions=[
        "Spatial domain $\\mathbb{R}^2$; phase space $X=H^2(\\mathbb{R}^2;\\mathbb{C})$.",
        "Coefficients $\\beta,\\gamma,k>0$; mass range $0<m\\le m_B$.",
        "Perturbations need not preserve mass exactly (Theorem 1(iv)).",
        "The figures use $\\beta=\\gamma=k=1$ where a numerical value is needed; these values are illustrative.",
    ],
    scope=[
        "Stability is Lyapunov stability of the set $G_m$: no uniqueness, attraction, asymptotic convergence or spectral nondegeneracy is asserted.",
        "Nothing is asserted for $m>m_B$; grey regions in the figures mark the absence of a claim, not instability.",
        "Figure F2 encloses $I(m)$ between rigorous bounds; it does not compute $I(m)$ or a minimizer.",
        "The Section 7 (GC01) statements are separate analytical extensions; the manuscript records their Lean candidates as pending.",
    ],
    formal=("The published manuscript does not claim a Lean verification of Theorem 1. The repository "
            "contains related Lean modules (for example `lean/MathProofs/OrbitalStability.lean`), but "
            "no figure here relies on them."),
)


def build():
    records = []
    fig1(records)
    fig2(records)
    fig3(records)
    fig4(records)
    write_records(Path(__file__).resolve().parent, AIXIV, records)
    render(Path(__file__).resolve().parent, AIXIV, records, NOTES)
    return records


if __name__ == "__main__":
    for r in build():
        print(r.figure_id, r.status, [(c.name, c.passed, c.detail) for c in r.checks])
