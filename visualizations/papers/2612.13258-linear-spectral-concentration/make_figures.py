"""Figures for aiXiv:2612.13258 (v2).

Linear finite-band evolution ∂_t A = (r − aΔ − bΔ²)A on R^d (a, b > 0): exact modal power
law P(ξ,t) = P(ξ,0)e^{2λ(ξ)t} (Proposition 2.1), concentration of the normalised spectral
measure near |ξ| = k⋆ under the essential-support hypothesis (H) (Theorem 3.1), convergence
of the spectral argmax (Theorem 4.1, Corollary 4.2) in the radial formulation (Corollary 5.1),
the counterexample without spectral access (Proposition 6.1) and the torus qualification
(Remark 6.2).

All curves are evaluations of the exact formula (20) for an explicitly chosen illustrative
initial radial spectrum; they illustrate the theorems and are not part of their proofs.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from scipy.optimize import minimize_scalar  # noqa: E402

from common.style import OI, DOUBLE, FigureRecord, save, panel_label, evidence_tag, write_records  # noqa: E402
from common.readme import render  # noqa: E402

AIXIV = "2612.13258"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"

A_, B_, R_ = 2.0, 1.0, -1.0        # k⋆ = sqrt(a/2b) = 1, μ = r + a²/4b = 0 (Remark 3.2 regime)
KS = np.sqrt(A_ / (2 * B_))
MU = R_ + A_**2 / (4 * B_)
K = np.linspace(0.0, 4.0, 40001)
DK = K[1] - K[0]


def P0(k):
    """Illustrative radial initial spectrum (d = 2 radial density, continuous, vanishing at
    infinity).  Dominant bump at k = 0.35, secondary bump at k = 1.8, and a weak broad
    component that gives positive mass near k⋆ (hypothesis (H))."""
    k = np.asarray(k, float)
    return k * (np.exp(-(k - 0.35) ** 2 / 0.02) + 0.3 * np.exp(-(k - 1.8) ** 2 / 0.02)
                + 0.002 * np.exp(-k**2 / 4))


def P0_counter(k):
    """Counterexample datum (Proposition 6.1): smooth, compactly supported in 1.3 < k < 2.3,
    i.e. in |ξ| > k⋆ + δ with δ = 0.3."""
    k = np.asarray(k, float)
    s = (k - 1.8) / 0.5
    out = np.zeros_like(k)
    m = np.abs(s) < 1
    out[m] = k[m] * np.exp(-1.0 / (1 - s[m] ** 2))
    return out


def lam(k):
    return MU - B_ * (k**2 - KS**2) ** 2


def logP(k, t, p0=P0):
    with np.errstate(divide="ignore"):
        return np.log(p0(k)) + 2 * lam(k) * t


def normalised(t, p0=P0):
    lp = logP(K, t, p0)
    w = np.exp(lp - lp.max())
    return w / (np.sum(w) * DK), lp.max()


def argmax_k(t, p0=P0):
    lp = logP(K, t, p0)
    i = int(np.argmax(lp))
    lo, hi = K[max(i - 2, 1)], K[min(i + 2, len(K) - 1)]
    res = minimize_scalar(lambda k: -logP(np.array([k]), t, p0)[0], bounds=(lo, hi),
                          method="bounded", options=dict(xatol=1e-12))
    return res.x


def fig1(records):
    times = [0, 2, 5, 20, 80]
    cols = [OI["grey"], OI["sky"], OI["blue"], OI["green"], OI["vermillion"]]
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-radial-spectrum-evolution",
        title="Normalised radial spectral density concentrates on k = k⋆ while the total power decays",
        statement="Proposition 2.1 (6); radial law (20); Theorem 3.1 / Corollary 5.1 (21); Remark 3.2",
        evidence=["analytical", "illustrative"],
        parameters=dict(a=A_, b=B_, r=R_, kstar=float(KS), mu=MU, d=2, times=times,
                        initial_spectrum="k[exp(-(k-0.35)^2/0.02) + 0.3 exp(-(k-1.8)^2/0.02) + 0.002 exp(-k^2/4)]"),
        caption=(
            r"Exact evolution (20), $\mathcal{P}(k,t)=\mathcal{P}(k,0)e^{2[\mu-b(k^2-k_\star^2)^2]t}$, of an "
            r"illustrative radial initial spectrum for $a=2$, $b=1$, $r=-1$, so $k_\star=1$ and "
            r"$\mu=0$. The initial spectrum (grey) peaks at $k=0.35$ and carries only a weak broad "
            r"component near $k_\star$, which suffices for hypothesis (H). (a) Normalised density "
            r"$\mathcal{P}(k,t)/Z(t)$ (logarithmic axis): mass concentrates in every fixed neighbourhood of $k_\star$ "
            r"(Corollary 5.1). (b) The unnormalised total $Z(t)=\int\mathcal{P}\,dk$ tends to zero because "
            r"$\mu=0$ and the shell has measure zero (Remark 3.2): concentration of $\mathcal{P}/Z$ does "
            r"not mean persistent amplitude. The curves evaluate the exact formula; the initial "
            r"spectrum is an illustrative choice, not data from the manuscript."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.45), gridspec_kw=dict(width_ratios=[1.55, 1]))
    ax = axs[0]
    for t, c in zip(times, cols):
        p, _ = normalised(t)
        ax.semilogy(K, p, color=c, lw=1.1, label=rf"$t={t}$")
    ax.axvline(KS, color=OI["black"], lw=0.5, ls=":")
    ax.text(KS + 0.03, 2e-4, r"$k_\star$", fontsize=7)
    ax.set_xlim(0, 2.6)
    ax.set_ylim(1e-4, 40)
    ax.set_xlabel(r"radial wavenumber $k$")
    ax.set_ylabel(r"$\mathcal{P}(k,t)/Z(t)$")
    ax.legend(loc="upper right", fontsize=6.5, ncol=1)
    panel_label(ax, "a")
    ax = axs[1]
    ts = np.linspace(0, 80, 401)
    Z = []
    for t in ts:
        lp = logP(K, t)
        Z.append(np.exp(lp.max()) * np.sum(np.exp(lp - lp.max())) * DK)
    Z = np.array(Z)
    ax.semilogy(ts, Z / Z[0], color=OI["blue"], lw=1.2)
    ax.set_xlabel(r"$t$")
    ax.set_ylabel(r"$Z(t)/Z(0)$")
    ax.set_xlim(0, 80)
    panel_label(ax, "b")
    fig.tight_layout(w_pad=1.6)
    # checks
    t = 5.0
    direct = P0(K) * np.exp(2 * lam(K) * t)
    rel = np.max(np.abs(direct - np.exp(logP(K, t))) / np.maximum(direct.max(), 1e-300))
    # exact formula versus a numerical ODE solve of dP/dt = 2λP at sample wavenumbers (RK4)
    ks = np.array([0.35, 0.9, 1.0, 1.1, 1.8])
    p = P0(ks).copy()
    h = 2.5e-4
    for _ in range(int(t / h)):
        f = lambda y: 2 * lam(ks) * y  # noqa: E731
        k1 = f(p); k2 = f(p + h / 2 * k1); k3 = f(p + h / 2 * k2); k4 = f(p + h * k3)  # noqa: E702
        p = p + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    dev = np.max(np.abs(p - P0(ks) * np.exp(2 * lam(ks) * t)) / (P0(ks) * np.exp(2 * lam(ks) * t)))
    rec.check("(6)/(20): closed form equals RK4 solution of dP/dt = 2λP at five wavenumbers (t = 5)",
              dev < 1e-9, f"max rel dev {dev:.1e}")
    rec.check("log-domain evaluation equals direct evaluation", rel < 1e-12, f"{rel:.1e}")
    rec.check("(H): P(k,0) > 0 on every neighbourhood of k⋆", P0(np.array([KS]))[0] > 0,
              f"P(k⋆,0) = {P0(np.array([KS]))[0]:.3e}")
    rec.check("Z(t) is decreasing (μ = 0)", bool(np.all(np.diff(Z) < 0)))
    evidence_tag(fig, "Evidence: analytical formula evaluated for an illustrative initial spectrum.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def nu_E(t, delta, p0=P0):
    lp = logP(K, t, p0)
    w = np.exp(lp - lp.max())
    m = np.abs(K - KS) >= delta
    return np.sum(w[m]) / np.sum(w)


def C_delta(delta, p0=P0):
    """C_δ = F/c_δ from the proof of Theorem 3.1, with B_δ = {q < m_δ/2}, q = (k²−k⋆²)²,
    m_δ = k⋆²δ² (radial form)."""
    f = p0(K)
    F = np.sum(f) * DK
    q = (K**2 - KS**2) ** 2
    c = np.sum(f[q < KS**2 * delta**2 / 2]) * DK
    return F / c


def fig2(records):
    deltas = [0.1, 0.2, 0.3]
    cols = [OI["blue"], OI["vermillion"], OI["green"]]
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-concentration-and-argmax",
        title="Exponential concentration bound and the O(t^-1/2) argmax bound",
        statement="Theorem 3.1 (ν_t(E_δ) ≤ C_δ e^{-b k⋆² δ² t}); Corollary 4.2 (18) in the radial form of Corollary 5.1",
        evidence=["analytical", "numerical", "illustrative"],
        parameters=dict(a=A_, b=B_, r=R_, kstar=float(KS), deltas=deltas, t_max=200),
        caption=(
            r"Same datum as Figure F1. (a) Mass outside the tube, $\nu_t(E_\delta)$ with "
            r"$E_\delta=\{|k-k_\star|\ge\delta\}$ (solid), and the bound $C_\delta e^{-bk_\star^2\delta^2t}$ "
            r"of Theorem 3.1 (dashed), with $C_\delta=F/c_\delta$ computed exactly as in its proof "
            r"($F=\int\mathcal{P}(k,0)dk$, $c_\delta$ the initial mass of $\{q<k_\star^2\delta^2/2\}$). "
            r"The bound holds at every sampled $t$ and is far from sharp for this datum; for $\delta=0.1$ it "
            r"exceeds 1 throughout the window and lies off-scale. (b) Radial argmax "
            r"error $|k_t-k_\star|$ (solid) and the bound (18), "
            r"$\sqrt{\log(M/\mathcal{P}(k_\star,0))/(2bk_\star^2t)}$ with $M=\sup_k\mathcal{P}(k,0)$ (dashed). "
            r"For small $t$ the maximiser remains at the initial peak near $k=0.35$ and then jumps to "
            r"the neighbourhood of $k_\star$. For this smooth datum the observed error decays faster "
            r"than $t^{-1/2}$ (dotted reference slope $t^{-1}$); (18) is an upper bound, and no claim "
            r"about its sharpness is made."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.5))
    ts = np.linspace(0, 200, 801)
    ax = axs[0]
    allok = True
    for d, c in zip(deltas, cols):
        nu = np.array([nu_E(t, d) for t in ts])
        Cd = C_delta(d)
        bound = Cd * np.exp(-B_ * KS**2 * d**2 * ts)
        allok &= bool(np.all(nu <= bound * (1 + 1e-12)))
        ax.semilogy(ts, nu, color=c, lw=1.2, label=rf"$\delta={d}$")
        ax.semilogy(ts, np.minimum(bound, 10), color=c, lw=0.9, ls="--")
    ax.set_ylim(1e-12, 5)
    ax.set_xlim(0, 200)
    ax.set_xlabel(r"$t$")
    ax.set_ylabel(r"$\nu_t(E_\delta)$")
    ax.legend(loc="center right", fontsize=6.5, title=r"solid: $\nu_t(E_\delta)$" "\n" r"dashed: bound",
              title_fontsize=6.2)
    panel_label(ax, "a")
    rec.check("ν_t(E_δ) ≤ C_δ e^{-b k⋆² δ² t} at all 801 sampled t, δ ∈ {0.1, 0.2, 0.3}", allok)

    ax = axs[1]
    tt = np.logspace(-1, 3, 161)
    kt = np.array([argmax_k(t) for t in tt])
    err = np.abs(kt - KS)
    M = P0(K).max()
    bnd = np.sqrt(np.log(M / P0(np.array([KS]))[0]) / (2 * B_ * KS**2 * tt))
    ax.loglog(tt, err, color=OI["blue"], lw=1.2, label=r"$|k_t-k_\star|$")
    ax.loglog(tt, bnd, color=OI["orange"], lw=1.0, ls="--", label=r"bound (18)")
    ref = err[-1] * tt[-1] / tt
    ax.loglog(tt[tt > 20], ref[tt > 20], color=OI["grey"], lw=0.8, ls=":", label=r"slope $-1$")
    ax.set_xlabel(r"$t$")
    ax.set_ylabel(r"radial argmax error")
    ax.set_xlim(0.1, 1000)
    ax.legend(loc="lower left", fontsize=6.5)
    panel_label(ax, "b")
    fig.tight_layout(w_pad=1.6)
    rec.check("(18) holds at all 161 sampled t", bool(np.all(err <= bnd)),
              f"min(bound − error) = {np.min(bnd - err):.3e}")
    rec.check("argmax error → 0 (k_t → k⋆)", err[-1] < 1e-3, f"|k_t − k⋆| at t = 1000: {err[-1]:.2e}")
    evidence_tag(fig, "Evidence: exact formula (20) with quadrature and bounded 1D optimisation; illustrative datum; bounds from the manuscript.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def fig3(records):
    delta = 0.3
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F3", stem="fig3-counterexample-and-torus",
        title="Why hypothesis (H) is needed, and why a fixed torus need not select k⋆",
        statement="Proposition 6.1 (failure without spectral access); Remark 6.2 (flat tori)",
        evidence=["analytical", "illustrative"],
        parameters=dict(a=A_, b=B_, r=R_, kstar=float(KS), delta=delta, counter_support=[1.3, 2.3],
                        torus_d=1, L_range=[3, 40]),
        caption=(
            r"(a) Radial argmax $k_t$ for the datum of Figure F1, which satisfies (H), and for the "
            r"counterexample datum of Proposition 6.1, a smooth bump supported in $1.3<k<2.3$, i.e. "
            r"in $|\xi|>k_\star+\delta$ with $\delta=0.3$. The multiplier preserves Fourier support, "
            r"so the counterexample's maximiser stays in $k>k_\star+\delta$ for all $t$ (shaded region "
            r"excluded). (b) Remark 6.2 on $\mathbb T^1_L$ with every lattice mode populated: the "
            r"selected radius is the admissible $|\xi_n|=2\pi|n|/L$ maximising $\lambda$, and its "
            r"distance to $k_\star$ (markers) vanishes only when $k_\star L/2\pi$ is an integer. It "
            r"never exceeds the lattice spacing $2\pi/L$ (dashed), since the maximiser is one of the "
            r"two lattice radii bracketing $k_\star$. Both panels evaluate exact formulas."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.45))
    ax = axs[0]
    tt = np.logspace(-1, 3, 161)
    k1 = np.array([argmax_k(t) for t in tt])
    k2 = np.array([argmax_k(t, P0_counter) for t in tt])
    ax.axhspan(KS - delta, KS + delta, color=OI["lightgrey"], alpha=0.6, lw=0)
    ax.axhline(KS, color=OI["black"], lw=0.5, ls=":")
    ax.semilogx(tt, k1, color=OI["blue"], lw=1.2, label=r"datum satisfying (H)")
    ax.semilogx(tt, k2, color=OI["vermillion"], lw=1.2, label=r"support in $k>k_\star+\delta$")
    ax.text(0.13, KS + 0.03, r"$k_\star$", fontsize=7)
    ax.text(0.13, KS - delta + 0.03, r"$|k-k_\star|<\delta$", fontsize=6.5, color=OI["grey"])
    ax.set_xlabel(r"$t$")
    ax.set_ylabel(r"radial argmax $k_t$")
    ax.set_ylim(0, 2.2)
    ax.set_xlim(0.1, 1000)
    ax.legend(loc="upper left", bbox_to_anchor=(0.0, 0.92), fontsize=6.5)
    panel_label(ax, "a")
    rec.check("counterexample maximiser satisfies k_t > k⋆ + δ for all sampled t", bool(np.all(k2 > KS + delta)),
              f"min k_t = {k2.min():.4f}")
    rec.check("counterexample datum vanishes on k ≤ k⋆ + δ", float(np.max(P0_counter(K[K <= KS + delta]))) == 0.0)

    ax = axs[1]
    Ls = np.linspace(3, 40, 3701)
    dist = []
    for L in Ls:
        n = np.arange(0, int(KS * L / (2 * np.pi)) + 3)
        kn = 2 * np.pi * n / L
        dist.append(abs(kn[np.argmax(lam(kn))] - KS))
    dist = np.array(dist)
    ax.plot(Ls, dist, ".", ms=1.2, color=OI["blue"], label=r"selected radius")
    ax.plot(Ls, 2 * np.pi / Ls, color=OI["orange"], lw=0.9, ls="--", label=r"lattice spacing $2\pi/L$")
    res = [2 * np.pi * n / KS for n in range(1, 7) if 2 * np.pi * n / KS <= 40]
    ax.plot(res, [0] * len(res), "o", ms=3, mfc="white", mec=OI["vermillion"], mew=0.9,
            label=r"$k_\star L/2\pi\in\mathbb{N}$")
    ax.set_xlabel(r"period $L$")
    ax.set_ylabel(r"$||\xi_{n_*}|-k_\star|$")
    ax.set_xlim(3, 40)
    ax.set_ylim(-0.03, 1.1)
    ax.legend(loc="upper right", fontsize=6.5)
    panel_label(ax, "b")
    fig.tight_layout(w_pad=1.6)
    rec.check("selected lattice radius within one spacing 2π/L of k⋆", bool(np.all(dist <= 2 * np.pi / Ls + 1e-12)))
    evidence_tag(fig, "Evidence: exact formulas; (a) illustrative data, (b) exhaustive lattice maximisation.")
    save(fig, OUT, rec.stem)
    records.append(rec)


NOTES = dict(
    contribution=(
        "For $\\partial_tA=(r-a\\Delta-b\\Delta^2)A$ on $\\mathbb R^d$ with $a,b>0$: the exact modal power law "
        "$P(\\xi,t)=P(\\xi,0)e^{2\\lambda(\\xi)t}$; exponential concentration of the normalised spectral measure "
        "in every tube around $|\\xi|=k_\\star=\\sqrt{a/2b}$ under the essential-support hypothesis (H); radial "
        "convergence of every spectral maximiser under an additional $C_0$ hypothesis, with an $O(t^{-1/2})$ "
        "bound when a shell frequency is populated; the radial formulation; a counterexample showing (H) is "
        "needed; and a torus qualification. The manuscript stresses that this is linear spectral selection, "
        "not nonlinear localisation or confinement."),
    assumptions=[
        "$d\\ge1$, $a,b>0$, $r\\in\\mathbb R$, $A_0\\in L^2(\\mathbb R^d)$, $A_0\\ne0$; unitary Fourier transform (2).",
        "Theorem 3.1 requires (H): positive initial spectral mass in every tube around $|\\xi|=k_\\star$.",
        "Theorem 4.1 additionally requires a nonnegative $C_0$ representative of $|\\hat A_0|^2$; Corollary 4.2 requires $f(\\eta_\\star)>0$ at a shell point.",
        "Figures: $a=2$, $b=1$, $r=-1$ ($k_\\star=1$, $\\mu=0$); radial ($d=2$) initial spectra chosen for illustration.",
    ],
    scope=[
        "The figures illustrate the theorems for explicit data; they are not additional evidence beyond the proofs.",
        "Nothing here implies a whole-space bound state, nonlinear pattern persistence, phase or direction selection, or spatial confinement (Section 7).",
        "The observed $t^{-1}$ decay of the argmax error in F2(b) is a property of the chosen smooth datum only.",
    ],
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
