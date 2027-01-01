"""Figures for aiXiv:2612.13259 (v2).

Centered Swift–Hohenberg linear operator L_r = rI − a(Δ + k⋆²)² on L²(R^d), a, k⋆ > 0:
σ(L_r) = (−∞, r], ‖e^{tL_r}‖ = e^{rt}, critical parameter r_c = 0 with the three-way
classification of Theorem 1, the unstable annulus (Proposition 1) and near-onset width
(Remark 1), the periodic-box threshold r_c(L) → 0 (Proposition 2) and the centered versus
uncentered translation r_{0,c} = −α²/(4b) (Proposition 3).

The manuscript proves a linear spectral-instability threshold only; nothing here concerns
nonlinear pattern existence, saturation or localisation.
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

AIXIV = "2612.13259"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
A_, KS = 1.0, 1.0


def lam(k, r, a=A_, ks=KS):
    return r - a * (k**2 - ks**2) ** 2


def fig1(records):
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-stability-diagram",
        title="Linear stability diagram: unstable annulus opening at r = 0",
        statement="Theorem 1 (r_c = 0); Proposition 1 (8)-(9); Remark 1 (near-onset half-width)",
        evidence=["analytical"],
        parameters=dict(a=A_, kstar=KS, r_values_b=[-0.3, 0.0, 0.3]),
        caption=(
            r"(a) Sign of the growth rate $\lambda_r(k)=r-a(|k|^2-k_\star^2)^2$ in the $(|k|,r)$ plane "
            r"($a=1$, $k_\star=1$). The unstable set (8) is shaded; its boundary is "
            r"$|k|^2=k_\star^2\pm\sqrt{r/a}$. It is empty for $r\le0$ and opens at $r=0$ from the shell "
            r"$|k|=k_\star$, so $r_c=0$ (3). For $0<r<ak_\star^4$ it is the annulus (9); for "
            r"$r\ge ak_\star^4$ the inner radius reaches zero. The dashed curves show the near-onset "
            r"half-width $\sqrt{r/a}/(2k_\star)$ of Remark 1, which is asymptotic as $r\downarrow0$ only. "
            r"(b) $\lambda_r$ for $r=-0.3,0,0.3$: the maximum $r$ is attained exactly on $|k|=k_\star$ "
            r"(wavelength $2\pi/k_\star$), and the essential range is $(-\infty,r]=\sigma(L_r)$."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.55))
    ax = axs[0]
    k = np.linspace(0, 1.8, 721)
    r = np.linspace(-0.6, 1.6, 881)
    Kg, Rg = np.meshgrid(k, r)
    ax.contourf(Kg, Rg, (lam(Kg, Rg) > 0).astype(float), levels=[0.5, 1.5], colors=[OI["vermillion"]], alpha=0.22)
    rr = np.linspace(0, 1.6, 801)
    outer = np.sqrt(KS**2 + np.sqrt(rr / A_))
    inner = np.sqrt(np.clip(KS**2 - np.sqrt(rr / A_), 0, None))
    ax.plot(outer, rr, color=OI["vermillion"], lw=1.1)
    ax.plot(inner[rr < A_ * KS**4], rr[rr < A_ * KS**4], color=OI["vermillion"], lw=1.1)
    rs = np.linspace(0, 0.5, 200)
    hw = np.sqrt(rs / A_) / (2 * KS)
    ax.plot(KS + hw, rs, color=OI["black"], lw=0.8, ls="--")
    ax.plot(KS - hw, rs, color=OI["black"], lw=0.8, ls="--")
    ax.axhline(0, color=OI["black"], lw=0.6)
    ax.axhline(A_ * KS**4, color=OI["grey"], lw=0.6, ls=":")
    ax.axvline(KS, color=OI["grey"], lw=0.5, ls=":")
    ax.text(1.75, 0.03, r"$r_c=0$", ha="right", va="bottom", fontsize=7)
    ax.text(1.75, A_ * KS**4 + 0.03, r"$r=ak_\star^4$", ha="right", va="bottom", fontsize=7, color=OI["grey"])
    ax.text(1.0, 0.55, r"$\lambda_r>0$", ha="center", fontsize=7.5, color=OI["vermillion"])
    ax.text(0.45, -0.35, r"$\lambda_r<0$ for all $k$", ha="center", fontsize=7)
    ax.set_xlabel(r"$|k|/k_\star$")
    ax.set_ylabel(r"$r/(ak_\star^4)$")
    ax.set_xlim(0, 1.8)
    ax.set_ylim(-0.6, 1.6)
    panel_label(ax, "a")
    ax = axs[1]
    kk = np.linspace(0, 1.8, 721)
    for rv, c in zip([-0.3, 0.0, 0.3], [OI["blue"], OI["black"], OI["vermillion"]]):
        ax.plot(kk, lam(kk, rv), color=c, lw=1.2, label=rf"$r={rv:g}$")
        ax.plot([KS], [rv], "o", ms=3, color=c)
    ax.axhline(0, color=OI["grey"], lw=0.5)
    ax.axvline(KS, color=OI["grey"], lw=0.5, ls=":")
    ax.set_xlabel(r"$|k|/k_\star$")
    ax.set_ylabel(r"$\lambda_r(k)/(ak_\star^4)$")
    ax.set_xlim(0, 1.8)
    ax.set_ylim(-2.0, 0.6)
    ax.legend(loc="lower left", fontsize=6.5)
    panel_label(ax, "b")
    fig.tight_layout(w_pad=1.6)
    # checks
    rb = np.linspace(1e-4, 0.99, 400)
    bo = lam(np.sqrt(KS**2 + np.sqrt(rb)), rb)
    bi = lam(np.sqrt(KS**2 - np.sqrt(rb)), rb)
    rec.check("λ_r = 0 on both boundary radii of (9)", max(np.abs(bo).max(), np.abs(bi).max()) < 1e-13,
              f"max |λ| = {max(np.abs(bo).max(), np.abs(bi).max()):.1e}")
    rsmall = np.array([1e-2, 1e-4, 1e-6, 1e-8])
    half = (np.sqrt(KS**2 + np.sqrt(rsmall / A_)) - np.sqrt(KS**2 - np.sqrt(rsmall / A_))) / 2
    ratio = half / (np.sqrt(rsmall / A_) / (2 * KS))
    rec.check("exact half-width / (2k⋆)⁻¹√(r/a) → 1 as r ↓ 0 (Remark 1)", abs(ratio[-1] - 1) < 1e-6,
              "ratios " + ", ".join(f"{x:.8f}" for x in ratio))
    kd = np.linspace(0, 3, 300001)
    rec.check("sup_k λ_r = r attained at |k| = k⋆ (r = 0.3)", abs(lam(kd, 0.3).max() - 0.3) < 1e-15 and
              abs(kd[np.argmax(lam(kd, 0.3))] - KS) < 1e-5)
    evidence_tag(fig, "Evidence: analytical (closed-form dispersion relation).")
    save(fig, OUT, rec.stem)
    records.append(rec)


def norm_ratio(t, r, w, center=KS, a=A_):
    """‖e^{tL_r}u₀‖/‖u₀‖ in d = 1 for the even datum |û₀(k)|² = Gaussian bumps of width w at ±center
    (exact Plancherel formula (7), evaluated by adaptive quadrature)."""
    f = lambda k: np.exp(-((k - center) ** 2) / (2 * w**2)) + np.exp(-((k + center) ** 2) / (2 * w**2))  # noqa: E731
    g = lambda k: np.exp(2 * t * lam(k, r, a)) * f(k)  # noqa: E731
    lim = center + 12 * w + 2
    num, _ = quad(g, -lim, lim, points=[-center, -KS, KS, center], limit=400, epsabs=0, epsrel=1e-12)
    den, _ = quad(f, -lim, lim, points=[-center, center], limit=400, epsabs=0, epsrel=1e-12)
    return np.sqrt(num / den)


def fig2(records):
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-critical-strong-not-uniform",
        title="At r = 0 every solution decays, but the semigroup norm stays 1",
        statement="Theorem 1, cases 1-3; ‖e^{tL_r}‖ = e^{rt} (2); Plancherel identity (7)",
        evidence=["analytical", "numerical", "illustrative"],
        parameters=dict(a=A_, kstar=KS, d=1, widths=[0.3, 0.1, 0.03, 0.01], r_values=[-0.05, 0, 0.05]),
        caption=(
            r"Exact solution norms in $d=1$ ($a=1$, $k_\star=1$) for even data with $|\hat u_0|^2$ a pair "
            r"of Gaussian bumps of width $w$ centred at $\pm k_\star$, computed from the Plancherel "
            r"formula (7) by adaptive quadrature. (a) At $r=0$, each solution norm decreases to zero "
            r"(strong stability), more slowly for data concentrated closer to the shell; for these data "
            r"the decay follows $t^{-1/4}$ (dotted), a Laplace-type rate specific to data with "
            r"$\hat u_0(\pm k_\star)\ne0$ in $d=1$. The semigroup norm $\|e^{tL_0}\|=1$ (dashed) is the "
            r"supremum over all data and is never attained, so the decay is not uniform. (b) The "
            r"three regimes of Theorem 1 for the datum $w=0.03$: exponential decay for $r<0$, strong "
            r"but non-uniform decay at $r=0$, and exponential growth for $r>0$, each below the "
            r"semigroup norm $e^{rt}$ (dashed). The data are illustrative."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.55))
    ax = axs[0]
    ts = np.logspace(-1, 4, 61)
    widths = [0.3, 0.1, 0.03, 0.01]
    cols = [OI["sky"], OI["blue"], OI["green"], OI["vermillion"]]
    curves = {}
    for w, c in zip(widths, cols):
        y = np.array([norm_ratio(t, 0.0, w) for t in ts])
        curves[w] = y
        ax.loglog(ts, y, color=c, lw=1.2, label=rf"$w={w:g}$")
    ax.axhline(1, color=OI["black"], lw=0.7, ls="--")
    ax.text(0.13, 1.08, r"$\|e^{tL_0}\|_{2\to2}=1$", fontsize=6.8)
    y0 = curves[0.3]
    ref = y0[-1] * (ts / ts[-1]) ** -0.25
    ax.loglog(ts[ts > 30], ref[ts > 30], color=OI["grey"], lw=0.8, ls=":")
    ax.text(1500, 0.115, r"$t^{-1/4}$", fontsize=6.8, color=OI["grey"])
    ax.set_xlabel(r"$t$ (units $1/(ak_\star^4)$)")
    ax.set_ylabel(r"$\|e^{tL_0}u_0\|_2/\|u_0\|_2$")
    ax.set_ylim(0.02, 1.6)
    ax.set_xlim(0.1, 1e4)
    ax.legend(loc="lower left", fontsize=6.5)
    panel_label(ax, "a")
    ax = axs[1]
    tl = np.linspace(0, 60, 121)
    for rv, c in zip([-0.05, 0.0, 0.05], [OI["blue"], OI["black"], OI["vermillion"]]):
        y = np.array([norm_ratio(t, rv, 0.03) for t in tl])
        ax.semilogy(tl, y, color=c, lw=1.2, label=rf"$r={rv:g}$")
        ax.semilogy(tl, np.exp(rv * tl), color=c, lw=0.7, ls="--")
    ax.set_xlabel(r"$t$")
    ax.set_ylabel(r"$\|e^{tL_r}u_0\|_2/\|u_0\|_2$")
    ax.set_xlim(0, 60)
    ax.legend(loc="upper left", fontsize=6.5, title=r"dashed: $e^{rt}$", title_fontsize=6.2)
    panel_label(ax, "b")
    fig.tight_layout(w_pad=1.6)
    mono = all(np.all(np.diff(curves[w]) < 0) for w in widths)
    rec.check("r = 0: every plotted solution norm strictly decreasing", mono)
    rec.check("r = 0: norms < 1 = ‖e^{tL_0}‖ for t > 0", all(np.all(curves[w] < 1) for w in widths))
    order = all(np.all(curves[widths[i]] <= curves[widths[i + 1]] + 1e-14) for i in range(3))
    rec.check("at each t, data closer to the shell decay more slowly (sup over data approaches 1)", order,
              f"at t = 1e4: {', '.join(f'{curves[w][-1]:.3f}' for w in widths)}")
    slope = np.polyfit(np.log(ts[-10:]), np.log(curves[0.3][-10:]), 1)[0]
    rec.check("observed late-time slope for w = 0.3 is −1/4 (reference curve)", abs(slope + 0.25) < 0.01,
              f"slope {slope:.4f}")
    yb = np.array([norm_ratio(t, 0.05, 0.03) for t in tl])
    rec.check("r > 0 growth stays below e^{rt} and grows", bool(np.all(yb <= np.exp(0.05 * tl) + 1e-12) and yb[-1] > 5))
    evidence_tag(fig, "Evidence: exact Plancherel formula evaluated by adaptive quadrature for illustrative data.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def rc_L(L, d, a=A_, ks=KS):
    m = int(np.ceil(ks * L / (2 * np.pi))) + 1
    n = np.arange(-m, m + 1)
    grids = np.meshgrid(*([n] * d), indexing="ij")
    q = sum(g.astype(float) ** 2 for g in grids) * (2 * np.pi / L) ** 2
    return a * np.min((q - ks**2) ** 2)


def fig3(records):
    alpha, b = 2.0, 1.0
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F3", stem="fig3-periodic-threshold-and-translation",
        title="Periodic-box threshold r_c(L) and centered versus uncentered control parameters",
        statement="Proposition 2 (10)-(11); Proposition 3 (12)-(13)",
        evidence=["analytical", "numerical"],
        parameters=dict(a=A_, kstar=KS, L_range=[2, 40], d=[1, 2, 3], alpha=alpha, b=b),
        caption=(
            r"(a) Threshold $r_c(L)=a\min_{n\in\mathbb Z^d}(|2\pi n/L|^2-k_\star^2)^2$ on the torus "
            r"$\mathbb T^d_L$ (10), $a=1$, $k_\star=1$, computed by exhaustive minimisation over the "
            r"lattice, for $d=1,2,3$. It vanishes exactly when an admissible wavevector lies on the "
            r"shell (these zeros fall off the logarithmic axis) and tends to zero as $L\to\infty$ (11); "
            r"the set of zeros is larger for larger $d$. (b) Neutral curve $r_0=bk^4-\alpha k^2$ of the uncentered "
            r"dispersion relation $\lambda(k)=r_0+\alpha k^2-bk^4$ ($\alpha=2$, $b=1$): instability first "
            r"occurs at $r_{0,c}=-\alpha^2/(4b)=-1$ (13), at $k_\star^2=\alpha/(2b)$, which is $\mu_c=0$ in "
            r"centered coordinates $\mu=r_0+\alpha^2/(4b)$ (12) (right axis)."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.55), gridspec_kw=dict(width_ratios=[1.35, 1]))
    ax = axs[0]
    Ls = np.linspace(2, 40, 3801)
    cols = {1: OI["blue"], 2: OI["vermillion"], 3: OI["green"]}
    vals = {}
    for d in (1, 2, 3):
        v = np.array([rc_L(L, d) for L in Ls])
        vals[d] = v
        ax.semilogy(Ls, np.maximum(v, 1e-6), color=cols[d], lw=0.9 if d > 1 else 1.1,
                    label=rf"$d={d}$")
    ax.set_ylim(1e-4, 2)
    ax.set_xlim(2, 40)
    ax.set_xlabel(r"period $L$ (units $1/k_\star$)")
    ax.set_ylabel(r"$r_c(L)/(ak_\star^4)$")
    ax.legend(loc="upper right", fontsize=6.5)
    panel_label(ax, "a")
    ax = axs[1]
    k = np.linspace(0, 1.75, 500)
    neutral = b * k**4 - alpha * k**2
    ax.fill_between(k, neutral, 1.5, color=OI["vermillion"], alpha=0.18, lw=0)
    ax.plot(k, neutral, color=OI["vermillion"], lw=1.2)
    kst = np.sqrt(alpha / (2 * b))
    ax.plot([kst], [-alpha**2 / (4 * b)], "o", ms=3.5, color=OI["black"])
    ax.axhline(-alpha**2 / (4 * b), color=OI["black"], lw=0.6, ls="--")
    ax.text(0.05, -alpha**2 / (4 * b) + 0.06, r"$r_{0,c}=-\alpha^2/(4b)$", fontsize=6.8)
    ax.text(1.05, 0.6, r"unstable", fontsize=7, color=OI["vermillion"])
    ax.set_xlabel(r"$k$")
    ax.set_ylabel(r"uncentered parameter $r_0$")
    ax.set_xlim(0, 1.75)
    ax.set_ylim(-1.4, 1.5)
    sec = ax.secondary_yaxis("right", functions=(lambda y: y + alpha**2 / (4 * b), lambda m: m - alpha**2 / (4 * b)))
    sec.set_ylabel(r"centered $\mu=r_0+\alpha^2/(4b)$")
    panel_label(ax, "b")
    fig.tight_layout(w_pad=1.4)
    # checks
    res1 = [2 * np.pi * n / KS for n in (1, 2, 3, 4, 5, 6)]
    rec.check("d = 1: r_c(L) = 0 at L = 2πn/k⋆", max(rc_L(L, 1) for L in res1) < 1e-24)
    rec.check("r_c(L) ≥ 0 for d = 1, 2, 3 (10)",
              bool(all(np.all(vals[d] >= 0) for d in vals)))
    # squeeze bound from the proof: r_c(L) ≤ a(|2π m/L|² − k⋆²)² with |m − L k⋆/2π| ≤ 1/2
    sq = []
    for L in Ls:
        m = np.round(L * KS / (2 * np.pi))
        sq.append(A_ * ((2 * np.pi * m / L) ** 2 - KS**2) ** 2)
    sq = np.array(sq)
    rec.check("r_c(L) ≤ proof's squeeze bound for d = 1, 2, 3",
              bool(all(np.all(vals[d] <= sq + 1e-15) for d in vals)))
    tail = Ls > 30
    rec.check("squeeze bound small for large L (→ 0)", float(sq[tail].max()) < 0.2, f"max for L > 30: {sq[tail].max():.3f}")
    kk = np.linspace(0, 3, 300001)
    nmin = (b * kk**4 - alpha * kk**2).min()
    rec.check("min of neutral curve = −α²/(4b)", abs(nmin + alpha**2 / (4 * b)) < 1e-9, f"{nmin:.10f}")
    # symbolic identity (12)
    import sympy as sp
    r0, al, bb, q = sp.symbols("r0 alpha b q", real=True)
    lhs = r0 + al * q - bb * q**2
    rhs = (r0 + al**2 / (4 * bb)) - bb * (q - al / (2 * bb)) ** 2
    rec.check("sympy: r₀ + α|k|² − b|k|⁴ ≡ μ − b(|k|² − k⋆²)² (12)", sp.simplify(lhs - rhs) == 0)
    evidence_tag(fig, "Evidence: (a) exhaustive lattice minimisation of the exact formula (10); (b) analytical, identity (12) checked symbolically.")
    save(fig, OUT, rec.stem)
    records.append(rec)


DEMO_BODY = r"""
<div class="grid">
<section class="controls">
<label>r <output id="r_v"></output></label><input id="r" type="range" min="-1" max="1.5" step="0.005" value="0.2" data-dec="3">
<label>a <output id="a_v"></output></label><input id="a" type="range" min="0.2" max="3" step="0.01" value="1">
<label>k<sub>&#8902;</sub> <output id="ks_v"></output></label><input id="ks" type="range" min="0.3" max="2" step="0.01" value="1">
<label>box side L (torus T<sup>d</sup><sub>L</sub>) <output id="L_v"></output></label><input id="L" type="range" min="1" max="40" step="0.05" value="9">
<label>dimension d <output id="d_v"></output></label><input id="d" type="range" min="1" max="3" step="1" value="1" data-dec="0">
<div id="status" class="status"></div>
<div id="box" class="status"></div>
<table class="vals" id="vals"></table>
</section>
<section class="plots">
<svg id="p1"></svg>
<svg id="p2"></svg>
<p class="note">Top: growth rate &lambda;<sub>r</sub>(k) = r &minus; a(|k|&sup2; &minus; k<sub>&#8902;</sub>&sup2;)&sup2; against |k| on R<sup>d</sup>; shaded: the unstable set (8).
Dots: the distinct norms |2&pi;n/L|, n &isin; Z<sup>d</sup>, admissible on the torus (filled if unstable). Bottom: periodic threshold
r<sub>c</sub>(L) = a min<sub>n</sub>(|2&pi;n/L|&sup2; &minus; k<sub>&#8902;</sub>&sup2;)&sup2; (10) by exhaustive lattice search; dashed: the current r.
All statements are linear; nothing here concerns nonlinear pattern existence, saturation or selection.</p>
</section>
</div>
"""

DEMO_SCRIPT = r"""
function rcL(L, d, a, ks) { const m = Math.ceil(ks * L / (2 * Math.PI)) + 1, c = (2 * Math.PI / L) ** 2; let best = Infinity;
  const rng = []; for (let i = -m; i <= m; i++) rng.push(i);
  for (const i of rng) for (const j of (d >= 2 ? rng : [0])) for (const k of (d >= 3 ? rng : [0])) {
    const v = ((i * i + j * j + k * k) * c - ks * ks) ** 2; if (v < best) best = v; }
  return a * best; }
function norms(L, d, kmax) { const m = Math.ceil(kmax * L / (2 * Math.PI)), c = (2 * Math.PI / L) ** 2, set = new Set();
  const rng = []; for (let i = -m; i <= m; i++) rng.push(i);
  for (const i of rng) for (const j of (d >= 2 ? rng : [0])) for (const k of (d >= 3 ? rng : [0])) { const s = i * i + j * j + k * k; if (s * c <= kmax * kmax) set.add(s); }
  return [...set].sort((x, y) => x - y).map(s => Math.sqrt(s * c)); }
window.demoCompute = function (p) { const {r, a, ks, L, d} = p;
  const outer = r > 0 ? Math.sqrt(ks * ks + Math.sqrt(r / a)) : null;
  const inner = r > 0 ? Math.sqrt(Math.max(ks * ks - Math.sqrt(r / a), 0)) : null;
  const rc = rcL(L, d, a, ks);
  return {sup_sigma: r, outer, inner, halfwidth: r > 0 ? Math.sqrt(r / a) / (2 * ks) : null, rcL: rc, box_unstable: r > rc,
          regime: r < 0 ? "stable" : (r === 0 ? "critical" : "unstable")}; };
const lam = (k, r, a, ks) => r - a * (k * k - ks * ks) ** 2;
function render() {
  const g = id => +document.getElementById(id).value;
  const r = g("r"), a = g("a"), ks = g("ks"), L = g("L"), d = g("d"), R = window.demoCompute({r, a, ks, L, d});
  const st = document.getElementById("status");
  if (r < 0) { st.className = "status ok"; st.innerHTML = "r &lt; 0: &sigma;(L<sub>r</sub>) = (&minus;&infin;, r] and &Vert;e<sup>tL<sub>r</sub></sup>&Vert; = e<sup>rt</sup> &rarr; 0: uniform exponential decay (Theorem 1)."; }
  else if (r === 0) { st.className = "status warn"; st.innerHTML = "r = 0 = r<sub>c</sub>: every solution tends to 0, but &Vert;e<sup>tL<sub>0</sub></sup>&Vert; = 1 for all t: strongly but not uniformly stable (Theorem 1)."; }
  else { st.className = "status off"; st.innerHTML = "r &gt; 0: &sigma;(L<sub>r</sub>) = (&minus;&infin;, r] meets (0, &infin;) and &Vert;e<sup>tL<sub>r</sub></sup>&Vert; = e<sup>rt</sup>: linear spectral instability (Theorem 1), on the unstable set (8)."; }
  const bx = document.getElementById("box");
  bx.className = "status " + (R.box_unstable ? "off" : "ok");
  bx.innerHTML = `Torus T<sup>${d}</sup><sub>L</sub>: r<sub>c</sub>(L) = ${fmt(R.rcL, 5)}; ` + (R.box_unstable ? "r &gt; r<sub>c</sub>(L), so some admissible Fourier mode grows." :
                 "r &le; r<sub>c</sub>(L), so no admissible Fourier mode grows.") + " r<sub>c</sub>(L) &rarr; 0 as L &rarr; &infin; (Proposition 2).";
  document.getElementById("vals").innerHTML = [["sup &sigma;(L<sub>r</sub>) = r", r], ["outer radius &radic;(k<sub>&#8902;</sub>&sup2; + &radic;(r/a))", R.outer],
    ["inner radius (0 if r &ge; ak<sub>&#8902;</sub>&#8308;)", R.inner], ["near-onset half-width &radic;(r/a)/(2k<sub>&#8902;</sub>) (Remark 1, asymptotic)", R.halfwidth],
    ["r<sub>c</sub>(L), d = " + d, R.rcL]].map(x => `<tr><td>${x[0]}</td><td>${fmt(x[1], 5)}</td></tr>`).join("");
  const kmax = Math.max(1.8 * ks, R.outer ? 1.15 * R.outer : 0), ks_ = [], ys = [];
  for (let i = 0; i <= 600; i++) { const k = kmax * i / 600; ks_.push(k); ys.push(lam(k, r, a, ks)); }
  const ymin = Math.max(Math.min(...ys), r - 3 * a * ks ** 4 - 1), ymax = Math.max(r, 0) + 0.25 * (Math.max(r, 0) - ymin + 0.2);
  const P = new Plot(document.getElementById("p1"), {xmin: 0, xmax: kmax, ymin, ymax, xlabel: "|k|", ylabel: "\u03bb_r(k)"});
  if (r > 0) P.vband(R.inner, R.outer, "#D55E00", 0.18);
  P.hline(0, {color: "#111", dash: "none", width: 0.8}); P.vline(ks, {color: "#7f7f7f"});
  P.line(ks_, ys, {color: "#0072B2"});
  const nv = norms(L, d, kmax); if (nv.length <= 400) for (const k of nv) { const y = lam(k, r, a, ks); P.dot(k, y, {color: "#D55E00", fill: y > 0 ? "#D55E00" : "#fff", r: 3}); }
  P.label(ks, ymax, "k\u22c6", {dx: 4, dy: 14, color: "#555"});
  const Ls = [], rcs = []; for (let i = 0; i <= 260; i++) { const x = 1 + 39 * i / 260; Ls.push(x); rcs.push(rcL(x, d, a, ks)); }
  const Q = new Plot(document.getElementById("p2"), {h: 240, xmin: 1, xmax: 40, ymin: 0, ymax: Math.max(...rcs, r, 0.01) * 1.05, xlabel: "box side L", ylabel: "r_c(L)"});
  Q.line(Ls, rcs, {color: "#009E73"}); Q.hline(r, {color: "#D55E00"}); Q.vline(L, {color: "#111"}); Q.dot(L, R.rcL, {color: "#111"});
}
bindSliders(["r", "a", "ks", "L", "d"], render); render();
"""


def demo(records):
    from common.interactive import write_demo, evaluate
    from common.registry import MATH_REV
    path = HERE / "interactive" / "threshold-explorer.html"
    write_demo(path, title="Pattern-formation threshold: interactive stability explorer", aixiv=AIXIV,
               statement="Theorem 1, Proposition 1 (8)-(9), Remark 1, Proposition 2 (10)", body=DEMO_BODY, script=DEMO_SCRIPT,
               evidence="Closed-form linear spectral statements of the manuscript evaluated in the browser; the periodic threshold "
                        "is computed by exhaustive lattice search. Parameters are user-chosen and illustrative.",
               command=f"python visualizations/papers/{HERE.name}/make_figures.py", rev=MATH_REV)
    rec = records[0]
    rec.interactive = "interactive/threshold-explorer.html"
    rng = np.random.default_rng(20261259)
    calls = [dict(r=0.3, a=1.0, ks=1.0, L=9.0, d=1), dict(r=0.0, a=1.0, ks=1.0, L=9.0, d=2), dict(r=-0.2, a=1.0, ks=1.0, L=5.0, d=3)]
    while len(calls) < 30:
        calls.append(dict(r=float(rng.uniform(-1, 1.5)), a=float(rng.uniform(0.2, 3)), ks=float(rng.uniform(0.3, 2)),
                          L=float(rng.uniform(1, 40)), d=int(rng.integers(1, 4))))
    out, errors = evaluate(path, calls)
    rec.check("interactive page loads without script errors or network requests", not errors and len(out) == len(calls),
              "; ".join(errors)[:300])
    dev, ok = 0.0, True
    for c, o in zip(calls, out):
        rc = rc_L(c["L"], c["d"], a=c["a"], ks=c["ks"])
        dev = max(dev, abs(o["rcL"] - rc) / max(1.0, rc))
        ok &= (o["box_unstable"] == (c["r"] > rc))
        if c["r"] > 0:
            outer = np.sqrt(c["ks"] ** 2 + np.sqrt(c["r"] / c["a"]))
            inner = np.sqrt(max(c["ks"] ** 2 - np.sqrt(c["r"] / c["a"]), 0))
            dev = max(dev, abs(o["outer"] - outer), abs(o["inner"] - inner))
            kk = np.linspace(0, 2 * outer, 20001)
            un = kk[lam(kk, c["r"], a=c["a"], ks=c["ks"]) > 0]
            ok &= abs(un.min() - inner) < 3e-4 * outer and abs(un.max() - outer) < 3e-4 * outer
        else:
            ok &= o["outer"] is None
    rec.check("interactive page reproduces r_c(L) (d = 1, 2, 3), annulus radii and box instability of the Python build (30 parameter sets)",
              ok and dev < 1e-9, f"max deviation {dev:.1e}")


NOTES = dict(
    contribution=(
        "For $L_r=rI-a(\\Delta+k_\\star^2)^2$ on $L^2(\\mathbb R^d)$ ($a,k_\\star>0$): $\\sigma(L_r)=(-\\infty,r]$ and "
        "$\\|e^{tL_r}\\|=e^{rt}$, so the critical centered parameter is exactly $r_c=0$; at $r=0$ solutions decay "
        "strongly but not uniformly; for $r>0$ there are exponentially growing data. The unstable set is the "
        "annulus (8)-(9), collapsing onto $|k|=k_\\star$ as $r\\downarrow0$; on the torus the threshold is "
        "$r_c(L)\\ge0$ with $r_c(L)\\to0$; and the uncentered threshold is $r_{0,c}=-\\alpha^2/(4b)$."),
    assumptions=[
        "$d\\ge1$, $a>0$, $k_\\star>0$, $r\\in\\mathbb R$, domain $H^4(\\mathbb R^d)$; unitary Fourier transform.",
        "Proposition 2: flat torus $\\mathbb T^d_L$, lattice $2\\pi\\mathbb Z^d/L$. Proposition 3: $\\alpha,b>0$.",
        "Figures use $a=1$, $k_\\star=1$ (F1-F3a) and $\\alpha=2$, $b=1$ (F3b); F2 uses illustrative Gaussian spectral data in $d=1$.",
    ],
    scope=[
        "Linear instability only: no nonlinear saturation, pattern existence or uniqueness, orbital stability, or localised bound states (Section 5).",
        "The $t^{-1/4}$ reference in F2(a) describes the chosen data, not a general decay rate.",
    ],
)


def build():
    records = []
    fig1(records)
    fig2(records)
    fig3(records)
    demo(records)
    write_records(HERE, AIXIV, records)
    render(HERE, AIXIV, records, NOTES)
    return records


if __name__ == "__main__":
    for r in build():
        print(r.figure_id, r.status, [(c.name, c.passed, c.detail) for c in r.checks])
