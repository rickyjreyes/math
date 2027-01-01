"""Figures for aiXiv:2612.13862 (v1).

Quadratic higher-derivative dispersion relation Kz² − (1 + aq)z + m² + q + (K+G+T)q² = 0,
q = |k|², z = ω², a = 2K + G.  Under (3) and the finite-scale condition (4), the lower branch
z₋ is strictly convex in q on the real-pole interval [0, q_coll], attains its unique minimum at
the explicit q* > 0 of (7) with value z_min of (14), and both roots are positive there
(Theorem 1, Corollary 1); (4) is also necessary (Corollary 2).  Remark 1 (signed k axis) and
Remark 2 (non-real roots beyond q_coll) are shown.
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

AIXIV = "2612.13862"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
EX = dict(K=1.0, T=1.0, G=1.5, m2=0.24)   # illustrative parameters satisfying (3)-(4)


def derived(K, T, G, m2):
    a = 2 * K + G
    B = 4 * K * T - G**2
    s = np.sqrt(1 - 4 * K * m2)
    qcoll = (G + np.sqrt(G**2 + B * s**2)) / B
    qstar = (G - a * np.sqrt((G**2 + B * s**2) / (a**2 + B))) / B
    zmin = (B + a * G - np.sqrt((a**2 + B) * (G**2 + B * s**2))) / (2 * K * B)
    return dict(a=a, B=B, s=s, qcoll=qcoll, qstar=qstar, zmin=zmin)


def branches(q, K, T, G, m2):
    a = 2 * K + G
    B = 4 * K * T - G**2
    s = np.sqrt(1 - 4 * K * m2)
    d = s**2 + 2 * G * q - B * q**2
    sq = np.sqrt(d.astype(complex))
    return (1 + a * q + sq) / (2 * K), (1 + a * q - sq) / (2 * K), d


def fig1(records):
    K, T, G, m2 = EX["K"], EX["T"], EX["G"], EX["m2"]
    D = derived(**EX)
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-branches-and-minimum",
        title="Squared-frequency branches, the real-pole interval and the positive-wavenumber minimum",
        statement="Theorem 1 (5)-(8); Corollary 1 (14); Remarks 1-2",
        evidence=["analytical", "illustrative"],
        parameters=dict(**EX, **{k: float(v) for k, v in D.items()}),
        caption=(
            r"Illustrative parameters $K=T=1$, $G=1.5$, $m^2=0.24$, which satisfy (3) ($4Km^2=0.96$, "
            r"$B=4KT-G^2=1.75>0$) and (4) ($G(1-s)/(2K)=0.6>s=0.2$). (a) Branches $z_\pm(q)$ of (5): real on "
            r"$0\le q\le q_{\rm coll}$ (6), where they collide; for $q>q_{\rm coll}$ the roots are non-real "
            r"(shaded; real parts dotted), the regime Remark 2 warns about. $z_-$ is strictly convex on the "
            r"interval (8) with its unique minimum at $q_*$ of (7), strictly between $0$ and $G/B$, with value "
            r"$z_{\min}$ of (14); both roots are positive throughout (13). (b) $\omega_-=\sqrt{z_-}$ on the signed "
            r"axis $k$: minima at $\pm k_*=\pm\sqrt{q_*}$, and $k=0$ is a stationary point but not the minimiser "
            r"(Remark 1). The theorem identifies a frequency minimum only; it does not remove ghost or "
            r"high-wavenumber instabilities (Remark 2)."))
    fig, axs = plt.subplots(1, 2, figsize=(DOUBLE, 2.55), gridspec_kw=dict(width_ratios=[1.2, 1]))
    ax = axs[0]
    qc = D["qcoll"]
    q = np.linspace(0, 1.35 * qc, 2001)
    zp, zm, d = branches(q, K, T, G, m2)
    real = d >= 0
    ax.plot(q[real], zp[real].real, color=OI["blue"], lw=1.2, label=r"$z_+(q)$")
    ax.plot(q[real], zm[real].real, color=OI["vermillion"], lw=1.2, label=r"$z_-(q)$")
    ax.plot(q[~real], zp[~real].real, color=OI["grey"], lw=0.9, ls=":", label=r"$\mathrm{Re}\,z_\pm$, $q>q_{\rm coll}$")
    ax.axvspan(qc, q[-1], color=OI["lightgrey"], alpha=0.5, lw=0)
    ax.axvline(qc, color=OI["black"], lw=0.6, ls="--")
    ax.axvline(G / D["B"], color=OI["grey"], lw=0.5, ls=":")
    ax.plot([D["qstar"]], [D["zmin"]], "o", ms=4, color=OI["black"], zorder=5)
    ax.annotate(r"$(q_*,z_{\min})$", (D["qstar"], D["zmin"]), xytext=(D["qstar"] + 0.15, D["zmin"] + 0.55), fontsize=7,
                arrowprops=dict(arrowstyle="-", lw=0.5))
    ax.text(qc + 0.02, 0.15, r"$q_{\rm coll}$", fontsize=7)
    ax.text(G / D["B"] + 0.02, 3.6, r"$G/B$", fontsize=6.8, color=OI["grey"])
    ax.text(qc + 0.09, 3.0, "non-real\nroots", fontsize=6.5, color=OI["grey"])
    ax.set_xlabel(r"$q=|k|^2$")
    ax.set_ylabel(r"$z=\omega^2$")
    ax.set_xlim(0, q[-1])
    ax.set_ylim(0, 4.2)
    ax.legend(loc="upper left", fontsize=6.3)
    panel_label(ax, "a")
    ax = axs[1]
    kmax = np.sqrt(qc)
    k = np.linspace(-kmax, kmax, 2001)
    _, zk, _ = branches(k**2, K, T, G, m2)
    ax.plot(k, np.sqrt(zk.real), color=OI["vermillion"], lw=1.2)
    ks = np.sqrt(D["qstar"])
    for sgn in (-1, 1):
        ax.plot([sgn * ks], [np.sqrt(D["zmin"])], "o", ms=3.5, color=OI["black"])
    ax.plot([0], [np.sqrt(zk.real[len(k) // 2])], "s", ms=3, mfc="white", mec=OI["black"])
    ax.text(0, np.sqrt(zk.real[len(k) // 2]) + 0.012, "stationary,\nnot minimal", ha="center", va="bottom", fontsize=6.2)
    ax.text(ks, np.sqrt(D["zmin"]) - 0.02, r"$k_*$", ha="center", va="top", fontsize=7)
    ax.text(-ks, np.sqrt(D["zmin"]) - 0.02, r"$-k_*$", ha="center", va="top", fontsize=7)
    ax.set_xlabel(r"signed wavenumber $k$")
    ax.set_ylabel(r"$\omega_-(k)=\sqrt{z_-(k^2)}$")
    ax.set_xlim(-kmax, kmax)
    panel_label(ax, "b")
    fig.tight_layout(w_pad=1.6)
    # checks
    qq = np.linspace(0, qc, 2_000_001)
    _, zz, dd = branches(qq, K, T, G, m2)
    zz = zz.real
    qnum = qq[np.argmin(zz)]
    rec.check("q* of (7) equals brute-force argmin of z₋ on [0, q_coll]", abs(qnum - D["qstar"]) < 2 * qc / 2e6,
              f"q* = {D['qstar']:.8f}, numeric {qnum:.8f}")
    rec.check("z_min of (14) equals min z₋", abs(zz.min() - D["zmin"]) < 1e-10, f"z_min = {D['zmin']:.10f}")
    rec.check("0 < q* < G/B < q_coll (7)", 0 < D["qstar"] < G / D["B"] < qc)
    h = 1e-4
    qi = np.linspace(0.05, qc - 0.05, 40)
    f = lambda x: branches(x, K, T, G, m2)[1].real  # noqa: E731
    fd = (f(qi + h) - 2 * f(qi) + f(qi - h)) / h**2
    ex = (D["B"] * D["s"] ** 2 + G**2) / (2 * K * (D["s"] ** 2 + 2 * G * qi - D["B"] * qi**2) ** 1.5)
    rec.check("z₋'' matches (8) (finite differences)", float(np.max(np.abs(fd - ex) / ex)) < 1e-5,
              f"max rel err {np.max(np.abs(fd - ex) / ex):.1e}")
    zp2, zm2, _ = branches(qq, K, T, G, m2)
    rec.check("both roots strictly positive on [0, q_coll] (13)", float(zm2.real.min()) > 0, f"min z₋ = {zm2.real.min():.4f}")
    vieta = np.max(np.abs(zp2 * zm2 - (m2 + qq + (K + G + T) * qq**2) / K))
    rec.check("Vieta product identity (13)", vieta < 1e-9, f"max dev {vieta:.1e}")
    evidence_tag(fig, "Evidence: analytical formulas evaluated for illustrative parameters; brute-force cross-check.")
    save(fig, OUT, rec.stem)
    records.append(rec)


def fig2(records):
    K, T = 1.0, 1.0
    Gs = np.linspace(-1.98, 1.98, 199)
    Ms = np.linspace(0.005, 0.995, 199)         # values of 4Km²
    crit = np.zeros((len(Ms), len(Gs)))
    qfrac = np.full((len(Ms), len(Gs)), np.nan)
    agree, tested, qerr = 0, 0, 0.0
    for i, x in enumerate(Ms):
        m2 = x / (4 * K)
        s = np.sqrt(1 - x)
        for j, G in enumerate(Gs):
            cond = G * (1 - s) / (2 * K) > s
            crit[i, j] = cond
            D = derived(K, T, G, m2)
            q = np.linspace(0, D["qcoll"], 4001)
            zm = branches(q, K, T, G, m2)[1].real
            inum = int(np.argmin(zm))
            # refine the grid argmin (z₋ is strictly convex, so the bracket contains the minimiser)
            lo, hi = q[max(inum - 1, 0)], q[min(inum + 1, len(q) - 1)]
            res = minimize_scalar(lambda x: branches(np.array([x]), K, T, G, m2)[1].real[0],
                                  bounds=(lo, hi), method="bounded", options=dict(xatol=1e-14))
            qn = res.x if res.fun < zm[0] else 0.0
            if abs(G * (1 - s) / (2 * K) - s) > 2e-3:          # skip the boundary band
                tested += 1
                agree += int((qn > 1e-10) == cond)
            if cond:
                qfrac[i, j] = D["qstar"] / D["qcoll"]
                qerr = max(qerr, abs(qn - D["qstar"]) / D["qcoll"])
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-criterion-phase-diagram",
        title="Sharp criterion for an interior minimum: formula versus brute-force minimisation",
        statement="Corollary 2 (criterion (4) is necessary and sufficient under (3)); q* of (7)",
        evidence=["analytical", "finite-check"],
        parameters=dict(K=K, T=T, G_range=[-1.98, 1.98], fourKm2_range=[0.005, 0.995], grid="199 x 199",
                        q_samples=4001),
        caption=(
            r"Parameter plane $(G,4Km^2)$ for $K=T=1$ within the baseline region (3) ($|G|<2\sqrt{KT}$, "
            r"$0<4Km^2<1$). Colour: $q_*/q_{\rm coll}$ from (7) where the finite-scale condition (4) holds; "
            r"white: (4) fails and the minimum of $z_-$ is at $q=0$ (Corollary 2). The black curve is the "
            r"boundary $G(1-s)=2Ks$, $s=\sqrt{1-4Km^2}$. Brute-force minimisation of $z_-$ on 4001 points of "
            r"$[0,q_{\rm coll}]$, refined by bounded scalar minimisation, at each of the $199^2$ grid points "
            r"reproduces the classification everywhere outside a thin band around the boundary, and the "
            r"minimiser agrees with (7). The example of Figure F1 is marked."))
    fig, ax = plt.subplots(figsize=(DOUBLE * 0.6, 2.9))
    im = ax.pcolormesh(Gs, Ms, qfrac, cmap="cividis", vmin=0, vmax=float(np.ceil(np.nanmax(qfrac) * 100) / 100), shading="auto", rasterized=True)
    sg = np.linspace(0.0005, 0.9995, 400)
    Gb = 2 * K * np.sqrt(1 - sg) / (1 - np.sqrt(1 - sg))
    ok = Gb < 2
    ax.plot(Gb[ok], sg[ok], color=OI["black"], lw=1.0)
    ax.plot([EX["G"]], [4 * EX["K"] * EX["m2"]], "*", ms=7, color=OI["vermillion"], mec="white", mew=0.4)
    ax.text(-1.8, 0.5, "minimum at $q=0$\n(4) fails", fontsize=7)
    ax.set_xlabel(r"$G$")
    ax.set_ylabel(r"$4Km^2$")
    ax.set_xlim(-2, 2)
    ax.set_ylim(0, 1)
    cb = fig.colorbar(im, ax=ax, fraction=0.05, pad=0.03)
    cb.set_label(r"$q_*/q_{\rm coll}$ where (4) holds")
    cb.ax.tick_params(labelsize=6.5)
    fig.tight_layout()
    rec.check("brute-force classification agrees with (4) off the boundary band", agree == tested,
              f"{agree}/{tested} grid points")
    rec.check("numerical minimiser agrees with q* of (7)", qerr < 1e-6,
              f"max |Δq|/q_coll = {qerr:.1e}")
    rec.check("(4) implies G > 0 on the grid", bool(np.all(Gs[np.any(crit > 0, axis=0)] > 0)))
    evidence_tag(fig, "Evidence: analytical criterion; exhaustive numerical minimisation on a 199 x 199 grid (K = T = 1).")
    save(fig, OUT, rec.stem)
    records.append(rec)


DEMO_BODY = r"""
<div class="grid">
<section class="controls">
<label>K <output id="K_v"></output></label><input id="K" type="range" min="0.2" max="3" step="0.01" value="1">
<label>T <output id="T_v"></output></label><input id="T" type="range" min="0.2" max="3" step="0.01" value="1">
<label>G <output id="G_v"></output></label><input id="G" type="range" min="-3" max="3" step="0.01" value="1.5">
<label>4Km&sup2; <output id="M_v"></output></label><input id="M" type="range" min="0.01" max="0.99" step="0.005" value="0.96" data-dec="3">
<div id="status" class="status"></div>
<table class="vals" id="vals"></table>
<p class="note">Formulas: a = 2K + G, B = 4KT &minus; G&sup2;, s = &radic;(1 &minus; 4Km&sup2;); branches (5)
z<sub>&plusmn;</sub>(q) = [1 + aq &plusmn; &radic;(s&sup2; + 2Gq &minus; Bq&sup2;)]/(2K); q<sub>coll</sub> (6), q<sub>*</sub> (7), z<sub>min</sub> (14).
&ldquo;Numerical minimum&rdquo; is an independent grid search of z<sub>&minus;</sub> on [0, q<sub>coll</sub>].</p>
</section>
<section class="plots">
<svg id="p1"></svg>
<svg id="p2"></svg>
<p class="note">Top: branches z<sub>&plusmn;</sub>(q) (solid where real); grey band: q &gt; q<sub>coll</sub>, where the roots are non-real and the
manuscript makes no frequency claim (Remark 2). Bottom: &omega;<sub>&minus;</sub> = &radic;z<sub>&minus;</sub> on the signed wavenumber axis (Remark 1).
The theorem concerns the location of a frequency minimum only; it does not address ghosts, Hamiltonian boundedness or nonlinear stability.</p>
</section>
</div>
"""

DEMO_SCRIPT = r"""
function derived(K, T, G, m2) {
  const a = 2 * K + G, B = 4 * K * T - G * G, s2 = 1 - 4 * K * m2, s = Math.sqrt(Math.max(s2, 0));
  const reasons = [];
  if (!(K > 0)) reasons.push("K > 0"); if (!(T > 0)) reasons.push("T > 0");
  if (!(4 * K * m2 > 0 && 4 * K * m2 < 1)) reasons.push("0 < 4Km\u00b2 < 1"); if (!(B > 0)) reasons.push("B = 4KT \u2212 G\u00b2 > 0");
  const cond3 = reasons.length === 0, cond4 = G * (1 - s) / (2 * K) > s;
  const qcoll = (G + Math.sqrt(G * G + B * s2)) / B;
  const qstar = (G - a * Math.sqrt((G * G + B * s2) / (a * a + B))) / B;
  const zmin = (B + a * G - Math.sqrt((a * a + B) * (G * G + B * s2))) / (2 * K * B);
  return {a, B, s, qcoll, qstar, zmin, cond3, cond4, reasons};
}
function branch(q, K, G, a, B, s, sign) { const d = s * s + 2 * G * q - B * q * q;
  return d < 0 ? NaN : (1 + a * q + sign * Math.sqrt(d)) / (2 * K); }
function numericMin(K, G, D) { // grid search + golden-section refinement of z_- on [0, q_coll]
  const N = 20000, f = q => branch(q, K, G, D.a, D.B, D.s, -1); let bi = 0, bv = Infinity;
  for (let i = 0; i <= N; i++) { const v = f(D.qcoll * i / N); if (v < bv) { bv = v; bi = i; } }
  let lo = D.qcoll * Math.max(bi - 1, 0) / N, hi = D.qcoll * Math.min(bi + 1, N) / N; const g = (Math.sqrt(5) - 1) / 2;
  for (let k = 0; k < 80; k++) { const x1 = hi - g * (hi - lo), x2 = lo + g * (hi - lo); if (f(x1) < f(x2)) hi = x2; else lo = x1; }
  const q = (lo + hi) / 2; return {q, z: f(q)}; }
window.demoCompute = function (p) { const D = derived(p.K, p.T, p.G, p.m2);
  const out = Object.assign({}, D); if (D.cond3) { const n = numericMin(p.K, p.G, D); out.qnum = n.q; out.znum = n.z; } return out; };
function render() {
  const K = +document.getElementById("K").value, T = +document.getElementById("T").value, G = +document.getElementById("G").value;
  const M = +document.getElementById("M").value, m2 = M / (4 * K);
  const R = window.demoCompute({K, T, G, m2}), st = document.getElementById("status");
  const rows = [["a = 2K + G", R.a], ["B = 4KT \u2212 G\u00b2", R.B], ["s", R.s], ["m\u00b2", m2]];
  if (R.cond3 && R.cond4) {
    st.className = "status ok";
    st.innerHTML = "Hypotheses (3) and (4) hold. Theorem 1: z<sub>&minus;</sub> is strictly convex on [0, q<sub>coll</sub>] with its unique minimum at q<sub>*</sub> &gt; 0 (7), value z<sub>min</sub> (14); both roots positive (13).";
  } else if (R.cond3) {
    st.className = "status warn";
    st.innerHTML = "(3) holds but (4) fails. Corollary 2: the minimum of z<sub>&minus;</sub> on [0, q<sub>coll</sub>] is not at a positive wavenumber (it is at q = 0).";
  } else {
    st.className = "status off";
    st.innerHTML = "Outside the baseline hypotheses (3) (" + R.reasons.join(", ") + " fails). The manuscript makes no claim here; the curves below are shown for orientation only.";
  }
  if (R.cond3) rows.push(["q<sub>coll</sub> (6)", R.qcoll], ["q<sub>*</sub> (7)" + (R.cond4 ? "" : " [not in (0, q<sub>coll</sub>)]"), R.qstar],
                         ["z<sub>min</sub> (14)" + (R.cond4 ? "" : " [n/a]"), R.cond4 ? R.zmin : NaN],
                         ["numerical argmin of z<sub>&minus;</sub>", R.qnum], ["numerical min of z<sub>&minus;</sub>", R.znum]);
  document.getElementById("vals").innerHTML = rows.map(r => `<tr><td>${r[0]}</td><td>${fmt(r[1], 6)}</td></tr>`).join("");
  const qmax = R.cond3 ? 1.35 * R.qcoll : 3, qs = [], zp = [], zm = [];
  for (let i = 0; i <= 800; i++) { const q = qmax * i / 800; qs.push(q); zp.push(branch(q, K, G, R.a, R.B, R.s, 1)); zm.push(branch(q, K, G, R.a, R.B, R.s, -1)); }
  const fin = zp.concat(zm).filter(isFinite), ymax = Math.max(0.5, Math.min(Math.max(...fin), 1.2 * Math.max(...zm.filter(isFinite)) + 1));
  const P = new Plot(document.getElementById("p1"), {xmin: 0, xmax: qmax, ymin: 0, ymax: ymax * 1.05, xlabel: "q = |k|\u00b2", ylabel: "z = \u03c9\u00b2"});
  if (R.cond3) { P.vband(R.qcoll, qmax, "#bbbbbb", 0.35); P.vline(R.qcoll, {color: "#111"}); }
  P.line(qs, zp, {color: "#0072B2"}); P.line(qs, zm, {color: "#D55E00"});
  if (R.cond3 && R.cond4) P.dot(R.qstar, R.zmin, {color: "#111"});
  if (R.cond3) P.dot(R.qnum, R.znum, {color: "#009E73", fill: "none", r: 7});
  P.legend([{label: "z\u208a(q)", color: "#0072B2"}, {label: "z\u208b(q)", color: "#D55E00"}, {label: "(q*, z_min) from (7), (14)", color: "#111"},
            {label: "numerical minimum (ring)", color: "#009E73"}]);
  const kmax = Math.sqrt(R.cond3 ? R.qcoll : 3), ks = [], om = [];
  for (let i = 0; i <= 800; i++) { const k = -kmax + 2 * kmax * i / 800; ks.push(k); om.push(Math.sqrt(branch(k * k, K, G, R.a, R.B, R.s, -1))); }
  const of = om.filter(isFinite), lo = Math.min(...of), hi = Math.max(...of), pad = 0.08 * (hi - lo || 1);
  const Q = new Plot(document.getElementById("p2"), {h: 240, xmin: -kmax, xmax: kmax, ymin: lo - pad, ymax: hi + pad, xlabel: "signed wavenumber k", ylabel: "\u03c9\u208b(k)"});
  Q.line(ks, om, {color: "#D55E00"});
  if (R.cond3 && R.cond4) { Q.dot(Math.sqrt(R.qstar), Math.sqrt(R.zmin)); Q.dot(-Math.sqrt(R.qstar), Math.sqrt(R.zmin)); }
}
bindSliders(["K", "T", "G", "M"], render); render();
"""


def demo(records):
    from common.interactive import write_demo, evaluate
    from common.registry import MATH_REV
    path = HERE / "interactive" / "dispersion-explorer.html"
    write_demo(path, title="Positive-wavenumber minimum: interactive dispersion explorer", aixiv=AIXIV,
               statement="Theorem 1, Corollaries 1-2, Remarks 1-2", body=DEMO_BODY, script=DEMO_SCRIPT,
               evidence="Analytical formulas (5)-(8), (14) of the manuscript evaluated in the browser, with an independent "
                        "numerical minimisation for comparison. Parameter values are user-chosen and illustrative.",
               command=f"python visualizations/papers/{HERE.name}/make_figures.py", rev=MATH_REV)
    rec = records[0]
    rec.interactive = "interactive/dispersion-explorer.html"
    rng = np.random.default_rng(20261862)
    calls = [dict(EX)]
    while len(calls) < 40:
        K, T = rng.uniform(0.2, 3, 2)
        G = rng.uniform(-2, 2) * np.sqrt(K * T)
        m2 = rng.uniform(0.01, 0.99) / (4 * K)
        calls.append(dict(K=float(K), T=float(T), G=float(G), m2=float(m2)))
    out, errors = evaluate(path, calls)
    rec.check("interactive page loads without script errors or network requests", not errors and len(out) == len(calls),
              "; ".join(errors)[:300])
    dev, cls = 0.0, True
    for c, o in zip(calls, out):
        D = derived(**c)
        s = D["s"]
        cond4 = c["G"] * (1 - s) / (2 * c["K"]) > s
        cls &= (o["cond3"] is True) and (o["cond4"] == bool(cond4))
        for k in ("qcoll", "qstar", "zmin"):
            dev = max(dev, abs(o[k] - D[k]) / max(1.0, abs(D[k])))
        if cond4:
            dev = max(dev, abs(o["qnum"] - D["qstar"]) / max(1.0, D["qcoll"]), abs(o["znum"] - D["zmin"]))
    rec.check("interactive page reproduces q_coll, q*, z_min and the (3)/(4) classification of the Python build (40 parameter sets)",
              cls and dev < 1e-6, f"max deviation {dev:.1e}")


NOTES = dict(
    contribution=(
        "For the quadratic dispersion relation $Kz^2-(1+aq)z+m^2+q+(K+G+T)q^2=0$ ($q=|k|^2$, $z=\\omega^2$, "
        "$a=2K+G$), an exact criterion (4) under the baseline hypotheses (3) for the lower real branch to attain "
        "its unique minimum at nonzero wavenumber: strict convexity in $q$ on the real-pole interval, the "
        "explicit minimiser $q_*$ (7) and minimum $z_{\\min}$ (14), positivity of both roots, and necessity of (4)."),
    assumptions=[
        "(3): $K>0$, $T>0$, $0<4Km^2<1$, $B=4KT-G^2>0$; (4): $G(1-s)/(2K)>s$, $s=\\sqrt{1-4Km^2}$.",
        "Figures: $K=T=1$, $G=1.5$, $m^2=0.24$ (F1, illustrative); $K=T=1$ parameter plane (F2).",
    ],
    scope=[
        "An oscillatory-frequency minimum does not eliminate higher-derivative ghosts, establish a healthy Hamiltonian, or prove nonlinear stability; beyond $q_{\\rm coll}$ the roots are non-real (Remark 2).",
        "The selected scale depends on $K,T,G,m^2$ and is not calibrated by the algebra alone.",
    ],
)


def build():
    records = []
    fig1(records)
    fig2(records)
    demo(records)
    write_records(HERE, AIXIV, records)
    render(HERE, AIXIV, records, NOTES)
    return records


if __name__ == "__main__":
    for r in build():
        print(r.figure_id, r.status, [(c.name, c.passed, c.detail) for c in r.checks])
