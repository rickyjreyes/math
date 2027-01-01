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
    write_records(HERE, AIXIV, records)
    render(HERE, AIXIV, records, NOTES)
    return records


if __name__ == "__main__":
    for r in build():
        print(r.figure_id, r.status, [(c.name, c.passed, c.detail) for c in r.checks])
