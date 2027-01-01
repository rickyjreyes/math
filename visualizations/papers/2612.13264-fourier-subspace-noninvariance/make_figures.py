"""Figures for aiXiv:2612.13264 (v1).

Fourth-order cubic-quintic Schrödinger flow i∂_t u = (Δ + κ²)²u − β|u|²u + γ|u|⁴u on
T^d = (R/2πZ)^d (κ > 0, β ∈ R, γ ≠ 0): no finite Fourier coordinate subspace with |S| ≥ 2 is
invariant (Theorem 1); every trigonometric polynomial with ≥ 2 modes leaks instantly into the
mode r = 3p − 2q selected by a generic linear functional (Theorem 2); classification
|S| ≤ 1 (Corollary 3); fifth-harmonic generation from cos x (Proposition 4); unprojected versus
Galerkin evolution (Remark 5).
"""
import sys
from pathlib import Path
from itertools import product

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import common.boot  # noqa: F401,E402

import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from scipy.spatial import ConvexHull  # noqa: E402

from common.style import OI, DOUBLE, FigureRecord, save, panel_label, evidence_tag, write_records  # noqa: E402
from common.readme import render  # noqa: E402
from common.spectral import etdrk4  # noqa: E402

AIXIV = "2612.13264"
HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"

T_SUPPORT = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (1, 2)]
ELL = np.array([1.0, 0.37])          # generic functional: distinct values on T


def conv_terms(T, coeffs, n_plus, n_minus, target):
    """All tuples (n_1..n_plus, m_1..m_minus) in T with Σn − Σm = target, and the exact sum of
    c_{n1}…c_{n_plus} conj(c_{m1})…conj(c_{m_minus})."""
    terms, total = [], 0j
    for ns in product(range(len(T)), repeat=n_plus):
        s = np.sum([T[i] for i in ns], axis=0)
        for ms in product(range(len(T)), repeat=n_minus):
            v = s - (np.sum([T[j] for j in ms], axis=0) if n_minus else 0)
            if tuple(v) == tuple(target):
                terms.append((ns, ms))
                total += np.prod([coeffs[i] for i in ns]) * np.prod([np.conj(coeffs[j]) for j in ms])
    return terms, total


def support(T, n_plus, n_minus):
    pts = set()
    for ns in product(T, repeat=n_plus):
        s = np.sum(ns, axis=0)
        for ms in product(T, repeat=n_minus):
            pts.add(tuple(s - np.sum(ms, axis=0)))
    return pts


def fig1(records):
    T = [np.array(t) for t in T_SUPPORT]
    vals = [float(ELL @ t) for t in T]
    p = T[int(np.argmax(vals))]
    q = T[int(np.argmin(vals))]
    r = 3 * p - 2 * q
    cub = support(T, 2, 1)
    qui = support(T, 3, 2)
    rng = np.random.default_rng(20270104)
    coeffs = rng.standard_normal(len(T)) + 1j * rng.standard_normal(len(T))
    terms5, tot5 = conv_terms(T, coeffs, 3, 2, r)
    terms3, tot3 = conv_terms(T, coeffs, 2, 1, r)
    ip, iq = int(np.argmax(vals)), int(np.argmin(vals))
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F1", stem="fig1-extremal-quintic-mode",
        title="Lattice geometry of the extremal quintic interaction",
        statement="Theorem 2 (10)-(12), with Theorem 1's choice r = 3p − 2q",
        evidence=["analytical", "finite-check"],
        parameters=dict(d=2, T=T_SUPPORT, ell=ELL.tolist(), p=p.tolist(), q=q.tolist(), r=r.tolist(),
                        coefficient_seed=20270104),
        caption=(
            r"Theorem 2 for the example support $T=\{(0,0),(1,0),(0,1),(1,1),(2,1),(1,2)\}\subset\mathbb Z^2$ "
            r"(filled blue; convex hull shaded) and the linear functional $\ell(v)=v_1+0.37\,v_2$, which "
            r"takes distinct values on $T$ (level lines dotted). Its maximiser $p=(%d,%d)$ and minimiser "
            r"$q=(%d,%d)$ give $r=3p-2q=(%d,%d)\notin T$. Grey crosses: the Fourier support of the cubic "
            r"term $u_0^2\bar u_0$, where $\ell\le2\ell(p)-\ell(q)<\ell(r)$; open circles: the support of "
            r"the quintic term $u_0^3\bar u_0^2$. The point $r$ is the unique maximiser of $\ell$ on the "
            r"quintic support, so the convolution (10) at $r$ has exactly one term, $c_p^3\bar c_q^{\,2}$ "
            r"(11). All supports and the term count are computed by exhaustive enumeration; with random "
            r"nonzero coefficients the exact sum at $r$ equals $c_p^3\bar c_q^{\,2}$ and the cubic "
            r"coefficient at $r$ is zero.") % (*p, *q, *r))
    fig, ax = plt.subplots(figsize=(DOUBLE * 0.62, 3.4))
    Tarr = np.array(T)
    hull = ConvexHull(Tarr)
    poly = Tarr[hull.vertices]
    ax.fill(poly[:, 0], poly[:, 1], color=OI["sky"], alpha=0.25, lw=0)
    qa = np.array(sorted(qui))
    ca = np.array(sorted(cub))
    xs = np.linspace(qa[:, 0].min() - 1, qa[:, 0].max() + 1, 10)
    for lv in np.arange(np.floor(min(ELL @ v for v in qa)), np.ceil(max(ELL @ v for v in qa)) + 1, 1.0):
        ax.plot(xs, (lv - ELL[0] * xs) / ELL[1], color=OI["lightgrey"], lw=0.5, ls=":", zorder=0)
    ax.scatter(qa[:, 0], qa[:, 1], s=16, facecolor="white", edgecolor=OI["grey"], lw=0.6, zorder=2,
               label=r"support of $u_0^3\bar u_0^2$")
    ax.scatter(ca[:, 0], ca[:, 1], s=14, marker="x", color=OI["black"], lw=0.7, zorder=3,
               label=r"support of $u_0^2\bar u_0$")
    ax.scatter(Tarr[:, 0], Tarr[:, 1], s=26, color=OI["blue"], zorder=4, label=r"$T$")
    for pt, lab, off in ((p, r"$p$", (0.18, 0.12)), (q, r"$q$", (-0.42, -0.35)), (r, r"$r=3p-2q$", (-2.3, 0.3))):
        ax.annotate(lab, pt, xytext=(pt[0] + off[0], pt[1] + off[1]), fontsize=7.5)
    ax.scatter([r[0]], [r[1]], s=40, color=OI["vermillion"], zorder=5, marker="D")
    ax.set_aspect("equal")
    ax.set_xlim(qa[:, 0].min() - 0.8, qa[:, 0].max() + 0.8)
    ax.set_ylim(qa[:, 1].min() - 0.8, qa[:, 1].max() + 0.8)
    ax.set_xlabel(r"$n_1$")
    ax.set_ylabel(r"$n_2$")
    ax.legend(loc="lower right", fontsize=6.3, framealpha=0.95)
    fig.tight_layout()
    rec.check("ℓ takes distinct values on T", len(set(np.round(vals, 12))) == len(T))
    rec.check("r ∉ T", tuple(r) not in {tuple(t) for t in T}, f"r = {tuple(r)}")
    rec.check("r is the unique ℓ-maximiser on the quintic support",
              max(ELL @ np.array(v) for v in qui if tuple(v) != tuple(r)) < ELL @ r)
    rec.check("exactly one quintic tuple hits r, and the sum equals c_p³ conj(c_q)²",
              len(terms5) == 1 and abs(tot5 - coeffs[ip] ** 3 * np.conj(coeffs[iq]) ** 2) < 1e-12,
              f"{len(terms5)} tuple(s)")
    rec.check("cubic coefficient at r vanishes (r ∉ cubic support)", len(terms3) == 0 and tuple(r) not in cub)
    rec.check("max ℓ on cubic support = 2ℓ(p) − ℓ(q) < ℓ(r)",
              abs(max(ELL @ np.array(v) for v in cub) - (2 * ELL @ p - ELL @ q)) < 1e-12 and 2 * ELL @ p - ELL @ q < ELL @ r)
    evidence_tag(fig, "Evidence: exhaustive finite enumeration of convolution supports for one example support T.")
    save(fig, OUT, rec.stem)
    records.append(rec)


KAPPA, BETA, GAMMA = 1.0, 1.0, 1.0


def solver(N, galerkin=None):
    k = np.fft.fftfreq(N, 1 / N)
    Lsym = -1j * (KAPPA**2 - k**2) ** 2                     # u_t = -i L u + i(β|u|²u − γ|u|⁴u)

    def nonlin(c):
        u = np.fft.ifft(c) * N
        out = np.fft.fft(1j * (BETA * np.abs(u) ** 2 * u - GAMMA * np.abs(u) ** 4 * u)) / N
        if galerkin is not None:
            out = out * galerkin
        return out
    return k, Lsym, nonlin


def fig2(records):
    N = 64
    x = np.linspace(0, 2 * np.pi, N, endpoint=False)
    rec = FigureRecord(
        figure_id=f"{AIXIV}-F2", stem="fig2-fifth-harmonic-and-galerkin",
        title="Fifth-harmonic generation from cos x and the Galerkin contrast",
        statement="Proposition 4; Corollary 3 (single-mode invariance); Remark 5 (Galerkin versus unprojected)",
        evidence=["analytical", "numerical"],
        parameters=dict(d=1, kappa=KAPPA, beta=BETA, gamma=GAMMA, N=N, dt_small=1e-5, T_small=2e-3,
                        dt_long=1e-4, T_long=1.0, scheme="Fourier pseudo-spectral ETDRK4 (complex linear symbol)"),
        caption=(
            r"(a) Exact Fourier coefficients of $u_0=\cos x$ and of the nonlinear terms at $t=0$: "
            r"$|u_0|^2u_0=\cos^3x$ has support $\{\pm1,\pm3\}$ and $|u_0|^4u_0=\cos^5x$ has support "
            r"$\{\pm1,\pm3,\pm5\}$ with coefficient $1/32$ at $\pm5$; hence only the quintic term feeds "
            r"mode 5. (b) Numerical solution of (1) in $d=1$ ($\kappa=\beta=\gamma=1$, $64$ modes, "
            r"ETDRK4): $|\hat u(5,t)|$ against $\gamma t/32$ from Proposition 4. (c) Norm of the part of "
            r"the solution outside $S$ for the unprojected flow from $\cos x$ ($S=\{\pm1\}$), for the "
            r"Galerkin-projected flow of Remark 5 from the same datum (identically zero by construction; "
            r"exact zeros are drawn at $10^{-17}$), "
            r"and for the single-mode datum $e^{ix}$ ($S=\{1\}$), which stays in $E_S$ up to rounding "
            r"(Corollary 3). The Galerkin model staying in $E_S$ says nothing about the unprojected "
            r"equation (Remark 5). Computations illustrate the proved statements and are not part of "
            r"their proofs."))
    fig, axs = plt.subplots(1, 3, figsize=(DOUBLE, 2.4), gridspec_kw=dict(width_ratios=[1, 1, 1.1]))
    ax = axs[0]
    u0 = np.cos(x).astype(complex)
    c0 = np.zeros(N, complex)
    c0[1] = c0[-1] = 0.5                                     # exact coefficients of cos x
    c3 = np.fft.fft(np.abs(u0) ** 2 * u0) / N
    c5 = np.fft.fft(np.abs(u0) ** 4 * u0) / N
    k = np.fft.fftfreq(N, 1 / N).astype(int)
    sel = np.abs(k) <= 6
    order = np.argsort(k[sel])
    kk = k[sel][order]
    w = 0.26
    ax.bar(kk - w, np.abs(c0[sel][order]), w, color=OI["grey"], label=r"$u_0=\cos x$")
    ax.bar(kk, np.abs(c3[sel][order]), w, color=OI["blue"], label=r"$|u_0|^2u_0$")
    ax.bar(kk + w, np.abs(c5[sel][order]), w, color=OI["vermillion"], label=r"$|u_0|^4u_0$")
    ax.annotate(r"$1/32$", (5 + w, 1 / 32), xytext=(3.2, 0.2), fontsize=6.8,
                arrowprops=dict(arrowstyle="-", lw=0.5))
    ax.set_xticks(range(-6, 7, 2))
    ax.set_xlabel(r"Fourier index $n$")
    ax.set_ylabel(r"$|\hat f(n)|$")
    ax.set_ylim(0, 0.56)
    ax.legend(loc="upper left", fontsize=6.0)
    panel_label(ax, "a")

    # (b) small-time fifth harmonic
    kv, Lsym, nl = solver(N)
    h, T = 1e-5, 2e-3
    ts, a5 = [], []
    etdrk4(c0.copy(), Lsym, nl, h, int(round(T / h)), every=1,
           callback=lambda n, c: (ts.append(n * h), a5.append(c[5])))
    ts, a5 = np.array(ts), np.array(a5)
    ax = axs[1]
    ax.plot(ts * 1e3, np.abs(a5) * 1e5, color=OI["blue"], lw=1.2, label=r"$|\hat u(5,t)|$ (numerical)")
    ax.plot(ts * 1e3, GAMMA * ts / 32 * 1e5, color=OI["orange"], lw=1.0, ls="--", label=r"$\gamma t/32$")
    ax.set_xlabel(r"$t\;(\times10^{-3})$")
    ax.set_ylabel(r"$|\hat u(5,t)|\;(\times10^{-5})$")
    ax.set_xlim(0, T * 1e3)
    ax.legend(loc="upper left", fontsize=6.3)
    panel_label(ax, "b")
    # slope: separate fine run (Δt = 1e-7, t ≤ 2e-5) so that ω₅t = (κ²−25)²t ≪ 1 for the fit
    tf, af = [], []
    etdrk4(c0.copy(), Lsym, nl, 1e-7, 200, every=1, callback=lambda n, c: (tf.append(n * 1e-7), af.append(c[5])))
    fit = np.polyfit(np.array(tf), np.array(af), 3)
    slope = fit[-2]
    rec.check("initial slope of û(5,t) = −iγ/32 (cubic fit, Δt = 1e-7, t ≤ 2e-5)",
              abs(slope - (-1j * GAMMA / 32)) < 1e-6, f"slope {slope.real:+.2e}{slope.imag:+.8f}i vs −0.03125i")
    rec.check("û(5,0) = 0 exactly", a5[0] == 0)
    rec.check("cos³x, cos⁵x coefficients at ±3, ±5: 1/8 and 1/32",
              abs(abs(c3[3]) - 1 / 8) < 1e-15 and abs(abs(c5[5]) - 1 / 32) < 1e-15 and abs(c3[5]) < 1e-16)

    # (c) mass outside S
    hL, TL = 1e-4, 1.0
    S2 = np.isin(k, [1, -1])
    S1 = k == 1
    out = {}
    for key, c_init, S, gal in (("unprojected", c0, S2, None), ("galerkin", c0, S2, S2.astype(float)),
                                ("single", np.fft.fft(np.exp(1j * x)) / N, S1, None)):
        _, Ls, nlf = solver(N, gal)
        if gal is not None:
            Ls = Ls * gal
        tt, mm = [], []
        etdrk4(c_init.copy(), Ls, nlf, hL, int(round(TL / hL)), every=50,
               callback=lambda n, c, S=S: (tt.append(n * hL), mm.append(np.sqrt(np.sum(np.abs(c[~S]) ** 2)))))
        out[key] = (np.array(tt), np.array(mm))
    ax = axs[2]
    t1, m1 = out["unprojected"]
    ax.semilogy(t1[1:], m1[1:], color=OI["blue"], lw=1.2, label=r"unprojected, $u_0=\cos x$")
    t2, m2 = out["galerkin"]
    ax.semilogy(t2[1:], np.maximum(m2[1:], 1e-17), color=OI["green"], lw=1.2, ls="--",
                label=r"Galerkin $P_S$, $u_0=\cos x$")
    t3, m3 = out["single"]
    ax.semilogy(t3[1:], np.maximum(m3[1:], 1e-17), color=OI["vermillion"], lw=1.0, ls=":",
                label=r"unprojected, $u_0=e^{ix}$")
    ax.set_ylim(1e-18, 1)
    ax.set_xlim(0, TL)
    ax.set_xlabel(r"$t$")
    ax.set_ylabel(r"$\|(I-P_S)u(t)\|_{\ell^2}$")
    ax.legend(loc="center right", fontsize=6.0)
    panel_label(ax, "c")
    fig.tight_layout(w_pad=1.2)
    rec.check("unprojected cos x datum leaves E_S (mass outside S > 1e-4 at t = 1)", m1[-1] > 1e-4, f"{m1[-1]:.2e}")
    rec.check("Galerkin flow stays in E_S exactly", float(m2.max()) == 0.0)
    rec.check("single-mode datum stays in E_S up to rounding (Corollary 3)", float(m3.max()) < 1e-13, f"max {m3.max():.1e}")
    evidence_tag(fig, "Evidence: (a) exact coefficients; (b, c) numerical ETDRK4 illustration; not part of any proof.")
    save(fig, OUT, rec.stem)
    records.append(rec)


NOTES = dict(
    contribution=(
        "For the unprojected fourth-order cubic-quintic Schrödinger equation "
        "$i\\partial_tu=(\\Delta+\\kappa^2)^2u-\\beta|u|^2u+\\gamma|u|^4u$ on $\\mathbb T^d$ ($\\gamma\\ne0$), no finite Fourier "
        "coordinate subspace with at least two frequencies is invariant; every trigonometric polynomial "
        "with at least two nonzero coefficients has an initially absent mode $r=3p-2q$ with nonzero time "
        "derivative $-i\\gamma c_p^3\\bar c_q^{\\,2}$, coming from a single extremal quintic interaction. "
        "Invariant finite coordinate subspaces are exactly those with $|S|\\le1$."),
    assumptions=[
        "$d\\ge1$, $\\kappa>0$, $\\beta\\in\\mathbb R$, $\\gamma\\in\\mathbb R\\setminus\\{0\\}$; smooth local solutions from trigonometric-polynomial data.",
        "Theorem 2: $T$ finite, $|T|\\ge2$, all $c_n\\ne0$; $\\ell$ any linear functional with distinct values on $T$.",
        "Figures: $d=2$ example support for F1; $d=1$, $\\kappa=\\beta=\\gamma=1$ for F2.",
    ],
    scope=[
        "The theorems concern Fourier coordinate subspaces only; they do not exclude other finite-dimensional invariant manifolds, do not rule out useful Galerkin or envelope approximations, and do not show that every solution populates infinitely many modes (Remark 6).",
        "F1 is one example support; the theorem's proof covers every finite $T$ with $|T|\\ge2$.",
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
