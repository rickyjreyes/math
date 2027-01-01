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


DEMO_BODY = r"""
<div class="grid">
<section class="controls">
<p class="note">Click lattice points to add or remove Fourier modes n &isin; Z&sup2; from the support T (at most 8 modes).</p>
<svg id="ed"></svg>
<button id="reset">Example support</button><button id="clear">Clear</button>
<label>&ell;(v) = v<sub>1</sub> + &theta; v<sub>2</sub>, &theta; <output id="th_v"></output></label>
<input id="th" type="range" min="-2" max="2" step="0.01" value="0.37">
<div id="status" class="status"></div>
<table class="vals" id="vals"></table>
</section>
<section class="plots">
<svg id="p1"></svg>
<p class="note">Blue: T. Crosses: Fourier support of the cubic term u<sub>0</sub>&sup2;<span style='text-decoration:overline'>u</span><sub>0</sub>; open circles: support of the quintic
term u<sub>0</sub>&sup3;<span style='text-decoration:overline'>u</span><sub>0</sub>&sup2;, both by exhaustive enumeration. Orange square: r = 3p &minus; 2q, with p, q the maximiser and minimiser of &ell; on T.
Dotted: level lines of &ell;. Coefficients c<sub>n</sub> used for the exact sum at r are fixed pseudo-random nonzero complex numbers.
The page evaluates the combinatorial core of Theorem 2 for the chosen support; the theorem itself covers every support with |T| &ge; 2.</p>
</section>
</div>
"""

DEMO_SCRIPT = r"""
const EXAMPLE = [[0,0],[1,0],[0,1],[1,1],[2,1],[1,2]];
let T = EXAMPLE.map(v => v.slice());
function coeff(n) { // deterministic nonzero complex coefficient per lattice point
  let h = (n[0] * 73856093) ^ (n[1] * 19349663); const x = Math.sin(h) * 43758.5453, y = Math.cos(h * 1.3) * 24634.6345;
  return [1 + (x - Math.floor(x)), (y - Math.floor(y)) - 0.5]; }
const cmul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], conj = a => [a[0], -a[1]];
function sums(T, np, nm) { // map "x,y" -> list of index tuples with n_1+..+n_np - m_1-..-m_nm
  const out = new Map(), k = T.length, tot = np + nm, idx = new Array(tot).fill(0);
  if (k === 0) return out;
  for (;;) { let x = 0, y = 0; for (let i = 0; i < tot; i++) { const s = i < np ? 1 : -1; x += s * T[idx[i]][0]; y += s * T[idx[i]][1]; }
    const key = x + "," + y; if (!out.has(key)) out.set(key, []); out.get(key).push(idx.slice());
    let j = tot - 1; while (j >= 0 && ++idx[j] === k) { idx[j] = 0; j--; } if (j < 0) break; }
  return out; }
window.demoCompute = function (p) { const T = p.T, th = p.theta, ell = v => v[0] + th * v[1];
  const cub = sums(T, 2, 1), qui = sums(T, 3, 2), out = {n: T.length, cubic: [...cub.keys()], quintic: [...qui.keys()]};
  if (T.length < 2) return out;
  const vals = T.map(ell), sorted = vals.slice().sort((a, b) => a - b);
  out.distinct = sorted.every((v, i) => i === 0 || v - sorted[i - 1] > 1e-9);
  const ip = vals.indexOf(Math.max(...vals)), iq = vals.indexOf(Math.min(...vals)), P = T[ip], Q = T[iq];
  const r = [3 * P[0] - 2 * Q[0], 3 * P[1] - 2 * Q[1]], key = r[0] + "," + r[1];
  out.p = P; out.q = Q; out.r = r; out.rInT = T.some(v => v[0] === r[0] && v[1] === r[1]);
  out.rInCubic = cub.has(key); const hits = qui.get(key) || []; out.nQuinticHits = hits.length;
  let maxOther = -Infinity; for (const k of qui.keys()) if (k !== key) { const [x, y] = k.split(",").map(Number); maxOther = Math.max(maxOther, ell([x, y])); }
  out.rUniqueMax = ell(r) > maxOther + 1e-9;
  let S = [0, 0]; for (const t of hits) { let z = [1, 0]; for (let i = 0; i < 5; i++) { const c = coeff(T[t[i]]); z = cmul(z, i < 3 ? c : conj(c)); } S = [S[0] + z[0], S[1] + z[1]]; }
  let ref = [1, 0]; for (let i = 0; i < 3; i++) ref = cmul(ref, coeff(P)); for (let i = 0; i < 2; i++) ref = cmul(ref, conj(coeff(Q)));
  out.sumAtR = S; out.cp3cq2 = ref; return out; };
function drawEditor() { const svg = document.getElementById("ed"), R = 3, cs = 34, W = (2 * R + 1) * cs + 20;
  svg.setAttribute("viewBox", `0 0 ${W} ${W}`); svg.innerHTML = "";
  for (let i = -R; i <= R; i++) for (let j = -R; j <= R; j++) { const x = 10 + (i + R) * cs + cs / 2, y = 10 + (R - j) * cs + cs / 2;
    const on = T.some(v => v[0] === i && v[1] === j);
    const c = el("circle", {cx: x, cy: y, r: on ? 9 : 5, fill: on ? "#0072B2" : "#fff", stroke: i === 0 && j === 0 ? "#111" : "#999", "stroke-width": 1.2, style: "cursor:pointer"}, svg);
    c.addEventListener("click", () => { const k = T.findIndex(v => v[0] === i && v[1] === j);
      if (k >= 0) T.splice(k, 1); else if (T.length < 8) T.push([i, j]); render(); }); }
  const t = el("text", {x: 10, y: W - 2, "font-size": 11, fill: "#555"}, svg); t.textContent = "origin outlined; n\u2081 \u2192, n\u2082 \u2191"; }
function render() {
  drawEditor(); const th = +document.getElementById("th").value, R = window.demoCompute({T, theta: th}), st = document.getElementById("status");
  let rows = [["|T|", R.n]];
  if (R.n < 2) { st.className = "status ok"; st.innerHTML = "|T| &le; 1: a single Fourier mode spans an invariant subspace (Corollary 3)."; }
  else if (!R.distinct) { st.className = "status warn"; st.innerHTML = "&ell; takes equal values on two modes of T; choose another &theta; so that &ell; separates T."; }
  else { const okAll = !R.rInT && !R.rInCubic && R.nQuinticHits === 1 && R.rUniqueMax;
    st.className = "status " + (okAll ? "ok" : "off");
    st.innerHTML = okAll ? "r = 3p &minus; 2q lies outside T and outside the cubic support; it is the unique &ell;-maximiser of the quintic support, reached by exactly one tuple, so the quintic coefficient at r is c<sub>p</sub>&sup3;<span style='text-decoration:overline'>c</span><sub>q</sub>&sup2; &ne; 0 (Theorem 2 (10)-(12)): the span of T is not invariant."
                         : "Unexpected: the computed configuration does not match Theorem 2; please report.";
    rows = rows.concat([["p (max &ell;)", `(${R.p})`], ["q (min &ell;)", `(${R.q})`], ["r = 3p &minus; 2q", `(${R.r})`], ["r &isin; T", R.rInT], ["r in cubic support", R.rInCubic],
      ["quintic tuples reaching r", R.nQuinticHits], ["|exact quintic sum at r|", Math.hypot(...R.sumAtR).toFixed(6)], ["|c<sub>p</sub>|&sup3;|c<sub>q</sub>|&sup2;", Math.hypot(...R.cp3cq2).toFixed(6)]]); }
  document.getElementById("vals").innerHTML = rows.map(x => `<tr><td>${x[0]}</td><td>${x[1]}</td></tr>`).join("");
  const pts = R.quintic.map(k => k.split(",").map(Number)); if (!pts.length) pts.push([0, 0]);
  const xs = pts.map(v => v[0]), ys = pts.map(v => v[1]); let x0 = Math.min(...xs) - 1, x1 = Math.max(...xs) + 1, y0 = Math.min(...ys) - 1, y1 = Math.max(...ys) + 1;
  const span = Math.max(x1 - x0, y1 - y0); x1 = x0 + span; y1 = y0 + span;
  const P = new Plot(document.getElementById("p1"), {w: 620, h: 620, xmin: x0, xmax: x1, ymin: y0, ymax: y1, xlabel: "n\u2081", ylabel: "n\u2082"});
  if (Math.abs(th) > 1e-6) for (let lv = Math.floor(x0 + th * y0) - 2; lv <= Math.ceil(x1 + th * y1) + 2; lv++) {
    const lx = [x0, x1]; P.line(lx, lx.map(x => (lv - x) / th), {color: "#cccccc", width: 0.8, dash: "2 3"}); }
  for (const v of pts) P.dot(v[0], v[1], {color: "#7f7f7f", fill: "#fff", r: 3.5});
  for (const k of R.cubic) { const [x, y] = k.split(",").map(Number); P.line([x - 0.18, x + 0.18], [y - 0.18, y + 0.18], {color: "#111", width: 1.2}); P.line([x - 0.18, x + 0.18], [y + 0.18, y - 0.18], {color: "#111", width: 1.2}); }
  for (const v of T) P.dot(v[0], v[1], {color: "#0072B2", r: 5});
  if (R.r) { P.dot(R.r[0], R.r[1], {color: "#D55E00", square: true}); P.label(R.r[0], R.r[1], "r = 3p \u2212 2q", {dx: -8, dy: -10, color: "#D55E00", anchor: "end"});
             P.label(R.p[0], R.p[1], "p", {dx: 7, dy: -7}); P.label(R.q[0], R.q[1], "q", {dx: 7, dy: 14}); }
}
document.getElementById("reset").addEventListener("click", () => { T = EXAMPLE.map(v => v.slice()); render(); });
document.getElementById("clear").addEventListener("click", () => { T = []; render(); });
bindSliders(["th"], render); render();
"""


def demo(records):
    from common.interactive import write_demo, evaluate
    from common.registry import MATH_REV
    path = HERE / "interactive" / "quintic-leak-explorer.html"
    write_demo(path, title="Fourier-subspace non-invariance: interactive lattice explorer", aixiv=AIXIV,
               statement="Theorem 2 (10)-(12) with r = 3p - 2q; Corollary 3", body=DEMO_BODY, script=DEMO_SCRIPT,
               evidence="Exhaustive finite enumeration of the cubic and quintic convolution supports for the user-chosen support "
                        "in d = 2 (illustrative; the theorem covers all supports and all d).",
               command=f"python visualizations/papers/{HERE.name}/make_figures.py", rev=MATH_REV)
    rec = records[0]
    rec.interactive = "interactive/quintic-leak-explorer.html"
    rng = np.random.default_rng(20261264)
    calls = [dict(T=[list(t) for t in T_SUPPORT], theta=float(ELL[1]))]
    while len(calls) < 25:
        k = int(rng.integers(2, 7))
        pts = set()
        while len(pts) < k:
            pts.add(tuple(int(x) for x in rng.integers(-3, 4, 2)))
        calls.append(dict(T=[list(t) for t in pts], theta=float(rng.uniform(-2, 2))))
    out, errors = evaluate(path, calls)
    rec.check("interactive page loads without script errors or network requests", not errors and len(out) == len(calls),
              "; ".join(errors)[:300])
    ok, tested = True, 0
    for c, o in zip(calls, out):
        Tc = [np.array(t) for t in c["T"]]
        ell = np.array([1.0, c["theta"]])
        cub, qui = support(Tc, 2, 1), support(Tc, 3, 2)
        ok &= set(map(tuple, (map(int, k.split(",")) for k in o["cubic"]))) == cub
        ok &= set(map(tuple, (map(int, k.split(",")) for k in o["quintic"]))) == qui
        vals = [float(ell @ t) for t in Tc]
        if len(set(np.round(vals, 9))) < len(Tc):
            continue
        tested += 1
        p, q = Tc[int(np.argmax(vals))], Tc[int(np.argmin(vals))]
        r = 3 * p - 2 * q
        terms5, _ = conv_terms(Tc, np.ones(len(Tc)), 3, 2, r)
        ok &= o["r"] == r.tolist() and o["nQuinticHits"] == len(terms5) == 1 and not o["rInCubic"] and not o["rInT"] and o["rUniqueMax"]
        ok &= abs(complex(*o["sumAtR"]) - complex(*o["cp3cq2"])) < 1e-9
    rec.check(f"interactive page reproduces cubic/quintic supports, r = 3p - 2q and the single quintic tuple at r "
              f"({len(calls)} supports, {tested} with separating ℓ)", ok)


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
    demo(records)
    write_records(HERE, AIXIV, records)
    render(HERE, AIXIV, records, NOTES)
    return records


if __name__ == "__main__":
    for r in build():
        print(r.figure_id, r.status, [(c.name, c.passed, c.detail) for c in r.checks])
