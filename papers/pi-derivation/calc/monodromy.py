"""Section 4F: complex scaling, monodromy, indicial exponents, Mellin poles.

A real multiplicative scale containing pi can arise from an imaginary scaling
exponent nu: |z^(i nu)| changes by exp(pi nu) over a half turn, and a DSI
log period is 2 pi / nu. We compute every scaling exponent available in the
WCT functional of P09 Eq. (8) (L1):
  F = a4 |Lap psi|^2 - a2 |grad psi|^2 + (beta/2)|psi|^4 + kappa_r J,
all coefficients positive.
"""

import sympy as sp
import mpmath as mp

from common import K_G, K_A, check, dump, f, write_checks

out = {}
p, d = sp.symbols("p d")

# Radial indicial polynomials: Lap r^p = p(p+d-2) r^(p-2); Lap^2 r^p = L4(p) r^(p-4)
L2 = p * (p + d - 2)
L4 = sp.expand(p * (p + d - 2) * (p - 2) * (p + d - 4))
r = sp.symbols("r", positive=True)
lap_rad = lambda F, dd: sp.diff(F, r, 2) + (dd - 1) / r * sp.diff(F, r)
for dd in (1, 2, 3, 4, 5, 6):
    e2 = sp.simplify(lap_rad(r ** p, dd) / r ** (p - 2) - L2.subs(d, dd))
    e4 = sp.simplify(lap_rad(lap_rad(r ** p, dd), dd) / r ** (p - 4) - L4.subs(d, dd))
    check(f"indicial polynomials verified in d={dd}", e2 == 0 and e4 == 0)
lin_roots = {dd: [str(z) for z in sp.solve(L4.subs(d, dd), p)] for dd in range(1, 7)}
out["linear_indicial_roots"] = {"laplacian": "0, 2-d", "bilaplacian": lin_roots,
                                "reading": "all real: the linear WCT operators have no imaginary scaling dimension"}
out["hardy_thresholds"] = {"-Lap - g/r^2": "complex exponents iff g > (d-2)^2/4",
                           "Lap^2 - g/r^4": "complex exponents iff g exceeds the Rellich constant d^2(d-4)^2/16",
                           "WCT": "no inverse-square or inverse-quartic potential appears in L1"}

# Self-similar singular profile psi_s = A r^-2 balancing a4 Lap^2 and beta |psi|^2 psi
A2 = sp.symbols("A2")  # A^2
a4, beta = sp.symbols("a4 beta", positive=True)
prof = sp.solve(sp.Eq(a4 * L4.subs(p, -2) + beta * A2, 0), A2)[0]
check("profile amplitude A^2 = -8 a4 (d-4)(d-6)/beta", sp.simplify(prof + 8 * a4 * (d - 4) * (d - 6) / beta) == 0)
exist = {dd: bool(sp.simplify(prof.subs(d, dd)) > 0) for dd in range(1, 8)}
out["singular_profile"] = {"A2": str(prof), "exists_for_beta_positive": exist,
                           "reading": "with beta > 0 (P09: all coefficients positive) a real profile exists only for 4 < d < 6"}
check("no singular profile in d=1,2,3 for beta>0", not any(exist[dd] for dd in (1, 2, 3)))
check("profile exists in d=5 for beta>0", exist[5])

# Linearization about the profile: a4 L4(p) + c beta A^2 = 0, c = 3 (amplitude), 1 (phase)
lin = {}
for dd, sgn in ((5, 1), (3, -1)):
    rows = {}
    for mode, c in (("amplitude", 3), ("phase", 1)):
        poly = sp.expand(L4.subs(d, dd) - 8 * c * (dd - 4) * (dd - 6))
        roots = sp.Poly(poly, p).nroots(n=30)
        exact = sp.solve(poly, p)
        im = sorted({abs(sp.im(z)) for z in roots if abs(sp.im(z)) > 1e-20})
        rows[mode] = {"polynomial": str(poly), "roots": [str(sp.N(z, 12)) for z in roots],
                      "exact_roots": [str(sp.nsimplify(z)) for z in exact],
                      "nu": [str(sp.N(v, 15)) for v in im]}
    lin[f"d={dd}, beta sign {'+' if sgn > 0 else '-'}"] = rows
# exact d = 3 values (hypothetical focusing sign)
nu_phase = sp.sqrt(15) / 2
nu_amp = sp.sqrt(4 * sp.sqrt(73) - 5) / 2
w = sp.symbols("w")
check("d=3 phase mode: w^2 = -15/4", sp.simplify(sp.expand(((w ** 2 - sp.Rational(1, 4)) * (w ** 2 - sp.Rational(9, 4)) - 24)).subs(w ** 2, -sp.Rational(15, 4))) == 0)
check("d=3 amplitude mode: w^2 = 5/4 - sqrt 73",
      sp.simplify(((w ** 2 - sp.Rational(1, 4)) * (w ** 2 - sp.Rational(9, 4)) - 72).subs(w, sp.I * nu_amp)) == 0)
lin["d=3 exact"] = {"nu_phase": "sqrt(15)/2 = " + str(sp.N(nu_phase, 15)),
                    "nu_amplitude": "sqrt(4 sqrt(73) - 5)/2 = " + str(sp.N(nu_amp, 15)),
                    "status": "algebraic; requires beta < 0, contrary to P09"}
out["linearization"] = lin
check("both d=3 exponents are far below k_G", float(nu_amp) < 3 < float(K_G))

# Transcendence: 4/ln(3/2) is transcendental (Hermite-Lindemann), so it is not an algebraic nu.
out["transcendence"] = ("If alpha != 0 is algebraic, e^alpha is transcendental (Hermite-Lindemann). "
                        "e^{ln(3/2)} = 3/2 is algebraic, so ln(3/2) is transcendental and so are 4/ln(3/2) and ln(3/2)/2. "
                        "Hence no exponent fixed by a polynomial indicial equation with algebraic coefficients equals k_G, "
                        "and no such nu gives a monodromy log increment pi * ln(sqrt(3/2)).")

# Monodromy identities, numerically
z0 = mp.mpc("0.7", "0.4")
check("log(-z) = log z + i pi (principal branch, Im z>0)", abs(mp.log(-z0) - mp.log(z0) + 1j * mp.pi) < 1e-40)
nu_ = mp.mpf("1.3")
cont = mp.exp(1j * nu_ * (mp.log(z0) + 2j * mp.pi))
check("|continued z^(i nu)| = |z^(i nu)| e^(-2 pi nu)", abs(abs(cont) / abs(mp.exp(1j * nu_ * mp.log(z0))) - mp.exp(-2 * mp.pi * nu_)) < 1e-40)
out["monodromy"] = {"half_turn_factor": "exp(-+ pi nu)", "full_turn_factor": "exp(-2 pi nu)",
                    "efimov_like": "zeros of cos(nu ln r) are spaced pi/nu in ln r; crests 2 pi/nu: a factor 2, not pi"}

# Mellin: a log-periodic modulation x^{-s0}(1 + A cos(k ln x)) has Mellin poles at s0 +- i k.
x = sp.symbols("x", positive=True)
s = sp.symbols("s")
k = sp.symbols("k", positive=True)
u = sp.symbols("u", positive=True)
sig = sp.symbols("sigma", positive=True)  # s = 2 - sigma, convergent for sigma > 0
mel = sp.integrate(sp.exp(-sig * u) * sp.cos(k * u), (u, 0, sp.oo), conds="none")  # x = e^u
mel = sp.simplify(mel.subs(sig, 2 - s))
check("Mellin transform equals (2-s)/((2-s)^2+k^2)", sp.simplify(mel - (2 - s) / ((2 - s) ** 2 + k ** 2)) == 0, mel)
poles = sp.solve(sp.denom(sp.together(mel)), s)
check("Mellin poles of a log-cosine sit at 2 +- i k", set(sp.simplify(q) for q in poles) == {2 - sp.I * k, 2 + sp.I * k}, poles)

# Torus norm spectrum N = a^2 + 2 b^2: Dirichlet series = 2 zeta(s) L(s, chi_-8)
def chi8(n):
    n %= 8
    return {1: 1, 3: 1, 5: -1, 7: -1}.get(n, 0)
def rep_count(N, B):
    c = 0
    for a_ in range(-B, B + 1):
        rem = N - a_ * a_
        if rem < 0 or rem % 2:
            continue
        q = rem // 2
        rt = int(mp.sqrt(q))
        for b_ in (rt - 1, rt, rt + 1):
            if b_ >= 0 and b_ * b_ == q:
                c += 1 if b_ == 0 else 2
    return c
for N in range(1, 200):
    divsum = 2 * sum(chi8(dv) for dv in range(1, N + 1) if N % dv == 0)
    check(f"r(N) = 2 sum chi_-8 at N={N}", rep_count(N, 20) == divsum) if N in (1, 2, 3, 6, 9, 11, 17, 18, 27, 99, 162) else None
    assert rep_count(N, 20) == divsum, N
s2 = mp.mpf(3)
Lval = mp.nsum(lambda m: chi8(int(m)) / m ** s2, [1, mp.inf]) if False else sum(chi8(m) / mp.mpf(m) ** s2 for m in range(1, 400000))
dir_series = sum(rep_count(N, 700) / mp.mpf(N) ** s2 for N in range(1, 3000))
pred = 2 * mp.zeta(s2) * Lval
check("Dirichlet series matches 2 zeta(3) L(3,chi_-8) to 1e-6", abs(dir_series - pred) < 1e-6, dir_series - pred)
out["spectral_measure"] = {
    "dirichlet_series": "sum r(N) N^-s = 2 zeta(s) L(s, chi_-8)",
    "poles": "only s = 1 (L(s,chi_-8) is entire for a non-principal character)",
    "residue": "2 L(1,chi_-8) = pi/sqrt(2): pi enters the Weyl density, a normalization",
    "reading": ("No complex poles, hence no intrinsic constant log frequency in the counting measure of the "
                "toroidal spectrum. The 4 pi/ln(3/2) frequency belongs to a selected 2-3 sub-ladder, not to the spectrum."),
    "check_value_s3": {"series": f(dir_series, 12), "product": f(pred, 12)},
}
check("2 L(1, chi_-8) = pi/sqrt 2", abs(2 * sum(chi8(m) / mp.mpf(m) for m in range(1, 2000001)) - mp.pi / mp.sqrt(2)) < 1e-5)

dump("monodromy", out)
write_checks("monodromy")
