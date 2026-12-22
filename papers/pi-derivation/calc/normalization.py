"""Section 5: algebraic audit of R14, R16 and CLE normalizations.

Reproduces each printed relation, solves it, and propagates every consistent
reading to the toroidal step and its log frequency. Originals are not edited.
"""

import sympy as sp
import mpmath as mp

from common import K_A, K_G, check, dump, f, write_checks

out = {}
s, x = sp.symbols("s x", positive=True)
half = sp.Rational(1, 2)

# R14 (12), (13), (115), (116), (60)-(66)
eq12 = sp.Eq(x / (2 * s + x), 1 / (2 * s + 1))
eq115 = sp.Eq(x / (2 * s + x), 2 * s / (2 * s + 1))
sol12 = sp.solve(eq12, x)
sol115 = sp.solve(eq115, x)
check("R14 (12) solves to x = 1", sol12 == [1], sol12)
check("R14 (115) solves to x = 4 s^2", [sp.simplify(z - 4 * s ** 2) for z in sol115] == [0], sol115)
printed = 2 * s / (2 * s + 1)
check("printed (13)/(116) value differs from both at s = 1/2",
      printed.subs(s, half) == half and sol12[0] == 1 and sol115[0].subs(s, half) == 1)
# (64)-(65): x(2s+1) <= 2s(2s+x)  =>  x <= 4 s^2 ; (66) replaces it by 2s/(2s+1)
check("(64)-(65): x <= 4s^2", sp.simplify(sp.expand(2 * s * (2 * s + x) - x * (2 * s + 1)) - (4 * s ** 2 - x)) == 0)
fp = lambda xx, ss: xx / (2 * ss + xx)
readings = {
    "R14 (12) saturation": 1, "R14 (115) saturation": 4 * half ** 2, "printed (13)/(116)/(69)": printed.subs(s, half),
}
rows = []
for name, xv in readings.items():
    xv = sp.nsimplify(xv)
    step16 = sp.sqrt(1 + xv)               # R16 helix ratio m0/mn at fixed R
    step14 = sp.sqrt(1 + 3 * xv + xv ** 2)  # R14 (6) curvature ratio (larger over smaller)
    k16 = 2 * mp.pi / mp.log(mp.mpf(sp.N(step16, 40)))
    k14 = 2 * mp.pi / mp.log(mp.mpf(sp.N(step14, 40)))
    rows.append({"reading": name, "x": str(xv), "f_p": str(fp(xv, half)), "delta_lock": str(fp(xv, half) * sp.Rational(2, 3)),
                 "R16_step": str(step16), "R16_k": f(k16, 10), "R14_step": str(step14), "R14_k": f(k14, 10),
                 "R16_k_over_pi": f(k16 / mp.pi, 10)})
out["R14_readings_at_s_half"] = rows
check("only the printed x = 1/2 yields sqrt(3/2) on the R16 branch", rows[2]["R16_step"] == "sqrt(6)/2")

# Pitch per turn vs per radian: x_turn = 4 pi^2 x_rad
pitch = []
for label, xv in (("x_rad = 1/2 read as per-turn", mp.mpf(1) / 2 / (4 * mp.pi ** 2)),
                  ("x_turn = 1/2 read as per-radian", mp.mpf(1) / 2 * 4 * mp.pi ** 2)):
    st = mp.sqrt(1 + xv)
    pitch.append({"case": label, "x_effective": f(xv, 10), "step": f(st, 10), "k": f(2 * mp.pi / mp.log(st), 10)})
out["pitch_convention"] = {"rows": pitch, "reading": "the 2 pi convention factor enters x algebraically inside a square root, never as a power of the step"}
check("pitch-convention swaps do not produce k_G", all(abs(mp.mpf(r["k"]) - K_G) > 1 for r in pitch))

# R14 (6) vs R16 (31)
eqgeo = sp.factor(sp.expand((1 + 3 * x + x ** 2) * (1 + x) - 1))
check("R14 (6) = R16 (31) only where x (x+2)^2 = 0", sp.simplify(eqgeo - x * (x + 2) ** 2) == 0, eqgeo)

# R16 (49)-(54): completion of the square
e, ph, aa, bb, ss = sp.symbols("e phi a b sigma_s", real=True)
sig2 = sp.series(e * sp.cos(ph) / (1 + e * sp.cos(ph)), e, 0, 3).removeO()
check("R16 (51): sigma = e cos - e^2 cos^2 + O(e^3)", sp.simplify(sig2 - (e * sp.cos(ph) - e ** 2 * sp.cos(ph) ** 2)) == 0)
z = sp.symbols("z")
plus = sp.solve(sp.Poly(sp.expand(ss + (aa + bb * z) ** 2 - (e * z - e ** 2 * z ** 2)), z).coeffs(), [ss, aa, bb], dict=True)
minus = sp.solve(sp.Poly(sp.expand(ss - (aa + bb * z) ** 2 - (e * z - e ** 2 * z ** 2)), z).coeffs(), [ss, aa, bb], dict=True)
real_plus = [S for S in plus if all(v.is_real for v in S.values())]
check("R16 (53) with a plus sign has no real solution", real_plus == [], plus)
check("R16 (53) works with a minus sign", len(minus) > 0, minus)
out["R16_45_62"] = {
    "eq51": "sigma = e cos(phi) - e^2 cos^2(phi) + O(e^3)",
    "eq53_plus": "requires b^2 = -e^2: no real solution",
    "eq53_minus": str(minus),
    "eq54_offset": "Koide Q is not invariant under adding a constant to masses, so absorbing sigma_s changes Q",
    "eq61": "b/a = sqrt 2 is the Koide condition itself, imposed by 'suitable normalization'",
    "eq66_68": "cos(theta) = K(s) with K^2 = 2s/(2s+1) gives theta = pi/4; with K^2 := x and saturated x = 1, theta = 0 and Q = 1/3",
}
Q = lambda K2: 1 / (3 * K2)
check("Q = 2/3 at K^2 = 1/2 and Q = 1/3 at K^2 = 1", Q(half) == sp.Rational(2, 3) and Q(sp.Integer(1)) == sp.Rational(1, 3))

# CLE4 vs CLE10, dimensional audit
out["CLE"] = {
    "CLE4": "-Lap psi = sigma* psi  => [sigma*] = L^-2",
    "CLE7_CLE9_CLE10": "f'' + sigma*^2 f = 0, R = 1/sigma*, W = sigma*^2  => [sigma*] = L^-1",
    "CLE8_eigenvalue": "psi = A e^{i phi} (poloidal, radius r): -Lap psi = psi / r^2",
    "consistent_choice": "sigma* = 1/r (curvature) with CLE4 read as -Lap psi = sigma*^2 psi; then CLE9 must read r = 1/sigma*, not R",
    "CLE7_defect": "a constant f solves f'' + sigma*^2 f = 0 only if sigma* = 0",
    "pi_content": "none: every reading is algebraic in R, r",
}
R_, r_ = sp.symbols("R r", positive=True)
th, phi_ = sp.symbols("theta phi", real=True)
psi8 = sp.exp(sp.I * phi_)
lap = sp.diff(psi8, th, 2) / R_ ** 2 + sp.diff(psi8, phi_, 2) / r_ ** 2
check("CLE8 eigenvalue is 1/r^2 under CLE5", sp.simplify(-lap / psi8 - 1 / r_ ** 2) == 0)

out["verdict"] = ("Consistent saturation (x = 1) removes sqrt(3/2) from the R14/R16 branch (step sqrt 2, k = 18.13) "
                  "and turns the 2/9 phase lock into 1/3. sqrt(3/2) survives only through the flat Willmore torus "
                  "N = 2 -> 3 (TORUS.md). No normalization reading introduces pi into a log period.")
dump("normalization", out)
write_checks("normalization")
