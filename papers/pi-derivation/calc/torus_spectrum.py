"""Section 4D: the flat toroidal spectrum N(a,b) = a^2 + 2 b^2 at eta^2 = 1/2.

* Weyl counting: #{N <= X} ~ (pi/sqrt 2) X. In log coordinates pi is an additive
  shift ln(pi/sqrt 2), i.e. a phase, never a frequency.
* The 2-3 lattice of norms 2^a 3^b is closed under the composition identity, so
  the set of half-log ratios is dense: every positive target, including
  (pi/2) ln(3/2), is approximated arbitrarily well. Approximation is
  permitted, never selected.
* Rational-power observables on a single base give rational log-period ratios.
"""

import sympy as sp
import mpmath as mp

from common import check, dump, f, write_checks

out = {}
a, b, c, d = sp.symbols("a b c d", integer=True)
N = lambda u, v: u ** 2 + 2 * v ** 2
check("composition identity N(ac-2bd, ad+bc) = N(a,b) N(c,d)",
      sp.expand(N(a * c - 2 * b * d, a * d + b * c) - N(a, b) * N(c, d)) == 0)

# Weyl law
def count(X):
    tot = 0
    B = int(mp.sqrt(X)) + 1
    for v in range(-B, B + 1):
        rem = X - 2 * v * v
        if rem < 0:
            continue
        tot += 2 * int(mp.sqrt(rem)) + 1
    return tot - 1  # drop (0,0)
weyl = []
for X in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6):
    cX = count(X)
    pred = mp.pi / mp.sqrt(2) * X
    weyl.append({"X": X, "count": cX, "pi_X_over_sqrt2": f(pred, 10), "rel_err": f((cX - pred) / pred, 4)})
check("Weyl constant pi/sqrt 2 to 0.1% at X = 1e6", abs(weyl[-1]["count"] / (mp.pi / mp.sqrt(2) * 10 ** 6) - 1) < 1e-3)
out["weyl"] = {"rows": weyl, "log_shift": f(mp.log(mp.pi / mp.sqrt(2)), 12),
               "reading": "ln #{N<=e^l} = l + ln(pi/sqrt 2) + o(1): pi enters additively (phase), not as a frequency"}

# Geometric sequences and the divisibility bound (TORUS.md)
for D in range(1, 7):
    seq = [2 ** (D - j) * 3 ** j for j in range(D + 1)]
    check(f"D={D} sequence ratios 3/2", all(sp.Rational(seq[i + 1], seq[i]) == sp.Rational(3, 2) for i in range(D)))
out["ladders"] = "N_j = 2^(D-j) 3^j realized by v^(D-j) w^j with v=(0,1), w=(1,1); length bounded by the 2-adic valuation"

# Single base, rational exponents: ratio of log periods is rational
q1, q2, m, n = sp.symbols("q1 q2 m n", positive=True, rational=True)
check("log periods from one base with rational exponents have rational ratio",
      sp.simplify((q2 * sp.log(sp.Rational(3, 2))) / (q1 * sp.log(sp.Rational(3, 2))) - q2 / q1) == 0)

# Density: approximants a ln 2 + b ln 3 -> T = pi ln(3/2) (= 2 ln lambda_G, ln of a norm ratio)
T = mp.pi * mp.log(mp.mpf(3) / 2)
l2, l3 = mp.log(2), mp.log(3)
cands = []
for bb in range(-5000, 5001):
    aa = int(mp.nint((T - bb * l3) / l2))
    cands.append((max(abs(aa), abs(bb)), aa, bb, abs(aa * l2 + bb * l3 - T)))
cands.sort()
records, best = [], mp.inf
for mx, aa, bb, err in cands:
    if err < best:
        best = err
        records.append({"a": aa, "b": bb, "norm_ratio": f"2^{aa} 3^{bb}", "abs_error": f(err, 4),
                        "max_exponent": mx})
check("2-3 lattice approximates pi ln(3/2) to < 1e-3 within exponents 5000", best < 1e-3, best)
out["density"] = {"target": "pi ln(3/2) = ln(lambda_G^2)", "record_setters": records[-8:],
                  "reading": ("Because ln 3/ln 2 is irrational, {a ln 2 + b ln 3} is dense; the toroidal spectrum "
                              "permits arbitrarily close approximants to the hypothesized gravitational step. "
                              "No approximant is selected by the spectrum.")}

dump("torus_spectrum", out)
write_checks("torus_spectrum")
