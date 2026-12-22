"""Section 2-3: what the proposed chain sqrt(3/2) -> 4 pi/ln(3/2) -> 4/ln(3/2) says.

Establishes exactly where pi sits in each quantity, the equivalent statements
about log periods, coordinate exponents and active-domain widths, and the
'pi degree' bookkeeping used throughout.
"""

import sympy as sp
import mpmath as mp

from common import (K_A, K_G, K_NIST, K_GWTC, LAMBDA_A, LAMBDA_NIST, LAMBDA_GWTC,
                    RATIO_OBS, check, dump, f, write_checks)

# ---------------------------------------------------------------- symbolic
lam, k, P, d, L, n = sp.symbols("lambda k P d L n", positive=True)
r = sp.Rational(3, 2)
kA = 2 * sp.pi / sp.log(sp.sqrt(r))
kG = 4 / sp.log(r)
check("k_A equals 4 pi / ln(3/2)", sp.simplify(kA - 4 * sp.pi / sp.log(r)) == 0)
check("k_A / k_G = pi exactly", sp.simplify(kA / kG - sp.pi) == 0)
PA = sp.log(sp.sqrt(r))
PG = 2 * sp.pi / kG
check("log period P_G = pi * P_A", sp.simplify(PG - sp.pi * PA) == 0)
lamG = sp.exp(PG)
check("lambda_G = (3/2)^(pi/2) = lambda_A^pi",
      sp.simplify(sp.log(lamG) - sp.pi / 2 * sp.log(r)) == 0)
# cyclic frequency f = k / 2 pi
fA = kA / (2 * sp.pi)
check("k_G = 2 * (cyclic atomic frequency)", sp.simplify(kG - 2 * fA) == 0)
# coordinate exponent: an oscillation cos(k ln X) read in ln(X^d) has frequency k/d
check("k_G is the atomic frequency read in ln(M^d) with d = pi",
      sp.simplify(kA / sp.pi - kG) == 0)
# phase per atomic step: theta_G = k_G * ln(lambda_A) * j
check("gravitational phase advances exactly 2 rad per atomic step",
      sp.simplify(kG * sp.log(sp.sqrt(r)) - 2) == 0)
check("atomic phase advances exactly 2 pi rad per atomic step",
      sp.simplify(kA * sp.log(sp.sqrt(r)) - 2 * sp.pi) == 0)

# ---------------------------------------------------------------- numerics
vals = {
    "lambda_A": f(LAMBDA_A), "k_A": f(K_A), "k_G": f(K_G),
    "lambda_G_hypothesis": f(mp.exp(2 * mp.pi / K_G)),
    "P_A": f(mp.log(LAMBDA_A)), "P_G": f(2 * mp.pi / K_G),
    "observed_ratio": f(RATIO_OBS), "observed_ratio_over_pi": f(RATIO_OBS / mp.pi),
    "nist_vs_k_A_rel": f(K_NIST / K_A - 1, 8), "gwtc_vs_k_G_rel": f(K_GWTC / K_G - 1, 8),
    "lambda_nist_vs_sqrt_3_2_rel": f(LAMBDA_NIST / LAMBDA_A - 1, 8),
    "lambda_gwtc_vs_hyp_rel": f(LAMBDA_GWTC / mp.exp(2 * mp.pi / K_G) - 1, 8),
}
check("k_A numeric 30.9924833557", abs(K_A - mp.mpf("30.9924833557")) < 1e-9)
check("k_G numeric 9.8652138495", abs(K_G - mp.mpf("9.8652138495")) < 1e-9)
check("observed ratio is k_NIST / k_GWTC", abs(K_NIST / K_GWTC - RATIO_OBS) < 1e-14)
check("observed ratio exceeds pi by 2.799%", abs(RATIO_OBS / mp.pi - 1 - mp.mpf("0.027993")) < 2e-6,
      RATIO_OBS / mp.pi - 1)

# pi-degree ledger: the power of pi carried by each quantity when all other
# factors are algebraic numbers or logarithms of algebraic numbers.
ledger = [
    ("spectral ladder ratio lambda (algebraic)", "log period ln(lambda)", 0, "k = 2 pi / ln(lambda)", 1),
    ("closure angle 2 pi q times a log pitch c", "log period 2 pi q c", 1, "k = 1/(q c)", 0),
    ("complex indicial exponent s + i nu (nu algebraic)", "log period 2 pi / nu", 1, "k = nu", 0),
    ("observable homogeneous of rational degree d", "multiplies P by d", 0, "k -> k/d", 0),
]
vals["pi_degree_ledger"] = [
    {"mechanism": a, "period": b, "pi_degree_of_period": c, "frequency": e, "pi_degree_of_frequency": g}
    for a, b, c, e, g in ledger
]
vals["requirement"] = ("k_A has pi degree 1 and k_G pi degree 0, so P_G must carry one more factor of pi "
                       "than P_A: one domain spectral, the other angle- or exponent-generated.")

# Counterexample to 'close to pi implies pi': a pi-free pair of mechanisms.
# The equal-mass non-spinning twin-remnant benchmark of PR 121 (general
# relativity, not WCT) gives k = 9.763204350247179 at step 2(1 - eps).
k_twin = mp.mpf("9.763204350247179")
step_twin = mp.exp(2 * mp.pi / k_twin)
ratio_twin = K_A / k_twin
vals["counterexample_twin_remnant"] = {
    "k_twin": f(k_twin), "step": f(step_twin, 10),
    "k_A_over_k_twin": f(ratio_twin, 12), "over_pi_minus_1": f(ratio_twin / mp.pi - 1, 6),
    "pi_degree": "both frequencies have pi degree 1, so their ratio ln(step)/ln(sqrt(3/2)) contains no pi",
}
check("pi-free mechanism pair lands within 1.1% of pi", abs(ratio_twin / mp.pi - 1) < 0.011)

dump("convention", vals)
write_checks("convention")
