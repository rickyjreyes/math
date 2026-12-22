"""Section 4C: logarithmic curvature flow (Release 16) and real log increments.

1. Cole-Hopf: u = ln psi, u_t = Lap u + (grad u).(grad u)  <=>  psi_t = Lap psi.
   For complex psi the quadratic term is (grad u)^2, not |grad u|^2.
2. Stationary states are harmonic. Single-valued harmonic functions on a
   punctured plane have integer power exponents: no constant log frequency.
3. Analytic solutions z^(s + i nu) give d ln|psi| / d theta = -nu: an angle
   becomes a real log increment only through an imaginary exponent, and is
   single-valued only for nu = 0.
"""

import sympy as sp
import mpmath as mp

from common import K_G, check, dump, f, write_checks

out = {}
x, y, t = sp.symbols("x y t", real=True)
U = sp.Function("u")(x, y, t)
psi = sp.exp(U)
lap = lambda F: sp.diff(F, x, 2) + sp.diff(F, y, 2)
lhs = sp.simplify((sp.diff(psi, t) - lap(psi)) / psi)
rhs = sp.diff(U, t) - lap(U) - (sp.diff(U, x) ** 2 + sp.diff(U, y) ** 2)
check("Cole-Hopf identity with (grad u)^2", sp.simplify(lhs - rhs) == 0)
# complex u = a + i b: (grad u)^2 differs from |grad u|^2 by -2|grad b|^2 + 2 i grad a.grad b
a, b = sp.Function("a")(x, y), sp.Function("b")(x, y)
uc = a + sp.I * b
sq = sp.expand(sp.diff(uc, x) ** 2 + sp.diff(uc, y) ** 2)
ab2 = sp.diff(a, x) ** 2 + sp.diff(a, y) ** 2 + sp.diff(b, x) ** 2 + sp.diff(b, y) ** 2
check("(grad u)^2 != |grad u|^2 for complex u",
      sp.simplify(sp.expand(sq - ab2) + 2 * (sp.diff(b, x) ** 2 + sp.diff(b, y) ** 2)
                  - 2 * sp.I * (sp.diff(a, x) * sp.diff(b, x) + sp.diff(a, y) * sp.diff(b, y))) == 0)
out["cole_hopf"] = ("Exact for (grad u)^2. R16 Eqs. (6)-(8), (12) and (22) write |grad u|^2, valid only for "
                    "real positive psi. For the complex filament ansatz (21) the reduced equation gains "
                    "-m^2/r^2 - k^2.")

# Stationary: harmonic. Exponents of single-valued harmonic functions in the punctured plane.
r, th = sp.symbols("r theta", positive=True)
n = sp.symbols("n", integer=True)
p = sp.symbols("p")
polar_lap = lambda F: sp.diff(F, r, 2) + sp.diff(F, r) / r + sp.diff(F, th, 2) / r ** 2
expr = sp.simplify(polar_lap(r ** p * sp.cos(n * th)) / (r ** (p - 2) * sp.cos(n * th)))
check("r^p cos(n theta) harmonic iff p = +-n", set(sp.solve(sp.Eq(expr, 0), p)) == {n, -n}
      or set(sp.solve(sp.Eq(expr, 0), p)) == {-n, n}, expr)
out["harmonic_exponents"] = "single-valued harmonic functions: r^{+-n} e^{i n theta}, n integer, plus ln r"

# Analytic log-spiral solutions
s_, nu = sp.symbols("s nu", real=True)
Z = r * sp.exp(sp.I * th)
F_ = sp.exp((s_ + sp.I * nu) * (sp.log(r) + sp.I * th))
mod_log = sp.simplify(sp.re(sp.expand(sp.log(F_), force=True)))
mod_log = s_ * sp.log(r) - nu * th
check("ln|z^(s+i nu)| = s ln r - nu theta",
      sp.simplify(sp.re(sp.expand((s_ + sp.I * nu) * (sp.log(r) + sp.I * th))) - mod_log) == 0)
check("z^(s+i nu) is harmonic", sp.simplify(polar_lap(F_)) == 0)
out["log_spiral"] = {
    "radial_log_frequency": "nu", "angular_log_rate": "-nu per radian",
    "half_turn_log_increment": "pi nu", "full_turn_log_increment": "2 pi nu",
    "single_valued_only_if": "nu = 0 (and s integer)",
}

# Requirement for the hypothesis via this route: P_G = pi nu with P_A = ln sqrt(3/2) => nu = ln(3/2)/2
need_half = mp.log(mp.mpf(3) / 2) / 2
need_full = mp.log(mp.mpf(3) / 2) / 4
out["requirement"] = {
    "half_turn_nu": f(need_half, 15), "full_turn_nu": f(need_full, 15),
    "statement": ("The imaginary exponent would have to equal (1/2) ln(3/2) or (1/4) ln(3/2): a logarithm "
                  "of the atomic spectral ratio. By Hermite-Lindemann ln(3/2) is transcendental, so no "
                  "exponent defined by an algebraic indicial equation can equal it."),
}

# Integrated filament log increments (printed R16 Eq. 22): rate kappa - 1/r over [r0, r1]
kap = sp.symbols("kappa", positive=True)
r0, r1 = sp.symbols("r0 r1", positive=True)
inc = sp.integrate(kap - 1 / r, (r, r0, r1))
out["filament_increment"] = {"integral": str(sp.simplify(inc)),
                             "thin_filament_bound": "kappa (r1 - r0) <= kappa r_core << 1 for r_core << R",
                             "pi_requires": "kappa (r1 - r0) - ln(r1/r0) = pi"}

dump("log_domain", out)
write_checks("log_domain")
