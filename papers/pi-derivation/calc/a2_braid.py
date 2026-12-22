"""Section 4E: A2, Weyl group, braid group, (2,3,6) angles, cubic invariant, 2/9.

Every angle produced by the A2/Weyl/braid/hexagonal structures is a rational
multiple of pi; every gain is an algebraic number. Hence phases close in
rational fractions of 2 pi and log scales are logs of algebraic numbers: no
operator here maps a spectral log period to pi times itself.
"""

import sympy as sp
import mpmath as mp

from common import check, dump, f, write_checks

out = {}
u = sp.Matrix([1, 1, 1])
mu = [sp.Matrix([2, -1, -1]) / 3, sp.Matrix([-1, 2, -1]) / 3, sp.Matrix([-1, -1, 2]) / 3]
check("weights have squared norm 2/3", all(sp.simplify(m.dot(m) - sp.Rational(2, 3)) == 0 for m in mu))
roots = [mu[i] - mu[j] for i in range(3) for j in range(3) if i != j]
check("six roots of squared length 2", len(roots) == 6 and all(r.dot(r) == 2 for r in roots))
C = sp.Matrix([[2, -1], [-1, 2]])
check("Cartan eigenvalues 1 and 3", sorted(C.eigenvals().keys()) == [1, 3])
# Coxeter element s1 s2 acts on the plane as rotation by 2 pi / h, h = 3
cyc = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
evs = cyc.eigenvals()
check("Coxeter element eigenvalues are cube roots of unity", all(sp.simplify(e ** 3 - 1) == 0 for e in evs))
# Reduced Burau representation of B3 at t
t = sp.symbols("t")
s1 = sp.Matrix([[-t, 1], [0, 1]])
s2 = sp.Matrix([[1, 0], [t, -t]])
check("braid relation in reduced Burau", sp.simplify(s1 * s2 * s1 - s2 * s1 * s2) == sp.zeros(2))
cox = sp.simplify((s1 * s2) ** 3)
check("(s1 s2)^3 = t^3 I (full twist is central, phase t^3)", sp.simplify(cox - t ** 3 * sp.eye(2)) == sp.zeros(2))
out["algebraic_structures"] = {
    "weights": "||mu||^2 = 2/3", "roots": "6, squared length 2", "cartan": "eigenvalues 1, 3",
    "coxeter_rotation": "2 pi / 3", "burau_full_twist": "(s1 s2)^3 = t^3 I; at |t| = 1 a phase, at real t a gain t^3",
    "T_operator": "T^dagger T = 6, singular value sqrt 6 (algebraic)",
}
# (2,3,6) triangle: angles pi/p sum to pi, reciprocals sum to 1
ps = [2, 3, 6]
check("1/2 + 1/3 + 1/6 = 1", sum(sp.Rational(1, q) for q in ps) == 1)
check("pi/2 + pi/3 + pi/6 = pi", sp.simplify(sum(sp.pi / q for q in ps) - sp.pi) == 0)
out["triangle_236"] = ("The ratio (angle sum)/(reciprocal sum) equals pi for every triangle group, by definition "
                       "of the vertex angle pi/p. It converts 'fraction of a half turn' into radians. Using it "
                       "between two physical domains would require one domain to count in half-turn fractions "
                       "and the other in radians: the same unit mismatch as k_G = 2/ln(lambda_A).")
# Fibonacci recurrence (manuscript Eqs. 66-71): log ratio tends to the golden ratio (algebraic)
A = [None, sp.Integer(2), sp.Integer(3)]
for k_ in range(3, 25):
    A.append(A[-1] * A[-2])
lr = [mp.log(int(A[k_ + 1])) / mp.log(int(A[k_])) for k_ in (10, 20, 23)]
phi = (1 + mp.sqrt(5)) / 2
check("ln A_{n+1}/ln A_n -> golden ratio", abs(lr[-1] - phi) < 1e-8, lr[-1] - phi)
out["fibonacci"] = {"limit": "(1+sqrt 5)/2 (algebraic)", "n24_value": f(lr[-1], 15)}
# Cubic invariant and phase lock (Eqs. 100-117)
out["cubic_invariant"] = {
    "C3_at_2_over_9": f(mp.cos(mp.mpf(2) / 3), 15), "C3_at_1_over_3": f(mp.cos(1), 15),
    "2_over_9_is_rational_multiple_of_pi": "no: 2/9 = q pi would make pi rational",
    "reading": ("delta_lock = f_p ||mu||^2 is a pure number read in radians (manuscript Remark after Eq. 114). "
                "It is the same category of statement as k_G ln(lambda_A) = 2. With the saturated poloidal "
                "fraction of R14 (12)/(115) at s = 1/2, f_p = 1/2 and the product is 1/3, not 2/9."),
}
check("f_p ||mu||^2 = 2/9 only with f_p = 1/3", sp.Rational(1, 3) * sp.Rational(2, 3) == sp.Rational(2, 9))
check("saturated f_p = 1/2 gives 1/3", sp.Rational(1, 2) * sp.Rational(2, 3) == sp.Rational(1, 3))

dump("a2_braid", out)
write_checks("a2_braid")
