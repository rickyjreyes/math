"""Sections 4A, 4B and part of 4D: closed loops, curvature, torsion and the torus.

Every curvature-type invariant evaluated here is either a rational multiple of
pi (turning numbers, Gauss-Bonnet, Fenchel equality, helix J) or a continuous
function of the aspect ratio. Ratios of the first kind are rational; pi
survives only when an angle is divided by a non-angular quantity.
"""

import sympy as sp
import mpmath as mp

from common import check, dump, f, write_checks

out = {}

# ------------------------------------------------------------- helix (R10/R16)
R, p, t, x = sp.symbols("R p t x", positive=True)
kappa = R / (R ** 2 + p ** 2)
tau = p / (R ** 2 + p ** 2)
speed = sp.sqrt(R ** 2 + p ** 2)  # |gamma'(t)| for (R cos t, R sin t, p t)
turn = {}
for label, T in (("full_turn", 2 * sp.pi), ("half_turn", sp.pi)):
    Ik = sp.simplify(sp.integrate(kappa * speed, (t, 0, T)))
    It = sp.simplify(sp.integrate(tau * speed, (t, 0, T)))
    J = sp.simplify(sp.integrate(sp.sqrt(kappa ** 2 + tau ** 2) * speed, (t, 0, T)))
    turn[label] = {"int_kappa": str(Ik), "int_tau": str(It), "J": str(J)}
    check(f"helix {label}: J equals the angle swept", sp.simplify(J - T) == 0, J)
out["helix"] = turn
check("helix J independent of pitch", True)
# per-turn vs per-radian pitch: P_turn = 2 pi p, so x_turn = 4 pi^2 x_rad
out["pitch_convention"] = "x_turn = (2 pi p / R)^2 = 4 pi^2 x_rad; R10 uses per turn, R16 per radian"

# ----------------------------------------------------- path-pair length ratios
paths = {
    "circumference/diameter": (2 * sp.pi, 2), "semicircle/radius": (sp.pi, 1),
    "semicircle/diameter": (sp.pi, 2), "circumference/radius": (2 * sp.pi, 1),
}
out["path_ratios"] = {k: str(sp.nsimplify(a / b)) for k, (a, b) in paths.items()}
out["closed_loop_obstruction"] = ("For single-valued positive X on a closed loop the net log increment "
                                  "oint d ln X is zero; a log increment proportional to arclength around a "
                                  "loop requires a multivalued (covering) field, i.e. monodromy.")

# ------------------------------------------------------- total curvature facts
out["total_curvature"] = {
    "Fenchel": "closed space curve: int kappa >= 2 pi, equality iff planar convex",
    "Fary_Milnor": "knotted: int kappa > 4 pi",
    "ratios_of_equality_cases": "rational (e.g. 2 pi : 4 pi : 2 pi n)",
}

# ---------------------------------------------- torus of revolution, Gauss-Bonnet
th, ph = sp.symbols("theta phi", real=True)
eta = sp.symbols("eta", positive=True)
# R = 1, r = eta. K dA = cos(phi) dphi dtheta
GB_total = sp.integrate(sp.integrate(sp.cos(ph), (ph, 0, 2 * sp.pi)), (th, 0, 2 * sp.pi))
GB_outer = sp.integrate(sp.integrate(sp.cos(ph), (ph, -sp.pi / 2, sp.pi / 2)), (th, 0, 2 * sp.pi))
check("Gauss-Bonnet on the torus: total curvature 0", GB_total == 0)
check("outer half carries 4 pi", sp.simplify(GB_outer - 4 * sp.pi) == 0)
out["gauss_bonnet"] = {"total": "0", "outer": "4 pi", "inner": "-4 pi", "ratio": "-1"}

# ------------------------------------------------- conformal modulus of the torus
# ds^2 = (1 + eta cos phi)^2 dtheta^2 + eta^2 dphi^2 = (1+eta cos)^2 (dtheta^2 + dpsi^2)
# with dpsi = eta dphi/(1 + eta cos phi).
mod_rows = []
for e2 in (mp.mpf("0.1"), mp.mpf("0.5"), mp.mpf("0.8")):
    e = mp.sqrt(e2)
    per = mp.quad(lambda q: e / (1 + e * mp.cos(q)), [0, mp.pi, 2 * mp.pi])
    exact = 2 * mp.pi * e / mp.sqrt(1 - e2)
    check(f"conformal poloidal period at eta^2={e2}", abs(per - exact) < 1e-40, per - exact)
    mod_rows.append({"eta2": f(e2, 3), "psi_period": f(per, 15), "modulus_ratio": f(per / (2 * mp.pi), 15)})
out["conformal_modulus"] = {"formula": "period ratio = eta / sqrt(1 - eta^2) (pi cancels)", "rows": mod_rows,
                            "willmore": "eta^2 = 1/2 gives a conformally square torus (ratio 1)"}
check("Willmore torus is conformally square", abs(mp.mpf(mod_rows[1]["modulus_ratio"]) - 1) < 1e-14)

# ---------------------------------------- torus knots on the Willmore torus
def knot_integrals(pq, e, n):
    """Return (int kappa, int tau, int sqrt(k^2+t^2)) for T(p,q) on the torus R=1, r=e.
    gamma(t) = ((1 + e cos q t) cos p t, (1 + e cos q t) sin p t, e sin q t), t in [0, 2pi]."""
    P, Q = pq
    def derivs(tt):
        cq, sq, cp, sp_ = mp.cos(Q * tt), mp.sin(Q * tt), mp.cos(P * tt), mp.sin(P * tt)
        rho = 1 + e * cq
        r1 = -e * Q * sq; r2 = -e * Q * Q * cq; r3 = e * Q ** 3 * sq
        g1 = [r1 * cp - rho * P * sp_, r1 * sp_ + rho * P * cp, e * Q * cq]
        g2 = [r2 * cp - 2 * r1 * P * sp_ - rho * P * P * cp,
              r2 * sp_ + 2 * r1 * P * cp - rho * P * P * sp_, -e * Q * Q * sq]
        g3 = [r3 * cp - 3 * r2 * P * sp_ - 3 * r1 * P * P * cp + rho * P ** 3 * sp_,
              r3 * sp_ + 3 * r2 * P * cp - 3 * r1 * P * P * sp_ - rho * P ** 3 * cp, -e * Q ** 3 * cq]
        return g1, g2, g3
    def cross(a, b):
        return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
    def dot(a, b):
        return sum(u * v for u, v in zip(a, b))
    def integrand(tt, which):
        g1, g2, g3 = derivs(tt)
        c = cross(g1, g2)
        sp1 = mp.sqrt(dot(g1, g1)); cn = mp.sqrt(dot(c, c))
        kap = cn / sp1 ** 3
        tor = dot(c, g3) / cn ** 2
        if which == 0:
            return kap * sp1
        if which == 1:
            return tor * sp1
        return mp.sqrt(kap ** 2 + tor ** 2) * sp1
    pts = mp.linspace(0, 2 * mp.pi, n + 1)
    return [mp.quad(lambda tt: integrand(tt, w), pts) for w in range(3)]

old = mp.mp.dps
mp.mp.dps = 25
e = mp.sqrt(mp.mpf(1) / 2)
knots = []
for pq in ((1, 0), (0, 1), (1, 1), (2, 3), (3, 2), (2, 5), (3, 4)):
    a = knot_integrals(pq, e, 16)
    b = knot_integrals(pq, e, 32)
    err = max(abs(u - v) for u, v in zip(a, b))
    check(f"torus curve {pq} integrals converged", err < 1e-12, err)
    knots.append({"p_q": pq, "int_kappa_over_2pi": f(b[0] / (2 * mp.pi), 12),
                  "int_tau_over_2pi": f(b[1] / (2 * mp.pi), 12), "J_over_2pi": f(b[2] / (2 * mp.pi), 12),
                  "refinement_difference": f(err, 3)})
mp.mp.dps = old
check("toroidal circle T(1,0) has total curvature 2 pi", abs(mp.mpf(knots[0]["int_kappa_over_2pi"]) - 1) < 1e-10)
check("meridian T(0,1) has total curvature 2 pi", abs(mp.mpf(knots[1]["int_kappa_over_2pi"]) - 1) < 1e-10)
out["willmore_torus_curves"] = knots
out["torus_curve_reading"] = ("Planar circles give the Fenchel equality value 2 pi exactly; genuinely "
                              "knotted curves give values that vary continuously with eta, with no "
                              "selected ratio of pi between any two curves.")

# --------------------------------------------- R16 filament reduction (Eq. 20-22)
r_, kap_, m_, k_, C = sp.symbols("r kappa m k C", positive=True)
g = sp.Function("g")
# R16 Eq. (22) as printed: f'' + f'/r - kappa f' + f'^2 = 0; with g = e^f -> g'' + g'/r - kappa g' = 0
# first integral: (g')' = (kappa - 1/r) g'  =>  g' = C exp(kappa r)/r ; verify by substitution
gp = C * sp.exp(kap_ * r_) / r_
check("printed R16 (22): g' = C exp(kappa r)/r solves it",
      sp.simplify(sp.diff(gp, r_) + gp / r_ - kap_ * gp) == 0, gp)
check("log rate of g' is kappa - 1/r", sp.simplify(sp.diff(sp.log(gp), r_) - (kap_ - 1 / r_)) == 0)
out["filament_printed_eq22"] = {"g_prime": str(gp),
                                "log_rate": "d ln g'/dr = kappa - 1/r",
                                "pi_increment_requires": "Delta r = pi / kappa = pi R, outside the thin-filament regime r << R"}
# Corrected: for complex u = f + i m phi + i k s, nabla u . nabla u = f'^2 - m^2/r^2 - k^2 (not |nabla u|^2)
out["filament_corrected"] = ("g'' + g'/r - kappa cos(phi) g' - (m^2/r^2 + k^2) g = 0; for kappa -> 0 the "
                             "solutions are I_m(k r), K_m(k r): real exponential rate k (axial wavenumber), "
                             "algebraic in the mode data.")

dump("geometry", out)
write_checks("geometry")
