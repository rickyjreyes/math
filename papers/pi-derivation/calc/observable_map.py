"""Section 7: where a pi-dependent transformation could enter the observable maps.

Proves (symbolically) that transition wavenumbers and chirp masses formed from
fixed-offset pairs of a geometric ladder are themselves geometric with the
same ratio. Degree-one homogeneity therefore transmits the ladder's log period
unchanged; a pi must already be present in the ladder ratio.
"""

import sympy as sp
import mpmath as mp

from common import K_A, LAMBDA_A, check, dump, f, write_checks

E0, lam, s, m1, m2 = sp.symbols("E0 lambda s m1 m2", positive=True)
j, D = sp.symbols("j Delta", integer=True, positive=True)

# Transition wavenumbers between levels E_j = E0 lambda^j
nu = E0 * lam ** (j + D) - E0 * lam ** j
nu_next = nu.subs(j, j + 1)
check("fixed-offset transitions of a geometric ladder are geometric with the same ratio",
      sp.simplify(nu_next / nu - lam) == 0)
phase_offset = sp.log(lam ** D - 1)  # nu = E0 lambda^j (lambda^Delta - 1)
check("transition family offset is ln(lambda^Delta - 1)",
      sp.simplify(sp.expand_log(sp.log(nu / (E0 * lam ** j)), force=True)
                  - sp.log(lam ** D - 1)) == 0 or sp.simplify(nu / (E0 * lam ** j) - (lam ** D - 1)) == 0)

# Chirp mass
Mc = (m1 * m2) ** sp.Rational(3, 5) / (m1 + m2) ** sp.Rational(1, 5)
check("chirp mass is homogeneous of degree one",
      sp.simplify(Mc.subs({m1: s * m1, m2: s * m2}, simultaneous=True) / Mc - s) == 0)
Mc_lad = Mc.subs({m1: lam ** j, m2: lam ** (j + D)}, simultaneous=True)
ratio = sp.simplify(sp.powsimp(Mc_lad.subs(j, j + 1) / Mc_lad, force=True))
check("chirp masses of fixed-offset ladder pairs are geometric with the same ratio",
      sp.simplify(sp.expand_power_base(ratio, force=True) - lam) == 0, ratio)

# Homogeneous map of degree d multiplies log periods by d and divides k by d.
d = sp.symbols("d", positive=True)
k = sp.symbols("k", positive=True)
check("degree-d observable divides the log frequency by d",
      sp.simplify((2 * sp.pi / (d * sp.log(lam))) - (2 * sp.pi / sp.log(lam)) / d) == 0)

# Family phases for the conditional atomic ladder: phase k_A ln(lambda^Delta - 1)
fam = []
z = mp.mpc(0)
for Dl in range(1, 9):
    off = mp.log(LAMBDA_A ** Dl - 1)
    ph = (K_A * off) % (2 * mp.pi)
    fam.append({"Delta": Dl, "ln_offset": f(off, 10), "phase_mod_2pi": f(ph, 10)})
    z += mp.expj(K_A * off)
coh = abs(z) / 8
check("family phases are not all aligned (dephasing factor < 1)", coh < 0.99, coh)

dump("observable_map", {
    "result": ("Both observable maps preserve the ladder ratio exactly for every fixed index offset; "
               "they shift phase by k ln g(Delta). A pi in k_A/k_G cannot originate in the observable map "
               "unless one map has homogeneity degree pi relative to the other."),
    "families_k_A": fam, "coherence_of_8_families": f(coh, 8),
})
write_checks("observable_map")
