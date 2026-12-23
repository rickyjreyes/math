"""Frozen definitions for the fractional-root investigation.

Every admissible set, mode-order cap, eligibility rule, branch width and null model is
fixed here, in one place, and was fixed before any statistic in branches.py was run.
The atomic inventory (results/spectra_inventory.csv) had already been measured, and the
two candidate assignments (Fe II <-> 3/2, GWTC <-> 11/3) were proposed after looking at
the data. That is why every result is retrospective and every hit is calibrated
against chance.
"""

import math

# ----------------------------------------------------------------- hypotheses (branch sets)
# Each set lists admissible squared ratios lambda^2 = N_j / N_i (> 1).
#
# H_CLE8   TORUS.md (math, research/internal-frequency-discovery): flat Willmore torus
#          eta^2 = 1/2, CLE8 mode N = 2 and the lowest longitudinal excitation in its
#          poloidal sector N = 3. The only step TORUS.md names. Its 2-adic bound allows one
#          upward step from CLE8, so powers are not admitted.
# H_P05    geometry_of_resonance P05 admissible scale set {sqrt2, sqrt3, sqrt(3/2), sqrt6,
#          2, 3, 6} (GEOMETRIC_SCALE_OPERATOR_AUDIT.md), read as lambda.
# H_OPEN   every ratio of represented norms of a^2 + 2 b^2 with N_i < N_j <= N_MAX: the
#          unrestricted spectrum this investigation was asked to test.
H_CLE8 = {(2, 3)}
P05_LAMBDA = [math.sqrt(2), math.sqrt(3), math.sqrt(1.5), math.sqrt(6), 2.0, 3.0, 6.0]
N_MAX_LEVELS = (6, 12, 27)        # frozen mode-order caps; 12 is the primary

# Alternative quadratic forms and an unrestricted control, at the same cap.
FORMS = {
    "a2+2b2": lambda a, b: a * a + 2 * b * b,
    "a2+b2": lambda a, b: a * a + b * b,
    "a2+3b2": lambda a, b: a * a + 3 * b * b,
    "a2+ab+b2": lambda a, b: a * a + a * b + b * b,
    "a2+5b2": lambda a, b: a * a + 5 * b * b,
    "all integers": None,                         # every N in 1..N_MAX (unrestricted rationals)
}

# ----------------------------------------------------------------- observations
# Eligibility (frozen): an atomic spectrum has a measurable characteristic frequency only if
# its best k agrees at all three binnings: max - min of k_best <= 2 * max(sigma_k).
# GWTC enters separately (different system, frozen external k, no scan).
K_GWTC = 9.7
SIGMA_K_GWTC = 0.166           # half the V3 scan step (120 points on [0.5, 40]); no formal error exists
SIGMA_K_GWTC_ALT = (0.094, 0.332)   # |V3 - V4| and one full V3 step, for sensitivity
PRIMARY_BINS = 160

# ----------------------------------------------------------------- matching and calibration
Z_HIT = 2.0                    # branch width: |ln lambda^2_obs - ln r| <= 2 sigma(ln lambda^2)
K_RANGE_NULL = (5.0, 80.0)     # continuous null: k log-uniform over the scanned range with lambda^2 < 12.4
N_MC = 200_000
SEED = 20261223


def lam2_of_k(k):
    """Squared recurrence from log-frequency: lambda = exp(2 pi / k)."""
    return math.exp(4 * math.pi / k)


def sigma_lnlam2(k, sigma_k):
    """Propagated uncertainty of ln lambda^2 = 4 pi / k."""
    return 4 * math.pi * sigma_k / k ** 2
