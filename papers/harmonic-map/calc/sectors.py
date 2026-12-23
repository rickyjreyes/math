"""Double-cover (spin-structure) sectors of the conditional flat torus N = a^2 + 2b^2.

On a torus each cycle can carry a periodic (P) or an antiperiodic (A) field.
Antiperiodic in a cycle means half-integer wavenumbers there, so in units of
one quarter of the TORUS.md eigenvalue scale

    4N = (2a + s_a)^2 + 2 (2b + s_b)^2,     s = 0 (P) or 1 (A).

All four sectors together are the spectrum of the doubly covered torus,
4N = A^2 + 2B^2 over all integers (A, B), split by the parities of A and B.

This script computes the sector spectra (target-blind mathematics), then, as a
separate and explicitly retrospective step, compares the lowest transition of each
sector with the historical frequencies. The GWTC value 11/3 was known from PR 124
before this computation, so no agreement here is a prediction.
"""

import json
import math
import os
import sys
from collections import Counter
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "..", "fractional-root", "calc"))
import frozen  # noqa: E402  (PR 124 frozen widths, unchanged)

SECTORS = {"PP": (0, 0), "AP": (1, 0), "PA": (0, 1), "AA": (1, 1)}
LMAX = 400  # in units of 4N

# Historical targets: validation only, never inputs.
FE_K, FE_SIGMA = 31.326530612, 0.1590636255   # NIST Fe II, 160 bins (PR 124 inventory)
GWTC_K, GWTC_SIGMA = frozen.K_GWTC, frozen.SIGMA_K_GWTC
CMS_K = 7.025825826                           # no formal frequency uncertainty in the source records
LHCB_K = 3.512912913                          # transferred CMS/2; not an independent measurement


def levels(sa, sb, lmax=LMAX):
    c = Counter()
    r = int(math.isqrt(lmax)) + 2
    for A in range(-r, r + 1):
        if (A - sa) % 2:
            continue
        for B in range(-r, r + 1):
            if (B - sb) % 2:
                continue
            v = A * A + 2 * B * B
            if v <= lmax:
                c[v] += 1
    return dict(sorted(c.items()))


def kval(r):
    return 4 * math.pi / math.log(r)


def window_prob(centres, sigma, lo=frozen.K_RANGE_NULL[0], hi=frozen.K_RANGE_NULL[1]):
    """P(log-uniform k on [lo, hi] lies within 2 sigma of some centre)."""
    ivs = sorted((max(lo, c - 2 * sigma), min(hi, c + 2 * sigma)) for c in centres if c + 2 * sigma > lo and c - 2 * sigma < hi)
    tot, cur = 0.0, None
    for a, b in ivs:
        if cur and a <= cur[1]:
            cur = (cur[0], max(cur[1], b))
        else:
            if cur:
                tot += math.log(cur[1] / cur[0])
            cur = (a, b)
    if cur:
        tot += math.log(cur[1] / cur[0])
    return tot / math.log(hi / lo)


def h6(x, depth=6):
    """Nearest rational n/j with j <= depth."""
    best = None
    for j in range(1, depth + 1):
        n = round(x * j)
        if n < 1:
            continue
        d = abs(x - n / j)
        if best is None or d < best[0]:
            best = (d, Fraction(n, j))
    return best


def h6_chance(x, depth=6, lo=1.0, hi=5.0, ngrid=400001):
    """Fraction of a uniform ratio on [lo, hi] at least as close to H_depth as x is."""
    d0 = h6(x, depth)[0]
    xs = np.linspace(lo, hi, ngrid)
    ds = np.full_like(xs, np.inf)
    for j in range(1, depth + 1):
        ds = np.minimum(ds, np.abs(xs - np.round(xs * j) / j))
    return float(np.mean(ds <= d0 + 1e-15))


def main():
    out = {"sectors": {}}
    union = Counter()
    for name, (sa, sb) in SECTORS.items():
        lv = levels(sa, sb)
        union.update(lv)
        nz = [v for v in lv if v > 0]
        g, e = nz[0], nz[1]
        out["sectors"][name] = {
            "first_levels_4N": nz[:6],
            "degeneracies": [lv[v] for v in nz[:6]],
            "zero_mode": 0 in lv,
            "ground_nonzero_4N": g,
            "first_excited_4N": e,
            "ground_ratio": str(Fraction(e, g)),
            "k_ground": kval(e / g),
            "residue": sorted({v % 8 for v in nz}),
        }
    dbl = Counter()
    r = int(math.isqrt(LMAX)) + 2
    for A in range(-r, r + 1):
        for B in range(-r, r + 1):
            v = A * A + 2 * B * B
            if v <= LMAX:
                dbl[v] += 1
    out["double_cover_equals_union_of_sectors"] = dict(dbl) == dict(union)
    out["sector_ground_energy_order_4N"] = {k: (0 if v["zero_mode"] else v["ground_nonzero_4N"]) for k, v in out["sectors"].items()}
    out["energy_minimum_sector"] = min(out["sector_ground_energy_order_4N"], key=out["sector_ground_energy_order_4N"].get)
    out["AA_lattice_points"] = {"3": [1, 1], "11": [3, 1], "note": "odd-odd points of A^2+2B^2, i.e. N(1/2,1/2) and N(3/2,1/2)"}

    # Retrospective comparison with historical targets.
    ks = {k: v["k_ground"] for k, v in out["sectors"].items()}
    targets = {"Fe II": (FE_K, FE_SIGMA), "GWTC": (GWTC_K, GWTC_SIGMA), "CMS": (CMS_K, None)}
    comp = {}
    for t, (k, s) in targets.items():
        row = {}
        for name, kc in ks.items():
            row[name] = {"k_sector": kc, "rel": k / kc - 1, "z": (k - kc) / s if s else None}
        near = min(row, key=lambda n: abs(row[n]["rel"]))
        comp[t] = {"by_sector": row, "nearest": near,
                   "hit_2sigma": bool(s and abs(row[near]["z"]) <= frozen.Z_HIT)}
    out["targets"] = comp
    out["lhcb_is_cms_over_2"] = abs(LHCB_K - CMS_K / 2) < 1e-9
    out["gwtc_z_AA_by_sigma"] = {str(s): (GWTC_K - ks["AA"]) / s for s in (GWTC_SIGMA,) + frozen.SIGMA_K_GWTC_ALT}

    # Look-elsewhere: chance a random k lands on a sector value, for the ground rule
    # and for the wider rule "any transition among the lowest three levels".
    ground = list(ks.values())
    wider = []
    for v in out["sectors"].values():
        l3 = v["first_levels_4N"][:3]
        wider += [kval(b / a) for i, a in enumerate(l3) for b in l3[i + 1:]]
    out["chance_ground_rule"] = {str(s): window_prob(ground, s) for s in (GWTC_SIGMA,) + frozen.SIGMA_K_GWTC_ALT}
    out["chance_lowest_three_rule"] = {str(s): window_prob(wider, s) for s in (GWTC_SIGMA,) + frozen.SIGMA_K_GWTC_ALT}
    out["wider_rule_k_values"] = sorted(wider)

    # Harmonic relation k = (n/j) k0 between historical frequencies.
    pairs = {"Fe II / GWTC": FE_K / GWTC_K, "Fe II / CMS": FE_K / CMS_K, "GWTC / CMS": GWTC_K / CMS_K}
    hr = {}
    for p, x in pairs.items():
        d, q = h6(x)
        hr[p] = {"ratio": x, "nearest_n_over_j": str(q), "abs_diff": d, "rel_diff": d / x,
                 "chance_as_close_uniform_1_5": h6_chance(x)}
    out["harmonic_ratio_test"] = hr
    out["branch_log_ratios"] = {
        "ln(11/3)/ln(3/2)": math.log(11 / 3) / math.log(1.5),
        "ln(6)/ln(3/2)": math.log(6) / math.log(1.5),
        "ln(6)/ln(11/3)": math.log(6) / math.log(11 / 3),
    }

    checks = {
        "double cover spectrum is the union of the four sectors": out["double_cover_equals_union_of_sectors"],
        "AA sector levels are 3 mod 8 and start 3, 11": out["sectors"]["AA"]["residue"] == [3] and out["sectors"]["AA"]["first_levels_4N"][:2] == [3, 11],
        "PA ground ratio 3, AP ground ratio 9, PP ratio 2": (out["sectors"]["PA"]["ground_ratio"], out["sectors"]["AP"]["ground_ratio"], out["sectors"]["PP"]["ground_ratio"]) == ("3", "9", "2"),
        "AA ground transition is 11/3": out["sectors"]["AA"]["ground_ratio"] == "11/3",
        "energy minimisation selects PP (zero mode)": out["energy_minimum_sector"] == "PP",
        "GWTC within 2 sigma of AA, for all frozen sigmas": all(abs(z) <= 2 for z in out["gwtc_z_AA_by_sigma"].values()),
        "Fe II matches no sector ground transition": not comp["Fe II"]["hit_2sigma"],
        "LHCb target is exactly CMS/2": out["lhcb_is_cms_over_2"],
    }
    out["checks"] = checks
    with open(os.path.join(ROOT, "results", "sectors.json"), "w") as fh:
        json.dump(out, fh, indent=1, sort_keys=True)
    for k, v in checks.items():
        print(("PASS " if v else "FAIL ") + k)
    if not all(checks.values()):
        sys.exit(1)
    return out


if __name__ == "__main__":
    main()
