"""Reconstruct the original WCT harmonic-subharmonic map and separate its parts.

Inputs (vendored, hashes checked):
  calc/vendor_map_functions.py   lines 1-66 of geometry_of_resonance/SM_Spectrum/_map.py
                                 (identical to mass/_map.py), the mass functions and
                                 stored coefficients, byte for byte.
  data/harmonic_subharmonic_mass_map.csv
                                 the CSV archived with Zenodo record 15644222
                                 (The Geometry of Resonance, 2025-04-22).

No coefficient is refitted and no particle is relabelled. Everything here reads the
original construction and reports what it contains.
"""

import hashlib
import json
import math
import os
import sys
from fractions import Fraction

import numpy as np
import pandas as pd

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

SHA_VENDOR = "032c0d76e077893317e60f281097741be337e0d9118c308c2bb02ba3b892bd6f"
SHA_CSV = "a115ba987bc9c13d93f80ed6492edd0d602297bca1951742c8208945df17d821"


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


assert sha(os.path.join(HERE, "vendor_map_functions.py")) == SHA_VENDOR
assert sha(os.path.join(ROOT, "data", "harmonic_subharmonic_mass_map.csv")) == SHA_CSV
import vendor_map_functions as om  # noqa: E402

LIGHT = [0, 1, 2, 3]
MIDDLE = [12, 19, 53, 73, 91]
DEPTH = 6  # `subharmonic_depth = 6` in _map.py; manuscript eq. (401) "k in {1..k_max}"

# The SM reference dictionary of _map.py (lines 68-81), used there for nearest-mass labels.
SM = {"Electron": 0.511, "Up Quark": 2.2, "Down Quark": 4.7, "Strange Quark": 95,
      "Charm Quark": 1275, "Bottom Quark": 4180, "Top Quark": 173000, "Muon": 105.7,
      "Tau": 1777, "W Boson": 80379, "Z Boson": 91188, "Higgs": 125100}

# Manuscript Table 13 (n, k, printed mass in MeV).
TABLE13 = [(1, 1, 0.5116), (2, 1, 2.1995), (5, 3, 4.8527), (12, 1, 106.3806), (19, 1, 94.8144),
           (53, 1, 1278.3631), (73, 1, 3468.5474), (91, 1, 1773.0790), (95, 1, 80565.1516),
           (96, 1, 91165.4838), (106, 1, 175364.6779), (123, 1, 125094.8931)]


def route(h):
    """The sector routing of _map.py, by float membership of h = n/k."""
    if h in LIGHT:
        return "light"
    if h in MIDDLE:
        return "middle"
    return "heavy"


def mass(h):
    r = route(h)
    if r == "light":
        return float(om.wct_mass_light(h, om.light_params))
    if r == "middle":
        return float(om.wct_mass_middle(h, om.middle_params))
    return float(om.wct_mass_heavy(h, om.heavy_params, om.light_params))


def grid(nmax, depth):
    rows = []
    for n in range(1, nmax + 1):
        for k in range(1, depth + 1):
            h = n / k
            if h < 1:
                continue
            rows.append((n, k, h, mass(h)))
    return rows


def topo(n):
    """Delta_topo / beta of the original map at an integer index, as in the code."""
    return ((n % 3) - 1) * (-1) ** int(n)


def main():
    out = {}
    # 1. Reproduce the archived CSV from the GitHub functions.
    d = pd.read_csv(os.path.join(ROOT, "data", "harmonic_subharmonic_mass_map.csv"))
    nmax = int(d["Harmonic (n)"].max())
    pred = np.array([mass(n / k) for n, k in zip(d["Harmonic (n)"], d["Subharmonic (k)"])])
    rel = np.abs(pred / d["Predicted Mass (MeV)"].to_numpy() - 1)
    out["csv_rows"] = int(len(d))
    out["csv_nmax"] = nmax
    out["csv_kmax"] = int(d["Subharmonic (k)"].max())
    out["csv_max_rel_diff"] = float(rel.max())

    # 2. Redundancy: the mass is a function of h = n/k only.
    hs = [Fraction(int(n), int(k)) for n, k in zip(d["Harmonic (n)"], d["Subharmonic (k)"])]
    out["csv_distinct_h"] = len(set(hs))
    out["csv_duplicate_rows"] = len(hs) - len(set(hs))
    reduced_den = [h.denominator for h in set(hs)]
    out["distinct_h_by_reduced_denominator"] = {str(q): reduced_den.count(q) for q in range(1, DEPTH + 1)}

    # 3. Routing: which indices reach which fitted sector.
    rt = {"light": [], "middle": [], "heavy": []}
    for h in sorted(set(hs)):
        rt[route(float(h))].append(h)
    out["routing_counts"] = {k: len(v) for k, v in rt.items()}
    out["routing_light_h"] = [str(h) for h in rt["light"]]
    out["routing_middle_h"] = [str(h) for h in rt["middle"]]
    out["noninteger_h_in_light_or_middle"] = sum(1 for k in ("light", "middle") for h in rt[k] if h.denominator != 1)

    # 4. Table 13: which entries use a subharmonic; reproduce the printed masses.
    t13 = []
    for n, k, printed in TABLE13:
        m = mass(n / k)
        t13.append({"n": n, "k": k, "h": str(Fraction(n, k)), "route": route(n / k),
                    "mass": m, "printed": printed, "agrees_4dp": abs(m - printed) < 6e-5})
    out["table13"] = t13
    out["table13_entries_with_k_gt_1"] = [(r["n"], r["k"]) for r in t13 if r["k"] > 1]
    out["table13_max_k"] = max(r["k"] for r in t13)

    # 5. Depth diagnostic: the nearest-mass labels of _map.py at each depth.
    #    This is the original labelling rule applied unchanged, not a new fit.
    depth_rows = []
    for D in range(1, 13):
        g = grid(123, D)
        ms = np.array([r[3] for r in g])
        labels = {}
        for name, target in SM.items():
            i = int(np.argmin(np.abs(ms - target)))
            labels[name] = {"n": g[i][0], "k": g[i][1], "rel_err": float(ms[i] / target - 1)}
        depth_rows.append({"depth": D, "modes": len(g), "distinct_h": len({Fraction(r[0], r[1]) for r in g}),
                           "labels": labels,
                           "median_abs_rel_err": float(np.median([abs(v["rel_err"]) for v in labels.values()]))})
    out["depth_diagnostic"] = depth_rows
    base = depth_rows[2]["labels"]
    out["labels_unchanged_from_depth_3_to_6"] = all(
        abs(depth_rows[D - 1]["labels"][p]["rel_err"] - base[p]["rel_err"]) < 1e-12 for D in (4, 5, 6) for p in SM)
    out["down_quark_rel_err_by_depth"] = {r["depth"]: r["labels"]["Down Quark"]["rel_err"] for r in depth_rows}

    # 6. The sixfold structure that is in the original map: Delta_topo.
    vals = [topo(n) for n in range(12)]
    out["topo_values_0_11"] = vals
    out["topo_period_6"] = all(topo(n + 6) == topo(n) for n in range(200))
    out["topo_antiperiod_3"] = all(topo(n + 3) == -topo(n) for n in range(200))
    char = [2 / math.sqrt(3) * math.sin(math.pi * (n - 1) / 3) for n in range(200)]
    out["topo_equals_sixth_root_character"] = max(abs(char[n] - topo(n)) for n in range(200)) < 1e-12
    #    At a subharmonic index the code evaluates (h % 3 - 1) * (-1)**int(h): not a Z6 function.
    sub = [(n, k, ((n / k) % 3 - 1) * (-1) ** int(n / k)) for n in range(1, 25) for k in (2, 3, 4, 5, 6)
           if n % k and n / k >= 1]
    out["topo_at_subharmonics_values"] = sorted({round(v, 6) for _, _, v in sub})[:12]
    out["topo_at_subharmonics_not_in_Z6_image"] = sum(1 for _, _, v in sub if round(v, 9) not in (-1.0, 0.0, 1.0))
    out["topo_at_subharmonics_count"] = len(sub)

    # 7. Dynamic range of the harmonic base term n/(n+1) against the fitted corrections.
    g = grid(123, DEPTH)
    m0 = float(om.light_params[0])
    out["m0"] = m0
    out["base_term_range_MeV"] = [0.5 * m0, m0]
    out["predicted_mass_range_MeV"] = [min(r[3] for r in g), max(r[3] for r in g)]
    out["modes"] = len(g)
    out["modes_clipped_at_floor"] = sum(1 for r in g if r[3] <= 1e-6)
    out["modes_above_m0"] = sum(1 for r in g if r[3] > m0)
    out["sm_targets_above_m0"] = sum(1 for v in SM.values() if v > m0)

    # 8. Rotation orders: depth {1..6} versus lattice and hexagonal orders.
    out["depth_set"] = list(range(1, DEPTH + 1))
    out["crystallographic_orders"] = [1, 2, 3, 4, 6]
    out["hexagonal_A2_orders_divisors_of_6"] = [q for q in range(1, 7) if 6 % q == 0]
    out["depth_members_not_lattice_orders"] = [q for q in range(1, 7) if q not in (1, 2, 3, 4, 6)]
    out["depth_members_not_hexagonal_orders"] = [q for q in range(1, 7) if 6 % q]

    checks = {
        "csv reproduced from GitHub functions (rel < 1e-9)": out["csv_max_rel_diff"] < 1e-9,
        "885 rows but 559 distinct modes": out["csv_rows"] == 885 and out["csv_distinct_h"] == 559,
        "no subharmonic reaches the light or middle sector": out["noninteger_h_in_light_or_middle"] == 0,
        "Table 13 reproduced to 4 dp": all(r["agrees_4dp"] for r in t13),
        "only Table 13 entry with k > 1 is (5,3)": out["table13_entries_with_k_gt_1"] == [(5, 3)],
        "nearest-mass labels identical for depths 3-6": out["labels_unchanged_from_depth_3_to_6"],
        "Delta_topo has period 6 and antiperiod 3": out["topo_period_6"] and out["topo_antiperiod_3"],
        "Delta_topo equals (2/sqrt3) sin(pi(n-1)/3)": out["topo_equals_sixth_root_character"],
        "depth set contains 5, not a lattice rotation order": out["depth_members_not_lattice_orders"] == [5],
    }
    out["checks"] = checks
    with open(os.path.join(ROOT, "results", "reconstruction.json"), "w") as fh:
        json.dump(out, fh, indent=1, sort_keys=True, default=str)
    for k, v in checks.items():
        print(("PASS " if v else "FAIL ") + k)
    if not all(checks.values()):
        sys.exit(1)
    return out


if __name__ == "__main__":
    main()
