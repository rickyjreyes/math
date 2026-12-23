"""Measure the 17 previously investigated spectra (Fe II + the 16 of NIST PR 12).

Not run in CI: it needs a checkout of rickyjreyes/NIST with the PR 12 branch
(claude/blissful-johnson-l1a1t4) available. It writes results/spectra_inventory.csv,
which every other script in this directory reads. Input SHA-256 values are recorded
so the CSV can be audited against the exact files.

    NIST_REPO=/path/to/NIST NIST_EXPANDED=/path/to/validation/expanded_spectra \
        python3 calc/measure_spectra.py

Per spectrum and binning (120/160/200) with the unchanged canonical scanner:
  k_best           maximum of dDelta(k) on the frozen 2,500-point grid [0.5, 80]
  sigma_k          quasi-likelihood 68% half-width: the contiguous k range around the
                   maximum where dDelta >= max - phi_hat, phi_hat = Pearson dispersion
                   of the harmonic model at k_best (overdispersion-scaled profile)
  A, phi           log mu = log B + c + d z + A cos(k ell + phi), ell = ln(sigma / cm^-1)
Cox p-values, power and adequacy are copied from the PR 12 result JSON files
(not recomputed here).
"""

import hashlib
import json
import math
import os
import sys
from pathlib import Path

import numpy as np
import pandas as pd

NIST = Path(os.environ["NIST_REPO"])
EXP = Path(os.environ["NIST_EXPANDED"])
sys.path[:0] = [str(NIST / "scripts"), str(NIST / "validation" / "extreme_tail_20m")]
import etv  # noqa: E402

canon = etv.canon
OUT = Path(__file__).resolve().parents[1] / "results"
OUT.mkdir(exist_ok=True)

IONS = {"Fe_II": ("Fe", 2), "Fe_I": ("Fe", 1), "Fe_III": ("Fe", 3), "Cr_I": ("Cr", 1), "Ti_I": ("Ti", 1),
        "Ti_II": ("Ti", 2), "Cr_II": ("Cr", 2), "Mn_II": ("Mn", 2), "Co_II": ("Co", 2),
        "Sc_I": None, "V_I": None, "V_II": None, "Hf_I": None, "W_I": None, "W_II": None, "Th_I": None, "Th_II": None}


def source(name):
    spec = IONS[name]
    return (NIST / "data" / f"{spec[0]}_lines.csv") if spec else (EXP / "nist" / f"{name}.csv")


def load(name):
    spec = IONS[name]
    raw = canon.read_nist_csv(source(name))
    return canon.clean_lines(raw, ion=None if spec is None else type(etv.ION)(spec[1]))


def fit(r, k):
    X0 = canon.design_poly(r.ell, etv.DEGREE)
    X1 = np.column_stack([X0, np.cos(k * r.ell), np.sin(k * r.ell)])
    beta, D1, mu1 = canon.fit_poisson_loglinear(r.y, r.baseline, X1)
    a, b = beta[-2], beta[-1]
    disp = float(np.sum((r.y - mu1) ** 2 / mu1) / (len(r.y) - X1.shape[1]))
    return math.hypot(a, b), math.atan2(-b, a), disp


rows = []
for name in IONS:
    L = load(name)
    js = json.loads((EXP / "results" / f"{name}.json").read_text())
    for bi, bins in enumerate(etv.BINS):
        r = etv.Resolution(L, bins)
        scan, best, _ = canon.scan_k(r.ell, r.y, r.baseline, etv.K_GRID, etv.DEGREE)
        k = scan.k.to_numpy()
        d = scan.deltaD.to_numpy()
        i = int(np.argmax(d))
        assert abs(k[i] - js["best_k"][bi]) < 1e-9, (name, bins, k[i], js["best_k"][bi])
        A, phi, disp = fit(r, k[i])
        cut = d[i] - disp
        lo = i
        while lo > 0 and d[lo - 1] >= cut:
            lo -= 1
        hi = i
        while hi < len(d) - 1 and d[hi + 1] >= cut:
            hi += 1
        # second-highest separated local maximum (multimodality)
        loc = [j for j in range(1, len(d) - 1) if d[j] >= d[j - 1] and d[j] >= d[j + 1] and abs(k[j] - k[i]) > 1.0]
        j2 = max(loc, key=lambda j: d[j]) if loc else None
        rows.append({
            "spectrum": name, "bins": bins, "n_lines": len(L), "k_best": k[i], "deltaD_max": d[i],
            "k_lo": k[lo], "k_hi": k[hi], "sigma_k": max(0.5 * (k[hi] - k[lo]), 0.5 * (k[1] - k[0])),
            "dispersion": disp, "amplitude": A, "phase": phi,
            "k_second": k[j2] if j2 is not None else np.nan, "deltaD_second": d[j2] if j2 is not None else np.nan,
            "cox_p_any": js["cox"]["p_any"][bi], "cox_p_fixed_kref": js["cox"]["p_fixed"][bi],
            "power_cox": js.get("power_cox"), "adequacy_of_12": js.get("adequacy_of_12"),
            "source_sha256": hashlib.sha256(source(name).read_bytes()).hexdigest()[:16],
        })
        print(name, bins, round(k[i], 3), "±", round(rows[-1]["sigma_k"], 3), "p_cox", js["cox"]["p_any"][bi], flush=True)

pd.DataFrame(rows).to_csv(OUT / "spectra_inventory.csv", index=False, float_format="%.10g")
print("wrote", OUT / "spectra_inventory.csv")
