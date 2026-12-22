"""Shared constants and helpers for the pi cross-scale investigation.

Frozen empirical values are comparison targets only. No calculation in this
directory uses them to choose a parameter.
"""

import json
from pathlib import Path

import mpmath as mp

mp.mp.dps = 50
HERE = Path(__file__).resolve().parent
RESULTS = HERE.parent / "results"
RESULTS.mkdir(exist_ok=True)

# Frozen comparison values (NIST PR 11, GWTC frozen V4, PR 122 ledger)
K_NIST = mp.mpf("31.3265306122449")
K_GWTC = mp.mpf("9.7")
LAMBDA_NIST = mp.mpf("1.2221000558845319")
LAMBDA_GWTC = mp.mpf("1.911237738099027")
RATIO_OBS = mp.mpf("3.229539238375763")

# Hypotheses under investigation (not inputs to any derivation)
LAMBDA_A = mp.sqrt(mp.mpf(3) / 2)
K_A = 4 * mp.pi / mp.log(mp.mpf(3) / 2)
K_G = 4 / mp.log(mp.mpf(3) / 2)

CHECKS = []


def check(name, condition, detail=""):
    CHECKS.append({"check": name, "pass": bool(condition), "detail": str(detail)})
    if not condition:
        raise AssertionError(f"{name}: {detail}")


def f(x, n=15):
    return mp.nstr(x, n)


def dump(name, obj):
    path = RESULTS / f"{name}.json"
    path.write_text(json.dumps(obj, indent=2, default=str) + "\n")
    return path


def write_checks(name):
    dump(f"{name}_checks", CHECKS)
    print(f"{name}: {sum(c['pass'] for c in CHECKS)}/{len(CHECKS)} checks passed")
