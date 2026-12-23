"""Compare regenerated results with the archived copy (numeric tolerance 1e-9 relative)."""
import json
import math
import sys
from pathlib import Path

import pandas as pd

old, new = Path(sys.argv[1]), Path(sys.argv[2])
TOL = 1e-9


def same(a, b):
    if isinstance(a, float) or isinstance(b, float):
        if isinstance(a, (int, float)) and isinstance(b, (int, float)):
            return (math.isnan(a) and math.isnan(b)) or abs(a - b) <= TOL * max(1.0, abs(a), abs(b))
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b


bad = []
for f in sorted(old.iterdir()):
    g = new / f.name
    if f.suffix == ".json":
        ok = same(json.loads(f.read_text()), json.loads(g.read_text()))
    elif f.suffix == ".csv":
        A, B = pd.read_csv(f), pd.read_csv(g)
        ok = list(A.columns) == list(B.columns) and A.shape == B.shape and all(
            same(x, y) for c in A.columns for x, y in zip(A[c].tolist(), B[c].tolist()))
    else:
        continue
    print(("ok  " if ok else "DIFF"), f.name)
    if not ok:
        bad.append(f.name)
sys.exit(1 if bad else 0)
