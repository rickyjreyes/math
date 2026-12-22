"""Compare regenerated results with an archived copy, to 1e-8 relative tolerance on numbers."""

import json
import re
import sys
from pathlib import Path

NUM = re.compile(r"[-+]?(?:\d+\.?\d*|\.\d+)(?:[eE][-+]?\d+)?")
NAMES = ["convention", "observable_map", "geometry", "log_domain", "monodromy",
         "torus_spectrum", "a2_braid", "normalization"]


def close(a, b):
    return abs(a - b) <= 1e-8 * max(1.0, abs(a), abs(b))


def same(x, y, path):
    if isinstance(x, dict) and isinstance(y, dict):
        assert x.keys() == y.keys(), path
        for k in x:
            same(x[k], y[k], f"{path}.{k}")
    elif isinstance(x, list) and isinstance(y, list):
        assert len(x) == len(y), path
        for i, (u, v) in enumerate(zip(x, y)):
            same(u, v, f"{path}[{i}]")
    elif isinstance(x, (int, float)) and isinstance(y, (int, float)):
        assert close(float(x), float(y)), (path, x, y)
    elif isinstance(x, str) and isinstance(y, str) and x != y:
        nx, ny = NUM.findall(x), NUM.findall(y)
        assert NUM.sub("#", x) == NUM.sub("#", y) and len(nx) == len(ny), (path, x, y)
        for u, v in zip(nx, ny):
            assert close(float(u), float(v)), (path, x, y)
    else:
        assert x == y, (path, x, y)


def main(archive, fresh):
    for n in NAMES:
        for suffix in ("", "_checks"):
            name = f"{n}{suffix}.json"
            same(json.loads((Path(archive) / name).read_text()),
                 json.loads((Path(fresh) / name).read_text()), name)
    print(f"All {2 * len(NAMES)} regenerated result files match the archive")


if __name__ == "__main__":
    main(*sys.argv[1:3])
