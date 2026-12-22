#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
if [[ -z "${WCT_SRC:-}" ]]; then
  export WCT_SRC="$(mktemp -d)"
  trap 'rm -rf "$WCT_SRC"' EXIT
  fetch_source() {
    local repo="$1" commit="$2" path="$3"
    mkdir -p "$WCT_SRC/$repo/$(dirname "$path")"
    curl --retry 3 -fsSL "https://raw.githubusercontent.com/rickyjreyes/$repo/$commit/$path" -o "$WCT_SRC/$repo/$path"
  }
  fetch_source wct-pde 36b03a753811f1cc080b6e8c59c523438e2ac5cf src/wct_pde/spectral_nd.py
  for file in mesh assembly tetra; do
    fetch_source wct-fem 961a3023db3e5b1cf85c35649a44de268f9d34fc "src/wct_fem/$file.py"
  done
fi
mkdir -p figures results
python scripts/validate.py | tee results/run.log
python scripts/independent.py
python scripts/transverse.py
python scripts/witness.py
python scripts/test_results.py 2>&1 | tee results/tests.txt
python scripts/figures.py
