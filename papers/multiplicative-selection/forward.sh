#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
(cd ../cross-scale && python download.py)
mkdir -p results
python atom.py
python select_modes.py
python evolve.py
