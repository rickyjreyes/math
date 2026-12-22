#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
bash forward.sh
cp results/levelsfock2.5.csv results/levels.csv
python evaluate.py
python certificate.py
python plot.py
python test.py
