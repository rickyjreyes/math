# Multiplicative evolution and frequency selection

[Manuscript](main.pdf) · [Source](main.tex) · [Obstructions](OBSTRUCTIONS.md) · [Predecessor](https://github.com/rickyjreyes/math/pull/121)

Neither frequency was independently recovered. The finite atomic graph has a frequency-independent twisted spectrum. The WCT dilation calculation gives a necessary coupling bound and a finite ladder under fixed-shape assumptions.

## Reproduce from this directory

Use CPython 3.12 on Linux with network access to the pinned historical inputs. The full run regenerates intermediate arrays and variant tables. CI runs the fast archived checks and Lean audit.

```bash
python -m venv .venv
source .venv/bin/activate
python -m pip install -r ../cross-scale/requirements.txt
bash reproduce.sh
pdflatex main.tex
pdflatex main.tex
```

For the archived tables alone run `python test.py`. Run `python certificate.py` to check the rational inequality. For Lean use the pinned project in [lean](../../lean) and follow the [workflow](../../.github/workflows/multiplicative-selection.yml). The [module](../../lean/MathProofs/MultiplicativeSelection.lean) separates conditional algebra from physical premises.

## Trace a result

- [Forward run](forward.sh) uses the [historical manifest and downloader](../cross-scale/download.py). [Atomic calculation](atom.py) and [mode search](select_modes.py) produce [convergence](results/convergence.csv), [levels](results/levels.csv) and [peaks](results/peaks.csv). The scan shares the catalogue window. Neither that choice nor the model exploration was blind.
- Level configuration indices 0 through 5 mean d7, d6 4s, d6 4p, d6 4d, d6 5s and d6 5p. Indices 7 and 8 mean d5 4s² and d5 4s4p. The archived levels use fock2.5.
- [Evolution](evolve.py) and [comparison](evaluate.py) produce [cascade](results/cascade.csv), [renewal](results/renewal.csv), [tracks](results/tracks.csv), [gain](results/gain.csv), [shape](results/shapes.csv) and [bound](results/bound.csv) tables. [Plotting](plot.py) uses regenerated intermediates for the [atomic](atomic.pdf) and [transport](transport.pdf) figures.
- Two local runs reproduced the summary tables. Grid refinement tests numerical sensitivity within a model. Changing the configuration space or observation rule tests different physical hypotheses. Neither supplies a calibrated frequency confidence interval.
