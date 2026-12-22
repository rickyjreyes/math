# Lean verification and axiom boundary

[WindingBarriers.lean](../../lean/MathProofs/WindingBarriers.lean) · [audit script](../../lean/scripts_audit/winding_axioms.py) · [GitHub Actions workflow](../../.github/workflows/lean-winding-barriers.yml)

The module is self-contained under the namespace `ReyesMath.WindingBarriers` and imports Mathlib. It adds 21 named theorems and the data definitions used by the integer certificate. CI checks the module directly. No umbrella import or pre-existing registry status has been modified. Earlier successful checks of the module include [run 50961076442](https://github.com/rickyjreyes/math/actions/runs/50961076442) and [run 50961495236](https://github.com/rickyjreyes/math/actions/runs/50961495236). For a later checkout use the [workflow history](https://github.com/rickyjreyes/math/actions/workflows/lean-winding-barriers.yml) and compare the printed git revision with the desired SHA.

## What the kernel checks

| Names | Result | Input left to analysis |
|---|---|---|
| `mass_bound` | Logistic differential inequality as an inequality between real moments | Derivative identity, spectral lower bound, integrated Cauchy–Schwarz |
| `excess`, `ground_bound` | Exact integrated square completion and ground lower bound | $r=\rho^2$, moment interpretation, nonnegative residuals, attainment |
| `two_mode`, `segment`, `peak` | Polynomial identities and upper bound $3/16$ | Character orthogonality, distinct modes and midpoint zero |
| `saddle`, `optimized`, `radial_completion` | Balanced lower bound, radial minimum and upper bound $1/6$ | Shell path parameterization |
| `third_harmonic` | Exact two-variable square completion | Identifying the two forced modes and controlling the Taylor remainder |
| `compact_gap` | A positive continuous function on a nonempty compact set has positive uniform lower bound | Use the compact capped epigraph in PROOFS.md, rather than assuming fourth-order energy is continuous in the uniform norm |
| `descent_exclusion`, `protected_label` | Avoidance and constancy of a continuous integer label on connected time | Physical trajectory, energy descent, construction and continuity of degree under avoidance |
| `defect_scaling` | Scaled GC204 cost inequality | Trace extension, dilation and admissible path |
| `projected_cost`, `block_bound`, `dimension_gap` | Explicit weaker scalar lower bound, dyadic sum bound and conditional dimension equivalence | Low-dimensional projection estimate and high-dimensional competitor construction in Sections 3–4 |
| `crossing`, `crossing_cost`, `reversal_gap` | Intermediate value, crossing polynomial and a path peak of at least $33/200$ given the crossing moment estimate | Identify the two continuous powers, extend a path constantly outside the interval, apply the tangent bound at crossings |
| `witness_data` | Kernel evaluation of the 39-term zero sum, digit bound, exact rational equality and strict comparison | The Fourier-to-integer encoding proof in PROOFS.md. The 729-term file is independently checked in Python |

The low-dimensional formal bound is $1/(De+k+1)^2$ given $1\le De\sqrt f+k f$. The manuscript gives the stronger quadratic root. For the formal hypothesis at costs above $1/2$, take $De=H\ge\sqrt2$, so the premise still holds. The high-dimensional hypothesis uses the dyadic Fourier construction, independently of the physical-space cutoff.

## Reproduce the audit

From the repository's `lean` directory with its toolchain and Mathlib available, run in Bash

```bash
set -euo pipefail
git rev-parse HEAD
lake update
lake exe cache get
lake env lean MathProofs/WindingBarriers.lean 2>&1 | tee /tmp/winding.log
python3 scripts_audit/winding_axioms.py /tmp/winding.log
```

The script enumerates every theorem or lemma declared in the new source, requires 21, checks that the set of output roots is identical, and examines the transitive `#print axioms` output of each. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. The source scan rejects proof holes, new axiom declarations, unsafe definitions and opaque placeholders. The integer witness uses `decide +kernel`. The workflow also checks the archived numerical evidence in a separate standard-library Python job.

**Boundary.** This is a complete axiom audit for this module's theorem roots. It does not formally derive periodic PDE well-posedness, Sobolev embedding, the degree integral, Fourier orthogonality, the conditional crossing moment estimate, the singular perturbation theorem, or every existing declaration elsewhere in the repository. Do not label T1–T7 as fully formalized.
