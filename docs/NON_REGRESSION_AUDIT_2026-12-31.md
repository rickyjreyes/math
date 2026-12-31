# Mathematical non-regression audit, December 31, 2026

This audit covers the integration of [PR #135](https://github.com/rickyjreyes/math/pull/135) and [PR #120](https://github.com/rickyjreyes/math/pull/120). It compares the integrated tree with four earlier revisions. It is a source comparison: hosted Lean builds, not this report, establish that the proofs are valid.

## Lean sources

Command: `python3 scripts/lean_nonregression.py BASE`. It compares all code tokens and layout, so it covers statements and proof bodies. It ignores comments.

| Baseline | Files | Declarations | Missing | Code changes |
|---|---|---|---|---|
| `faca51b`, `main` before this integration | 210 | 4,454 | 0 | None |
| `e280ef3`, before the title and PDF consolidation | 210 | 4,454 | 0 | One audit file, below |
| `a58f656`, head of PR #120 | 210 | 4,454 | 0 | Same audit file |
| `cb40723`, head of PR #135 | 210 | 4,454 | 0 | Same audit file |

- `lean/AnalyticCertificationAudit.lean` gained three `#print axioms` lines in the earlier author revision of the Fourier projection paper (commit `e2db3ab`). Nothing was removed.
- `lean/MathProofs/GC08Gauge.lean` has a reflowed documentation comment.
- The declaration count includes theorems, lemmas, definitions, structures and instances, private ones included.
- The two `verify.lean` files from PR #135 are unchanged. The nonlinear curvature nonuniqueness paper gained a new one.

## Manuscripts

LaTeX text from `\begin{document}` onward was compared byte for byte.

| Baseline | Documents | Identical | Differences |
|---|---|---|---|
| `faca51b` | 30 | 30 | None |
| `e280ef3` | 30 | 27 | Author revisions from PRs #133, #134 and #136 |
| `cb40723` | 32 | 27 | The same three, and the verification paragraphs of the two new papers |

- In the two new papers, only the statements about the pending axiom check were replaced with its result. Definitions, theorems, proofs, theorem maps and references are unchanged.
- In the spectral energy concentration paper, only the author block changed.

## Records

- The declaration inventory from PR #135 (`declarations-*.tsv.gz`, `files-*.json`, `summary.json`) is unchanged.
- No registry status was promoted. GC26 remains partially resolved.
- PR #120's second list of nine GC06 candidate declarations was not merged. The same nine names were already registered in `lean/formalization.yaml` with a newer status.
- One review flag was removed, for the nonlinear curvature nonuniqueness paper, because the disagreement it described has been resolved. All other flags are kept.
- Each of the 32 documents has exactly one tracked PDF beside its LaTeX source. `python3 scripts/manuscripts.py check` enforces this, compares every PDF with both manifests, and rejects any other tracked PDF or duplicate copy.
- The publication records in `known-publications.json` are unchanged.
