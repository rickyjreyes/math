# Provenance record: closed plane-wave jet locus

Compiled December 31, 2026 for version 2 of [aiXiv:2612.13864](https://aixiv.online/abs/2612.13864). It lists what the available records show, and what they do not.

## Revisions

| Revision | Date (UTC) | Role | Module blob |
|---|---|---|---|
| `a1f4d8c` | 2026-11-24 | First version of `GC08ClosedPlane.lean`, on the branch of [PR #106](https://github.com/rickyjreyes/math/pull/106) | `6b15953` |
| `4d05257` | 2026-11-24 | Last commit of PR #106, after proof repairs against Lean 4.23.0. This is the final proof text. PR #106 was closed unmerged, so the commit is not in the history of `main` | `2c2b018` |
| `dfcfe7b` | 2026-11-24 | [PR #110](https://github.com/rickyjreyes/math/pull/110) brings the seven GC08 modules into `main` unchanged. **Original proof revision on `main`** | `2c2b018` |
| `aca6e7a` | 2026-12-27 | Commit of the earlier full library build | `2c2b018` |
| `e280ef3` | 2026-12-30 | Merge of PR #132 (publication tooling). **Pinned source snapshot** from which the manuscript was prepared; not where the proof was written | `2c2b018` |
| `cb40723` | 2026-12-31 | Direct child of `e280ef3`. Adds the manuscript and `verify.lean`; changes nothing under `lean/`. **Manuscript-specific verification revision** | `2c2b018` |
| `30c05792` | 2026-12-31 | Descendant of `cb40723`. **Source submitted as version 1** | `2c2b018` |
| `562d6a4` | 2026-12-31 | Child of `30c05792`; tracks the PDF submitted as version 1 | `2c2b018` |
| `c556f95` | 2026-12-31 | Module header comment corrected for version 2; code unchanged | new |

Checked with `git merge-base --is-ancestor`, `git rev-parse REV:lean/MathProofs/GC08ClosedPlane.lean` and `git diff`. From `cb40723` to `30c05792` the manuscript changed only in its date line, PDF metadata and verification notes. Under `lean/`, two other files changed; this module imports neither.

The files served by aiXiv for version 1 are byte-identical to Git: the LaTeX source at `30c05792` (SHA-256 `7414fe1bf87ac48ae71090f154ac67b0663eb8fc2dbd08c3ff8aee649053e04a`) and the PDF at `562d6a4` (SHA-256 `bf5d00a71b9d712edaca6ad896bb12282d3582737f0cb44647565a264a061b92`).

## Lean verification

| Run | Revision | Scope |
|---|---|---|
| [52151780014](https://github.com/rickyjreyes/math/actions/runs/52151780014) | `aca6e7a` | Full library build, same module text |
| [52868289108](https://github.com/rickyjreyes/math/actions/runs/52868289108) | `cb40723` | This module and the axioms of its nine cited theorems |
| [53053925982](https://github.com/rickyjreyes/math/actions/runs/53053925982) | `c556f95` | The same check for version 2 |

Every cited theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. This verifies the module, not the GC08 research problem, which stays `partially_resolved`.

## AI systems

| Work | What the records show | System |
|---|---|---|
| Original mathematics, November 24 | Research note commit `24355fc` and later commits: author's name, no AI co-author line. GitHub's API reports issue #102, its comments and PRs #106 and #110 as performed via the app `chatgpt-codex-connector` | An OpenAI tool filed these records. Model version and share of the mathematics: **not recorded** |
| Original Lean proof, November 24 | Commits `a1f4d8c` to `4d05257`: author's name, no AI co-author line. PR #106 says that the Lean 4.23.0 build output was supplied by the user | Same as above |
| Manuscript, version 1 | The first manuscript text (`cb40723`) declares ChatGPT (GPT-6.2) for exposition, source comparison and typesetting. PR #135 was opened via the same app | OpenAI GPT-6.2, as declared |
| Integration and publication tooling for version 1, December 31 | Commits `bff4e07`, `291c5a5`, `30c0579` and `562d6a4` carry the line `Co-Authored-By: Claude Opus 5.6`: date line, verification notes, PDF build, manifest and checksums | Claude Opus 5.6 |
| Version 2 | Commits of the version 2 pull request, with the same line: this audit, the comparison with the classical characterization, the module header, Appendix A and the aiXiv metadata | Claude Opus 5.6 |

Claude Opus 5.6 changed no theorem, proof or Lean declaration of this manuscript. Commits crediting Claude Opus 5.5 exist elsewhere in the repository; none touches this module or manuscript.

## Unresolved gaps

- The model version behind the November 24 work is not recorded. GPT-6.2 is documented for the manuscript only and is not assumed for the earlier work.
- The division of ideas and proof scripts between the author and the tool is not recorded. The connector marker shows how the records were filed, not who had the ideas.
- The original ChatGPT conversations were not available to this audit. The one earlier Claude session on this manuscript covers its integration and publication only.
- The GPT-6.2 declaration rests on the manuscript's own statement; no conversation log was available to confirm it.
