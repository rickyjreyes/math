# Priority aiXiv submission queue (2026-12-31)

Nine research topics, ten existing public math manuscripts. This is a preparation queue, not a novelty ranking or a release authorization. No external publication was performed. The separate repository manuscript work remains on its own PRs; private and unreleased material must not be copied here.

## Windows CMD

After this PR is merged (retain any pinned commits):

```cmd
cd /d R:\RESEARCH\math-github
git switch main
git pull --ff-only origin main
set "MATH_REPO=%CD%"
cd scripts\aixiv-batch
node submit.mjs self-test
node --test submit.test.mjs
node submit.mjs priority-list
node submit.mjs priority-check
npx --yes aixiv@0.5.0 whoami
node submit.mjs batch-priority
```

Use `npx --yes aixiv@0.5.0 login` only if needed. Each run processes only this queue in order, skips recorded publications and holds, and stops after one successful publication. The existing `batch-defaults` workflow remains available. Priority candidates with known metadata show proposed settings; missing research provenance requires a manuscript-specific declaration, not copying another paper's AI models. Every POST requires the exact `PUBLISH <id>` after validation. Do not type that until you have confirmed rights, prior grants, the manuscript-specific process and overlap. Strict binding and minimizer existence additionally require `DISTINCT <id>` before any network search or upload. Enter skips, not publishes. Do not change the preferred CC BY-NC-ND 4.0 license without resolving rights. No private AI sessions attached.

## Artifact inspection

Math LaTeX is pinned to `30c05792eae90a061826c0783feab6b453d98df2`; canonical PDF checked at `d8e676be4bdec198fd59c765eeda28a6598b61f2`. Each below was fetched by exact path; Git source blob and SHA-256 of the PDF agree with the current manifest. All ten PDFs opened and their first pages rendered. This is artifact verification, not a new Lean build or independent proof audit. The original source dates, author, references and license records are not changed.

| Rank | ID | Source | PDF | SHA-256 (PDF) |
|---|---|---|---|---|
| 1 | `orbital-stability-fourth-order-cubic-quintic` | [TeX](https://github.com/rickyjreyes/math/blob/30c05792eae90a061826c0783feab6b453d98df2/papers/orbital-stability-fourth-order-cubic-quintic/main.tex) | [PDF](https://github.com/rickyjreyes/math/blob/d8e676be4bdec198fd59c765eeda28a6598b61f2/papers/orbital-stability-fourth-order-cubic-quintic/orbital-stability-fourth-order-cubic-quintic.pdf) | `c0ec1ac9baaff77f2f9c7d7dee94f86774fe11b1e42e32830dab3847c49a207e` |
| 2 | `m6b-nonlinear-curvature-nonuniqueness` | [TeX](https://github.com/rickyjreyes/math/blob/30c05792eae90a061826c0783feab6b453d98df2/papers/m6b-nonlinear-curvature-nonuniqueness/main.tex) | [PDF](https://github.com/rickyjreyes/math/blob/d8e676be4bdec198fd59c765eeda28a6598b61f2/papers/m6b-nonlinear-curvature-nonuniqueness/nonlinear-curvature-nonuniqueness.pdf) | `f899d1b24bb3b8dd33371cca4f4e82e23dba71bb20dfa0cbce4879bc3820c8e5` |
| 2 | `s004-complex-scalar-constraint-count` | [TeX](https://github.com/rickyjreyes/math/blob/30c05792eae90a061826c0783feab6b453d98df2/papers/s004-complex-scalar-constraint-count/main.tex) | [PDF](https://github.com/rickyjreyes/math/blob/d8e676be4bdec198fd59c765eeda28a6598b61f2/papers/s004-complex-scalar-constraint-count/complex-scalar-constraint-count.pdf) | `9ceace539e50cb1b9861aeb941cfb9f12b1bef9698845ebf81624f2b67cb65e3` |
| 3 | `strict-subadditivity-fourth-order-cubic-quintic` | [TeX](https://github.com/rickyjreyes/math/blob/30c05792eae90a061826c0783feab6b453d98df2/papers/strict-subadditivity-fourth-order-cubic-quintic/main.tex) | [PDF](https://github.com/rickyjreyes/math/blob/d8e676be4bdec198fd59c765eeda28a6598b61f2/papers/strict-subadditivity-fourth-order-cubic-quintic/strict-subadditivity-fourth-order-cubic-quintic.pdf) | `0a3438dfc7a85fae7ecdb3fd42205d907ec0faf2a4e5d47612ba5ff0e50d9b76` |
| 3 | `whole-space-fourth-order-cubic-quintic-minimizers` | [TeX](https://github.com/rickyjreyes/math/blob/30c05792eae90a061826c0783feab6b453d98df2/papers/whole-space-fourth-order-cubic-quintic-minimizers/main.tex) | [PDF](https://github.com/rickyjreyes/math/blob/d8e676be4bdec198fd59c765eeda28a6598b61f2/papers/whole-space-fourth-order-cubic-quintic-minimizers/whole-space-fourth-order-cubic-quintic-minimizers.pdf) | `775105c25124a2194cef36e8b31f61e806e10613cbbce098f064cd9bf465c418` |
| 4 | `uv-sobolev-ill-posedness-fourth-order-wave` | [TeX](https://github.com/rickyjreyes/math/blob/30c05792eae90a061826c0783feab6b453d98df2/papers/uv-sobolev-ill-posedness-fourth-order-wave/main.tex) | [PDF](https://github.com/rickyjreyes/math/blob/d8e676be4bdec198fd59c765eeda28a6598b61f2/papers/uv-sobolev-ill-posedness-fourth-order-wave/uv-sobolev-ill-posedness-fourth-order-wave.pdf) | `a33b85f371b246b09d8d7ed116004974a853fa7e35738d06efbddefed791fa5e` |
| 5 | `regularized-curvature-operator` | [TeX](https://github.com/rickyjreyes/math/blob/30c05792eae90a061826c0783feab6b453d98df2/papers/regularized-curvature-operator/main.tex) | [PDF](https://github.com/rickyjreyes/math/blob/d8e676be4bdec198fd59c765eeda28a6598b61f2/papers/regularized-curvature-operator/regularized-curvature-operator.pdf) | `97143610bc57a345cdcc1b936cb0affd1dddb7b8cff9ea9503ad270d7649ed0f` |
| 7 | `positive-curvature-whole-space-nonattainment` | [TeX](https://github.com/rickyjreyes/math/blob/30c05792eae90a061826c0783feab6b453d98df2/papers/positive-curvature-whole-space-nonattainment/main.tex) | [PDF](https://github.com/rickyjreyes/math/blob/d8e676be4bdec198fd59c765eeda28a6598b61f2/papers/positive-curvature-whole-space-nonattainment/positive-curvature-whole-space-nonattainment.pdf) | `7948656e771b9bb22302742ad7b8dd9edc7503dd84106bb7fdade6da5f102d87` |
| 8 | `closed-plane-wave-jet-locus` | [TeX](https://github.com/rickyjreyes/math/blob/30c05792eae90a061826c0783feab6b453d98df2/papers/closed-plane-wave-jet-locus/main.tex) | [PDF](https://github.com/rickyjreyes/math/blob/d8e676be4bdec198fd59c765eeda28a6598b61f2/papers/closed-plane-wave-jet-locus/closed-plane-wave-jet-locus.pdf) | `bf5d00a71b9d712edaca6ad896bb12282d3582737f0cb44647565a264a061b92` |
| 9 | `sm-v18-local-identifiability-obstruction` | [TeX](https://github.com/rickyjreyes/math/blob/30c05792eae90a061826c0783feab6b453d98df2/papers/sm-v18-local-identifiability-obstruction/main.tex) | [PDF](https://github.com/rickyjreyes/math/blob/d8e676be4bdec198fd59c765eeda28a6598b61f2/papers/sm-v18-local-identifiability-obstruction/sm-local-identifiability-obstruction.pdf) | `5bb1916e0b99bf29826a13084c579e35764fb49f8ecc1d6e06984cf38f1ee645` |

## Scientific scope and pending work

- 1: `OrbitalStability.main` and `orbital_stability`; already published. Do not duplicate.
- 2: `ReyesMath.M6B.manuscript_stationary_noninjectivity` (`M6BManuscript.lean`), and `S004.accHessian_det_pos`, `diracMatrix_det`, `no_first_class`. Distinct narrow results, not a general geometric or nonlinear-evolution obstruction. E69 is already recorded. Geometry repository PR #65's rotating-carrier determinant is a separate scoped work. [Geometry PR #67](https://github.com/rickyjreyes/geometry_of_resonance/pull/67) now adds a separate compiled characteristic-cone formalization draft; it is held for exact-head Lean/axiom, overlap, AI and release review. It is not yet a batch candidate.
- 3: `StrictBinding.strict_binding`, `gap`; `WholeSpace.main`, `compactness`, `exists_minimizer`. Both are in two spatial dimensions, not four. Reconcile substantive overlap with 2612.13233 before a separate submission.
- 4: `UVIllPosed.dispersion_root`, `torus_no_bounded_operator` and `UVWholeSpace.lean`'s `whole_no_bounded_operator`. Linear result only.
- 5: `E17Cert.main_theorem`, away-from-node limit; a separate conditional nodal-integral manuscript in wct-lean PR #65 is not yet integrated or released. Its source, PDF and declaration map exist at the PR head, but must pass release and verification review before joining the queue.
- 6: HOLD. The separate repository's release-readiness policy requires review; classical P versus NP is unsolved. No documents or private proof details copied here.
- 7: `Curvature.global_nonattainment`, `strict_spreading`, `no_local_minimizer`. Global nonattainment in every finite dimension, local spreading conclusion only through dimension four.
- 8: `GC08ClosedPlane.lean` contains the nine mapped declarations. Live v1 source SHA-256 matches the pinned TeX byte-for-byte. Public record confirms CC BY-NC-ND 4.0 and is not listed. Existing [revision PR #138](https://github.com/rickyjreyes/math/pull/138) addresses AI disclosure, provenance, source pin, verification and classical references; full owner-only review text has not been independently retrieved. Follow `revisions/2612.13864.md` after merging #138; explicitly approve the metadata edit and version publication separately. Never use the new-paper batch for this ID. The CLI 0.5.0 new-version path must not be treated as dry-run safe.
- 9: `V18Forward.f09_completion` is a frozen-model local identifiability theorem, not a physical prediction or general stability result. Any non-public development requires separate clearance.

## Verification limits

Source inspection verified the named roots exist at the pinned revision (no standalone sorry/admit lines in the sampled root modules); that is not a transitive axiom audit. Existing registry receipts are preserved without claiming fresh verification. Initial pdfLaTeX attempts failed because the environment lacks `pdflatex.fmt`; Tectonic 0.17.0 then successfully compiled all ten pinned math TeX sources and the three other existing PR sources into scratch PDFs. The alternate layout differs in some places (four of the ten math builds have overfull-box warnings), so no tracked PDF was overwritten. A standalone Lean executable was located, but the five complete pinned Mathlib projects/build caches were not available for fresh kernel replay. Bibliography, novelty, Zenodo duplicates and proof completeness remain subject to the paper-specific author and scientific review. Three additional previously created PDFs exist on their separate repository PRs, not copied into math. New standalone draft manuscripts with compiled PDFs were also prepared under their respective repository release policies; no new manuscript is declared validated or eligible by this queue.

The extra observed-publication IDs prevent new submission of records even if the existing publication ledger is stale. The confirmed jet record is checked; the other two IDs are from the author's supplied profile and fail closed until reconciled. Keep the authoritative historical ledger and local receipts unchanged.
