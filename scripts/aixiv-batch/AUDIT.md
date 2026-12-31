# aiXiv submission audit — 2026-12-30

Audit of all 30 documents in manifest.json. Pinned source revision: `603b13fd7e92a8f29f0180aa2d053e561e3d129e`. Main checked: `8bbd730ade2bea1c3ab2fe1de0b3309a0b9d5173`.

- All 30 LaTeX files fetched at the pinned revision. Each has a sole author field naming Richard J. Reyes (three also contain affiliation or manuscript-description text). All 30 manifest entries name Richard J. Reyes, ORCID 0009-0005-5975-8718 (valid checksum; supplied by author), and all 60 source/PDF blob hashes match the pinned Git tree. CITATION.cff names Richard J. Reyes. This is a source/hash audit, not a fresh visual inspection of all PDFs; prior title-page corrections were built and reviewed in PR #130, and the same PDF blobs are pinned. 29 current-main PDFs match; overview PDF has changed and remains held. All 30 current source blobs match.
- Pinned lean/formalization.yaml reports Lean and Mathlib v4.23.0. All 97 unique referenced Lean module files exist, and their blobs and registry are unchanged at the checked main revision. 28 documents have supporting registry scope, including the E14 companion; overview and elementary compendium do not have manuscript-specific full proof evidence. Registry evidence is not a new Lean build, independent proof audit or peer review. Exact scope and declarations remain in manifest.json. In particular E18 is restricted to the regular-solution torus case; its bounded-domain extension is not formalized. M6B documentation conflict, GC01 extensions, and alternate negative-energy proof remain flagged.
- Re-fetched all 15 distinct provenance commits. 14 contain Claude Opus 5.5 trailers (17 documents, including shared commits); one explicitly credits Claude without a model version. For 10 of the 12 entries with unknown original model, a targeted history of the selected module also found no explicit model trailer. The other two are non-primary. No original session or discovery chronology recovered; the proposed AI labels are author-review drafts, not findings about who discovered each result. GPT-6.2 credit is publication preparation only. Do not claim substantive AI assistance simply from PDF preparation.
- No file named LICENSE, COPYING, COPYRIGHT or NOTICE was found in the checked tree and no license declaration was found in any of the 30 pinned LaTeX files or top-level README. This does not prove no prior grant exists. Proposed manuscript license CC BY-NC-ND 4.0 follows the author's preference; author must confirm rights, prior grants and any patent-sensitive disclosure for each paper. No repository or code license changed. No patent or exclusive legal rights are certified. aiXiv's documentation (https://aixiv.online/skill.md and https://aixiv.online/terms) allows a license field; the observed dry-run response omitted it, so the toolkit explicitly warns and checks the posted record after publication where possible.
- Exact title web searches for all 30 across aiXiv, Zenodo and arXiv yielded the orbital stability record, but were not exhaustive and cannot certify absence of duplicates or alternate titles. The E13 submission receipt supplied by the author is additional positive evidence. The two records are separately tracked in known-publications.json and never auto-resubmitted; no synthetic local receipts are created. E13 public page/license could not be independently fetched. Check https://aixiv.online/user/rickyjreyes and run `npx --yes aixiv@0.5.0 papers` locally before approving papers. Runtime corpus search remains mandatory. Existing Zenodo/arXiv versions and licenses must be reconciled by the author before approval.
- No submission or dry run performed by this audit. All existing scientific holds preserved (9). Two known publications, of which one is already held; 20 unflagged primary manuscripts remain, 12 quick-review candidates and 8 requiring explicit AI declaration. The quick route displays the exact draft metadata once; author types DRY RUN to confirm those fields and then a paper-specific PUBLISH phrase only after successful validation. EDIT retains the detailed workflow.

## Per-document findings

All rows share the authorship/ORCID/hash and license caveats above. "No match found" denotes limited exact-title search only, not verified absence. The source paths, full abstracts, source-backed attribution, declarations and exact mathematical limitations are in manifest.json.

| Manuscript | Repository Lean evidence | AI evidence (besides GPT-6.2 preparation) | Duplicate / hold disposition |
|---|---|---|---|
| orbital-stability-fourth-order-cubic-quintic | 8 cited modules present; registry-reported scope | Claude Opus 5.5; 00bd6240a6be | Existing aiXiv 2612.13233; Prior invitation: check whether already submitted; GC01 extensions are not necessarily covered by the original kernel verification. |
| band-pass-amplitude-negative-gradient-flow | 2 cited modules present; registry-reported scope | Claude Opus 5.5; 727c58b2e840 | Existing aiXiv 2612.13256 |
| band-selective-green-kernel-bound | 4 cited modules present; registry-reported scope | Claude Opus 5.5; fe2ca1437e39 | No exact-title match found |
| E14-full-proof | 2 cited modules present; shared E13/E14 scope | Claude Opus 5.5; 727c58b2e840 | No exact-title match found; Companion to E13; repository states it is not an additional manuscript. Prefer attaching it as supporting material. |
| e16-linear-spectral-concentration | 3 cited modules present; registry-reported scope | Claude Opus 5.5; a0219af98da1 | No exact-title match found |
| e59-dominant-annulus-projection | 1 cited modules present; registry-reported scope | Claude Opus 5.5; a0219af98da1 | No exact-title match found; Classical orthogonal projection identities; verify definite contribution beyond standard facts. |
| e61-pattern-formation-threshold | 5 cited modules present; registry-reported scope | Claude Opus 5.5; 8ea107ada387 | No exact-title match found |
| exact-positive-wavenumber-minimum | 1 cited modules present; registry-reported scope | Unknown; selected history a82926df0f76 | No exact-title match found |
| finite-fourier-coordinate-subspace-noninvariance | 2 cited modules present; registry-reported scope | Claude Opus 5.5; 8c6d1f9ea1d4 | No exact-title match found |
| high-regularity-bounded-curvature-e69 | 5 cited modules present; registry-reported scope | Claude Opus 5.5; fb9e92829112 | No exact-title match found |
| isolated-fourier-shell-no-l2-bound-state | 1 cited modules present; registry-reported scope | Claude, version unknown; bda3eeab5c02 | No exact-title match found |
| localized-gradient-energy-e68 | 18 cited modules present; registry-reported scope | Claude Opus 5.5; 048bb8b6438c | No exact-title match found |
| m6b-nonlinear-curvature-nonuniqueness | 16 cited modules present; registry-reported scope | Unknown; selected history f1bd1b7f0c54 | No exact-title match found; Preprint README says not Lean-formalized, whereas current registry reports kernel checks. Reconcile documentation before publishing. |
| negative-constrained-energy-cubic-quintic | 2 cited modules present; registry-reported scope | Unknown; selected history d985483e79bd | No exact-title match found; Registry uses a compactly supported trial instead of Gaussian; same negativity theorem, not identical proof. |
| overview | No full manuscript-specific proof established | Unknown | No exact-title match found; Overview/catalogue, not a standalone research contribution; use as supporting material. |
| positive-curvature-whole-space-nonattainment | 2 cited modules present; registry-reported scope | Claude Opus 5.5; 9d9907815a85 | No exact-title match found |
| regularized-curvature-l2-bound | 5 cited modules present; registry-reported scope | Claude Opus 5.5; a9a5c32f86c6 | No exact-title match found |
| regularized-curvature-operator | 5 cited modules present; registry-reported scope | Claude Opus 5.5; 096e2db94978 | No exact-title match found |
| s004-complex-scalar-constraint-count | 1 cited modules present; registry-reported scope | Unknown; selected history a82926df0f76 | No exact-title match found |
| scalar-gradient-lorentzian-no-go | 1 cited modules present; registry-reported scope | Unknown; selected history 0f83e98d960d | No exact-title match found |
| sm-v18-local-identifiability-obstruction | 1 cited modules present; registry-reported scope | Unknown; selected history fa236982b73c, 2e64e34023be | No exact-title match found |
| spectral-energy-concentration-e62 | 4 cited modules present; registry-reported scope | Claude Opus 5.5; a0219af98da1 | No exact-title match found; Standard Parseval/projection bounds; verify definite research contribution. |
| spectral-rms-averaged-curvature | 1 cited modules present; registry-reported scope | Unknown; selected history a82926df0f76 | No exact-title match found |
| strict-subadditivity-fourth-order-cubic-quintic | 3 cited modules present; registry-reported scope | Unknown; selected history 4cd0e47f463b | No exact-title match found |
| swift-hohenberg-fourier-shell-damping | 7 cited modules present; registry-reported scope | Claude Opus 5.5; c1d7da8ac680 | No exact-title match found; README states classical spectral theory; do not represent as a novel result. |
| uv-sobolev-ill-posedness-fourth-order-wave | 2 cited modules present; registry-reported scope | Unknown; selected history d985483e79bd | No exact-title match found |
| wct-e18-exact-gradient-lyapunov | 14 cited modules present; registry-reported scope | Claude Opus 5.5; d7066f5afc87 | No exact-title match found |
| wct-elementary-mathematics | No full manuscript-specific proof established | Unknown | No exact-title match found; Compendium explicitly collects standard or elementary facts; check archive novelty criteria before separate submission. |
| weighted-closed-loop-phase-locking | 1 cited modules present; registry-reported scope | Unknown; selected history a82926df0f76 | No exact-title match found |
| whole-space-fourth-order-cubic-quintic-minimizers | 4 cited modules present; registry-reported scope | Claude Opus 5.5; 2cfb0862ec4e | No exact-title match found |

## Follow-up: manuscript dates and references (December 30, 2026)

- All 30 sources now have an explicit October 26, 2026 date and at least one bibliography entry (88 entries in total, counting repeated references across manuscripts). Five dates previously blank were restored from their first recorded GitHub source commit; this is a repository-record date, not a claim about research completion or prior publication. Twenty previously bibliography-free documents received relevant background and provenance references. The nine documents already having both date and bibliography were left unchanged. Original bibliography entries were retained. Added citations distinguish background literature from the manuscripts' own mathematical arguments and do not establish novelty or independent peer review.
- The 21 affected documents bear a separate December 30, 2026 bibliographic-revision date. Their mathematical bodies and author fields are unchanged. All 21 compiled twice, 97 pages rendered, title-page author/date/revision checked (case-insensitively), reference sections present, and final LaTeX logs contained no undefined citations or references. Five documents have minor pre-existing overfull lines (less than 4 pt). All 30 source citation keys resolve. This is a bibliography/metadata audit, not substantive external verification of every original citation or theorem.
- Pinned revised source/PDF commit: `66a2104dbfa1d6a2de0599539ce2066a1499fba4`. All 60 source/PDF hashes checked against its tree, plus 19 synchronized preprint PDF mirrors. No Lean files or scientific holds changed. OpenAI GPT-6.2 is disclosed for editorial/PDF preparation, not proof discovery. The two already-published aiXiv records refer to the earlier source revision and are still skipped; the E13 local revision is not uploaded to aiXiv. No paper was submitted or published by this follow-up.

### Evidence for restored dates

- E14-full-proof: [8c9698d2367b](https://github.com/rickyjreyes/math/commit/8c9698d2367bda5efb354f0533be35a093022839) (2026-10-26T21:17:27Z).
- e61-pattern-formation-threshold: [d5be22f1fa23](https://github.com/rickyjreyes/math/commit/d5be22f1fa231a4bdf4bb83308e1eafeddf47e5f) (2026-10-26T21:16:09Z).
- regularized-curvature-l2-bound: [5a054a8b8c1f](https://github.com/rickyjreyes/math/commit/5a054a8b8c1f78272b8e8a23af616386423713e1) (2026-10-26T21:14:11Z).
- regularized-curvature-operator: [2eab623a4d07](https://github.com/rickyjreyes/math/commit/2eab623a4d07e81f8bbe25e6af724866783302b8) (2026-10-26T21:12:48Z).
- weighted-closed-loop-phase-locking: [81078315c621](https://github.com/rickyjreyes/math/commit/81078315c62101b701d306284613e5ad210614f1) (2026-10-26T19:36:18Z).

| Manuscript | Original date | Bibliography entries | Bibliographic revision |
|---|---|---:|---|
| orbital-stability-fourth-order-cubic-quintic | Retained | 4 | None |
| band-pass-amplitude-negative-gradient-flow | Retained | 3 | 2026-12-30 |
| band-selective-green-kernel-bound | Retained | 3 | 2026-12-30 |
| E14-full-proof | Restored from first Git commit | 3 | 2026-12-30 |
| e16-linear-spectral-concentration | Retained | 3 | 2026-12-30 |
| e59-dominant-annulus-projection | Retained | 2 | 2026-12-30 |
| e61-pattern-formation-threshold | Restored from first Git commit | 3 | 2026-12-30 |
| exact-positive-wavenumber-minimum | Retained | 2 | 2026-12-30 |
| finite-fourier-coordinate-subspace-noninvariance | Retained | 3 | 2026-12-30 |
| high-regularity-bounded-curvature-e69 | Retained | 3 | 2026-12-30 |
| isolated-fourier-shell-no-l2-bound-state | Retained | 2 | 2026-12-30 |
| localized-gradient-energy-e68 | Retained | 2 | None |
| m6b-nonlinear-curvature-nonuniqueness | Retained | 2 | None |
| negative-constrained-energy-cubic-quintic | Retained | 1 | None |
| overview | Retained | 2 | 2026-12-30 |
| positive-curvature-whole-space-nonattainment | Retained | 3 | 2026-12-30 |
| regularized-curvature-l2-bound | Restored from first Git commit | 2 | 2026-12-30 |
| regularized-curvature-operator | Restored from first Git commit | 3 | 2026-12-30 |
| s004-complex-scalar-constraint-count | Retained | 2 | None |
| scalar-gradient-lorentzian-no-go | Retained | 3 | 2026-12-30 |
| sm-v18-local-identifiability-obstruction | Retained | 4 | 2026-12-30 |
| spectral-energy-concentration-e62 | Retained | 2 | 2026-12-30 |
| spectral-rms-averaged-curvature | Retained | 3 | 2026-12-30 |
| strict-subadditivity-fourth-order-cubic-quintic | Retained | 2 | None |
| swift-hohenberg-fourier-shell-damping | Retained | 3 | 2026-12-30 |
| uv-sobolev-ill-posedness-fourth-order-wave | Retained | 4 | 2026-12-30 |
| wct-e18-exact-gradient-lyapunov | Retained | 2 | None |
| wct-elementary-mathematics | Retained | 11 | None |
| weighted-closed-loop-phase-locking | Restored from first Git commit | 3 | 2026-12-30 |
| whole-space-fourth-order-cubic-quintic-minimizers | Retained | 3 | None |

## Follow-up: titles, PDFs and publication status (December 31, 2026)

- Internal identifiers were removed from 13 of the 30 public titles in this change; the E13 and E58 titles had already been replaced by their aiXiv revisions. All 30 PDFs now carry an explicit embedded title and author. No abstract, theorem, proof or identifier in a manuscript body changed.
- The public aiXiv profile and records were read on December 31, 2026. They list **nine** papers, not the two recorded above: 2612.13233, 13256, 13257, 13258, 13259, 13260, 13263, 13264 and 13265. The LaTeX source hash of every version was matched to a Git revision; see known-publications.json. The tables above are kept as the December 30 record.
- The revisions prepared in PRs #133, #134 and #136 are live as version 2, version 2 and version 3. Their sources are merged here as the latest manuscript text.
- The E14 companion was published separately as 2612.13260 although this audit recommended attaching it to E13. That record is retained.
- The overlap between 2612.13256 and 2612.13260, and wording for a version note, are recorded in [RELATIONSHIP.md](../../papers/band-pass-amplitude-negative-gradient-flow/RELATIONSHIP.md). The review flag on the companion is kept.
- Every manuscript has one tracked PDF beside its LaTeX source, pinned by SHA-256. This replaces the short-lived layout of PR #137, which kept PDFs of unpublished manuscripts only as CI artifacts. Nothing was submitted, revised or withdrawn on aiXiv by this follow-up.
- Two manuscripts were added from PR #135: closed-plane-wave-jet-locus and shifted-shell-sobolev-estimate. Their mapped Lean declarations passed a [root-specific axiom check](https://github.com/rickyjreyes/math/actions/runs/52868289108). Both carry review flags for author review, model provenance and duplicate checking, so batch commands skip them.
- The m6b-nonlinear-curvature-nonuniqueness flag is resolved: its README was outdated. All 16 modules are built in [hosted CI](https://github.com/rickyjreyes/math/actions/runs/53032117313), and the statement map is in the [manuscript notes](../../papers/m6b-nonlinear-curvature-nonuniqueness/README.md). Its AI contribution must still be declared manually.
- The leftover project label was removed from the author block of spectral-energy-concentration-e62. The label had been reported against the wrong paper, localized-gradient-energy-e68, whose author block was already correct.
- Update: closed-plane-wave-jet-locus was published as 2612.13864 on December 31, 2026. Its AI-provenance audit is in [PROVENANCE.md](../../papers/closed-plane-wave-jet-locus/PROVENANCE.md); what remains flagged is the author's AI-use label and the duplicate check.
