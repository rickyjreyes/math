# aiXiv.online submission preparation — Richard J. Reyes

Inventory: 32 LaTeX documents (29 primary manuscripts, E14 companion, WCT elementary compendium, overview), with sources pinned by Git revision and PDFs pinned by SHA-256 in manifest.json. **Nine are already on aiXiv** (see [known-publications.json](known-publications.json)); revise those records rather than submitting them again. The current worklist, with titles, checksums and required actions, is [submission/README.md](../../submission/README.md). All proposed submission metadata names **Richard J. Reyes**, ORCID 0009-0005-5975-8718, Independent Researcher. No AI system is listed as a human author.

## Setup (WSL / Linux)

Requirements: Git, Node.js 20 or newer, npm for the optional official CLI login.
Use your existing math clone, or clone it:

    git clone https://github.com/rickyjreyes/math.git ~/math
    cd ~/math
    git fetch origin
    bash scripts/build_pdfs.sh

After the branch is merged (using a merge commit to retain the pinned revision), run from the repository root:

    cd scripts/aixiv-batch

Set MATH_REPO to the full path of your clone. From the directory containing submit.mjs:

    export MATH_REPO="$(git rev-parse --show-toplevel)"
    node submit.mjs self-test
    node submit.mjs check
    node submit.mjs list

PDFs are no longer kept in Git for unpublished manuscripts. The check reads each source from Git's pinned commit, reads each PDF from `dist/submission-ready/`, verifies both hashes, and does not contact aiXiv. A PDF built with a different TeX release will not match its checksum: in that case download the `submission-ready-manuscripts` artifact from the [PDF workflow](https://github.com/rickyjreyes/math/actions/workflows/pdfs.yml) and set `MATH_PDF_DIR` to its `dist/submission-ready` folder. This is the usual route on Windows.

## Windows CMD (existing clone)

Unpublished PDFs are not in Git, so download the checked PDFs once per release. Open the latest successful run of the [PDF workflow](https://github.com/rickyjreyes/math/actions/workflows/pdfs.yml) on `main` and download the `submission-ready-manuscripts` artifact to your Downloads folder. Then run, in one CMD window:

    cd /d R:\RESEARCH\math-github
    git switch main
    git pull --ff-only origin main
    tar -xf "%USERPROFILE%\Downloads\submission-ready-manuscripts.zip" dist
    set "MATH_REPO=%CD%"
    set "MATH_PDF_DIR=%CD%\dist\submission-ready"
    cd scripts\aixiv-batch
    node submit.mjs self-test
    node submit.mjs check
    node submit.mjs list

`check` must print `VERIFIED` for every manuscript before you continue. It contacts nothing. To resume publishing:

    npx --yes aixiv@0.5.0 whoami
    npx --yes aixiv@0.5.0 papers
    node submit.mjs batch-defaults

Run `npx --yes aixiv@0.5.0 login` first if `whoami` reports no login. The batch command validates one eligible paper, publishes it only when you type its exact `PUBLISH ID` phrase, and then stops. Wait at least ten minutes before running it again. Keep `receipts.json`: it prevents repeat submissions. Papers already on aiXiv are skipped; revise those through the version form for each record, for example https://aixiv.online/version/2612.13258.

## Sign in

    npx aixiv@0.5.0 login
    npx aixiv@0.5.0 whoami
    npx aixiv@0.5.0 papers

Approve the login in your browser. The batch tool reads the official CLI's stored login only for aixiv.online, or uses AIXIV_TOKEN from Settings if supplied. Do not share the token. Token contents are never printed or saved in the receipts.

## Individual review and publication

    node submit.mjs review orbital-stability-fourth-order-cubic-quintic
    node submit.mjs publish orbital-stability-fourth-order-cubic-quintic

The publish command requires interactive approval. It checks the account, source/PDF hashes, flags, and exact-title corpus matches; displays the metadata; asks for the AI-use label, model list, author clarification, category and license; sends a validation-only request only on typed approval; then requires an exact, paper-specific PUBLISH phrase. No sessions or traces are uploaded. The exact validated PDF and pinned LaTeX source are both sent, under identifier-free filenames, without silently recompiling or swapping versions. The duplicate search covers both the corrected and the previous title.

To go through the unflagged primary papers:

    node submit.mjs batch

The batch command stops after **one** successful publication. Wait at least ten minutes and run it again. Completed and pending receipts are skipped. An interrupted or ambiguous POST leaves a pending receipt; check your account before resolving it. Do not retry a pending item without verifying its status. For the companion or other flagged items, use the individual command after resolving flags.

## Streamlined review (recommended)

    node submit.mjs batch-quick

Or select a specific unflagged candidate:

    node submit.mjs publish-quick band-selective-green-kernel-bound

After account confirmation, the quick workflow displays the exact proposed fields once: author, category, AI label, model attribution, research summary, verification scope, ORCID and preferred manuscript license (CC BY-NC-ND 4.0). Confirm these are accurate, check existing grants and your account's papers, then type DRY RUN. Enter EDIT to change fields through the detailed workflow or press Enter to skip. If no AI level is supported by the recorded provenance, the detailed workflow is mandatory: choose a truthful label and supply any missing models or research details. No blanket confirmation of mathematical or AI claims is assumed.

After the successful dry run, inspect the resolved metadata and warnings, then type the exact PUBLISH phrase for that paper. The server may omit license from validation; a warning is printed and the posted record is checked after publication when accessible. If the server actually reports a different license or author before publication, the script stops. A missing license echo is not license verification. You can always decline the final publication.

The script skips the nine known existing publications even without local receipts (see known-publications.json), preserves all scientific holds, and stops after one successful publication. Wait ten minutes. Never delete receipts to retry. Check your existing papers with `npx --yes aixiv@0.5.0 papers` first. Read [AUDIT.md](AUDIT.md) for the document-by-document evidence and limitations. Original `batch` and `publish ID` remain available.

### Reuse established settings (one publication confirmation)

    node submit.mjs batch-defaults

Or select a particular eligible manuscript:

    node submit.mjs publish-defaults band-selective-green-kernel-bound

These explicit commands authorize validation-only upload of the pinned public source/PDF after account confirmation. They reuse the manuscript-specific category, AI attribution, author and preferred CC BY-NC-ND 4.0 license without the preliminary per-paper review or DRY RUN prompts. After successful validation, confirm permanent publication by typing the exact displayed `PUBLISH ID` phrase. Enter skips; quit stops. Full metadata remains available via `node submit.mjs review ID`. Confirm publication rights, prior grants and the factual accuracy of the recorded attribution; no model history is invented. Scientific holds, unverified AI declarations, known publications, duplicate matches and pending receipts are skipped, and the batch still stops after one successful publication. Wait at least ten minutes before the next run. No live submission occurs during the tests.

## Authorship correction for 12 manuscripts (December 30, 2026)

All 30 entries name Richard J. Reyes. The pinned source revision includes 12 author-field corrections (previously blank, absent or project labels), 12 recompiled PDFs and 11 updated preprint mirrors. No mathematical body was edited. All 55 pages of the regenerated PDFs rendered successfully; the first-page author was checked for each. Minor pre-existing typesetting warnings remain.

The manifest pins the exact Git revision containing these corrections and the corresponding source/PDF blob hashes. Review any scientific scope flags before publication.

All 30 manuscripts now have explicit dates and bibliographies. The five restored dates are supported by earliest GitHub source commits. Twenty previously bibliography-free manuscripts have background/provenance references; 21 affected PDFs carry a separate December 30, 2026 bibliographic revision date. The manifest records date basis and bibliography count. See AUDIT.md for per-document evidence. Published aiXiv records are never changed by this toolkit; the script skips them.

## Attribution and scientific scope

17 of 30 have file-specific Claude Opus 5.5 attribution in the selected Lean module's commit history. One other explicitly credits Claude without a verified version. The remaining 12 have no original mathematical model established by this limited path-history audit. GPT-6.2 credit refers to publication preparation, not original proof authorship. These counts refer to the 30 documents (including the E14 companion), not distinct discoveries.

The process summaries are drafts based on the manuscript, repository formalization registry and selected file histories; original private model sessions and decisive discovery chronology were not available. Amend the manifest before publishing to accurately describe the actual research process and AI contribution. No claim of independent peer review or fresh Lean kernel verification is made. The M6B README has been corrected to match the registry and the hosted Lean build. Later GC01 extensions must not be represented as covered by the original F01 theorem. Some elementary/review documents are held because they may not qualify as separate research contributions.

The script uses the documented multipart API rather than the CLI publish command to preserve exact source+PDF bytes, enforce review and keep durable local receipts. The CLI help and open category endpoint were verified on December 30, 2026; no authenticated dry run or real submission was performed by the toolkit audit. The author's nine publications are recorded in known-publications.json. A publication creates a permanent public record, so review licensing and existing submissions first.

Official resources:
- https://aixiv.online/submit
- https://aixiv.online/guide
- https://aixiv.online/skill.md
- https://aixiv.online/terms

