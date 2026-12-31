# Manuscript coverage, initial pass

**Update, December 31, 2026.** The inventory below is a fixed snapshot of the pinned commit and is kept unchanged, including the PDF paths that existed then. Since it was written:

- The 16 new roots passed their [root-specific check](https://github.com/rickyjreyes/math/actions/runs/52868289108) on the manuscript branch.
- Each manuscript now has one PDF, beside its LaTeX source, with a descriptive name. The paths under `existing_pdf_paths_including_mirrors` in `summary.json` are historical.
- [check_manuscript_roots.py](check_manuscript_roots.py) checks every manuscript that has a `theorem-map.json`. The nonlinear curvature nonuniqueness paper now has one as well.
- [lean_nonregression.py](../../scripts/lean_nonregression.py) compares all Lean code with a baseline revision.

Pinned source commit: e280ef3aecaeafabf639f54bff6c322ff5422523.

All 210 original Lean files were fetched and SHA-checked. The lexical inventory found 4459 candidate declaration occurrences, including 3635 theorem/lemma occurrences. It is not an elaborated inventory or a novelty audit. The repository workflow at aca6e7a881d76f051d6798dce2d6e52769233034 succeeded and no Lean, toolchain or Lean workflow file differed in the compared trees. That does not prove every file or statement was built, nor certify paper prose. The new paper roots are mapped individually and still await a fresh run on the manuscript branch. The remaining unreviewed and related-module entries are an explicit work queue, not evidence that the results lack all existing publications. Coverage percentage of substantive validated theorems is unknown until semantic review is complete.

- existing-ledger-reference: 317
- new-root-mapped: 16
- related-module-only: 1856
- unreviewed: 2270

See summary.json, files-*.json and declarations-*.tsv.gz (gzip-compressed UTF-8 TSV). Existing manuscripts and DOI records are preserved; previous ledger references are recorded without expanding their scope. No external submission or license change is authorized. Cross-repository duplicate and Zenodo statement-level checking remains pending except where discussed in each new manuscript.
