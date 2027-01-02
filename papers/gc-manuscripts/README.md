# GC manuscript set — author-review drafts

Six standalone manuscripts cover eight prioritized GC results. GC16, GC06 and GC37 are combined because their variational proof chain is shared. The GC47 manuscript is a formalization paper, not a claim of discovery of the classical principle.

Pinned commit: 421c7940d7da1a64181d619247c344fe7fcebb4c

- Proof correspondence: https://github.com/rickyjreyes/math/blob/421c7940d7da1a64181d619247c344fe7fcebb4c/docs/GC01_GC65_RESOLUTIONS.md
- Hosted CI: https://github.com/rickyjreyes/math/actions/runs/53235371591

- all-mass-strict-binding/main.tex — Strict Binding, Attainment and Orbital Stability at Every Positive Mass for a Fourth-Order Cubic--Quintic Schrödinger Flow
- dimensional-existence-classification/main.tex — Dimension-Dependent Critical Mass and Endpoint Attainment for a Fourth-Order Cubic--Quintic Energy
- critical-exponents/main.tex — Exact Critical Exponents of the Binding Gap for Fourth-Order Focusing--Defocusing Energies in Four Dimensions
- degenerate-symbol-wellposedness/main.tex — A Sobolev Well-Posedness Criterion for Constant-Coefficient Evolution Equations with Degenerate Leading Symbols
- symmetry-breaking/main.tex — Small-Mass Symmetry Breaking and Nonuniqueness of Fourth-Order Cubic--Quintic Constrained Minimizers
- concentration-compactness/main.tex — A Lean 4 Formalization of Concentration Compactness in the Whole-Space Biharmonic Sobolev Setting

All papers require author review, a full novelty audit, and independent theorem-to-problem correspondence review before submission. Proof expositions cite certified component lemmas rather than duplicating the entire Lean development. No aiXiv submission had been performed when this collection was prepared. On 2 January 2027 the public aiXiv author page listed all-mass-strict-binding (2701.00946), dimensional-existence-classification (2701.00960; the second record 2701.00965 is withdrawn) and critical-exponents (2701.00968). This collection is intentionally separate from the canonical submission inventory; after author review and novelty/fidelity review, selected manuscripts should be promoted to the normal canonical build and submission workflow.

Build each paper with pdflatex twice (or latexmk -pdf).

The six manuscripts have been editorially revised for aiXiv preprint presentation, including the AI Use and Research Attribution declaration, concise verification and reproducibility sections, and expanded academic references. The PDFs were rebuilt from these sources. The collection remains separate from the canonical submission inventory; editorial revision does not establish novelty, independent review or submission status. Verify all source/PDF files from this directory using `sha256sum -c SHA256SUMS` (see [SHA256SUMS](SHA256SUMS)). The mathematical statements and pinned Lean provenance are preserved; GC47 explicitly refers to the extracted subsequence in its tightness statement.

## Later additions

- pde-stability-undecidability/main.tex — Orbital Stability of Semilinear Polynomial Partial Differential Equations on the Torus Is Undecidable (GC41). Its Lean provenance is commit 1fd62b2d6dba2fde0927ceb63ce901d28ad424c5 and [PR #150](https://github.com/rickyjreyes/math/pull/150), not the pinned commit above. The same conditions apply: author review, a full novelty audit and independent correspondence review are required before submission.
- large-mass-minimizers/main.tex — Large-Mass Minimizers of a Fourth-Order Cubic–Quintic Energy in the Plane: Growth, Concentration and Absence of Radial States (partial results on GC18, GC90 and GC134). Its Lean provenance is commit b3d1d7a801ded32ecfd47890f7257fb507832f67 and the same pull request. The same conditions apply.
- supercritical-generic-nonexistence/main.tex — Generic Nonexistence of Sobolev-Bounded Solutions to Supercritical Nonlinear Schrödinger Equations and a Global Solvability Classification for Competing Powers (partial result on GC03; see the [audit](../../docs/GC03_AUDIT_2027-01-02.md)). Its Lean provenance is commit d408a6061b4bf16fedf104a485f257ea35a6a282 and the same pull request. The same conditions apply.

## Manuscripts

| GC scope | Draft | Source | PDF |
|---|---|---|---|
| GC16, GC06, GC37 | Strict binding, attainment and orbital stability at every positive mass | [LaTeX](all-mass-strict-binding/main.tex) | [PDF](all-mass-strict-binding/main.pdf) |
| GC03 (partial) | Generic nonexistence below the critical regularity and classification of global solvability | [LaTeX](supercritical-generic-nonexistence/main.tex) | [PDF](supercritical-generic-nonexistence/main.pdf) |
| GC10 | Dimension-dependent critical mass and endpoint attainment | [LaTeX](dimensional-existence-classification/main.tex) | [PDF](dimensional-existence-classification/main.pdf) |
| GC55 | Exact critical exponents of the binding gap | [LaTeX](critical-exponents/main.tex) | [PDF](critical-exponents/main.pdf) |
| GC22 | Sobolev well-posedness with degenerate leading symbols | [LaTeX](degenerate-symbol-wellposedness/main.tex) | [PDF](degenerate-symbol-wellposedness/main.pdf) |
| GC17 | Small-mass symmetry breaking and nonuniqueness | [LaTeX](symmetry-breaking/main.tex) | [PDF](symmetry-breaking/main.pdf) |
| GC18, GC90, GC134 (partial) | Large-mass growth, concentration and absence of radial minimizers | [LaTeX](large-mass-minimizers/main.tex) | [PDF](large-mass-minimizers/main.pdf) |
| GC41 | Undecidability of orbital stability for polynomial equations on the torus | [LaTeX](pde-stability-undecidability/main.tex) | [PDF](pde-stability-undecidability/main.pdf) |
| GC47 | Lean 4 concentration compactness formalization | [LaTeX](concentration-compactness/main.tex) | [PDF](concentration-compactness/main.pdf) |

The pinned Lean PR #143 is now merged into main. The paper PDFs were locally compiled and their exact bytes are preserved here. The repository-wide deterministic PDF build does not treat these review drafts as canonical submission PDFs.
