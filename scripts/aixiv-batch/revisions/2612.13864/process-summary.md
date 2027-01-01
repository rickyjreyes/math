This summary was compiled from the public commits, pull requests, issues and research notes of the repository. The original AI conversations were not available, so it does not reconstruct prompts or private reasoning.

**Question.** Plane waves can calibrate a second-order differential expression where the field is nonzero. The question was which second jets arise as limits of plane-wave jets where the field vanishes, and whether polynomial equations can test for them without dividing by the field. It arose within a larger classification problem for curvature operators, labelled GC08 in the repository.

**Steps in the record (November 24, 2026).**

1. A research note described the nodal limits by a compactness argument: the gradient vanishes and the Hessian is a complex multiple of $vv^T$ with $v$ real.
2. A first Lean module treated the polynomial test for nonzero fields only. Those equations do not settle the nodal case.
3. Adding the vanishing $2\times2$ minors, the alignment condition $\mathrm{Im}(\overline{H_{ij}}H_{kl})=0$ and symmetry gave a test that covers the nodes. The explicit path $(-ct^2,-ictv,cvv^T)$ shows that every such node is a limit of plane-wave jets.
4. The Lean proof was written before it could be compiled. Local Lean 4.23.0 output then led to repairs of two elementary inequality steps and of the closure argument. The theorem statements did not change.

**Manuscript.** Version 1 was prepared on December 30, 2026 from repository revision e280ef3, with a map from each numbered statement to its Lean theorem.

**Version 2.** The revision responds to review. It identifies the classical ingredient (complex symmetric matrices with vanishing $2\times2$ minors are the matrices $ww^T$, the quadratic Veronese variety) and separates it from the alignment condition, which forces $w$ to be a complex multiple of a real vector. It also explains the revision history and replaces the unfinished AI-use statement. No theorem or proof changed.

**AI use.** OpenAI ChatGPT (GPT-6.2) assisted with the exposition, source comparison and typesetting of version 1, as declared in the first manuscript revision (cb40723). Claude Opus 5.6 (Anthropic) handled publication infrastructure for version 1 (date line, verification notes, PDF build, submission manifest and checksums). For version 2 it audited the AI and revision records, wrote the comparison with the classical rank-one characterization, corrected the Lean module header and revised Appendix A. It changed no theorem, proof or Lean declaration. The original mathematics and Lean proof date from November 24, 2026. Their commits carry the author's name and no AI co-author line. GitHub records the research issue and pull requests as created through OpenAI's ChatGPT connector, so an OpenAI tool was used to file them. The records do not state its model version or how the ideas and proof scripts were divided between the author and the tool, and the original conversations were not available. No further attribution is made.

**Checking.** The Lean kernel checked the module and the axioms of the nine cited theorems. The evidence for each statement above is listed in papers/closed-plane-wave-jet-locus/PROVENANCE.md in the repository.
