# aiXiv 2612.13263: version 3 revision note

**Status, December 31, 2026:** version 3 is live on aiXiv. This note is kept as the record of that revision; see [submission/](../../submission/README.md) for the current local PDF.

The reviewer is correct that the projection identities are classical and that version 2 lacked the formalization details. The revised manuscript explicitly cites Kreyszig and Grafakos, reframes the contribution as reproducible Lean formalization, explains E59/E62 as internal labels, and treats the annulus as a special case of arbitrary fixed masks.

Section 4 includes the actual definitions P and H and the exact statements of best_approx, e59, e59_fraction, fft_projector and mult_idem_iff_mem. It explains positive-period torus rescaling, normalized Haar measure, Fourier Hilbert basis transport, convergence and coefficient uniqueness, bounded multipliers, closedness and the equivalence to Mathlib's projection. Section 5 gives the bounded complex-valued symbol criterion and its proof on a basis vector, plus the converse. The formalization is pinned at e2db3ab523863086e2c151e1f61b2464dc34ebca (Lean/Mathlib v4.23.0, Mathlib tag commit 37df177aaa770670452312393d4e84aaad56e7b6); the TorusFourier.lean blob is identical to the historical certified proof source. The expanded axiom audit is in PR #136 and must be checked before publication. The research summary is separately documented, without invented private history.

No claim of a new classical theorem or open-problem solution is made.

Do not publish until fresh Lean build and dependency audit results are confirmed and the PDF/source hashes match. Use the new-version flow for 2612.13263, not the batch's new-paper workflow.
