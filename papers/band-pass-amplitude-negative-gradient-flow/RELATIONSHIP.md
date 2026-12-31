# How aiXiv 2612.13256 and 2612.13260 relate

Both papers are published by Richard J. Reyes and both records are retained. This note compares the current local sources, [main.tex](main.tex) and [E14_full_proof.tex](E14_full_proof.tex).

- **[2612.13256](https://aixiv.online/abs/2612.13256)**, *The Complex Swift–Hohenberg Equation on a Flat Torus: A Variational Exposition and Lean 4 Verification*. This is the primary paper. Cite it for the results and for the Lean verification.
- **[2612.13260](https://aixiv.online/abs/2612.13260)**, *The Band-Pass Lyapunov Functional Generates the Band-Pass Amplitude Equation: A Complete Variational and Energy-Dissipation Proof*. This is a companion that writes out the variational proof starting from the energy.

## Shared content

The papers use the same energy and the same equation, and their core results overlap almost entirely: the first variation, the negative gradient flow, the dissipation law, the centered Swift–Hohenberg form, the dispersion relation, and the energy lower bound with finite total dissipation. These identities are classical, as 2612.13256 states. **The two papers are not independent discoveries and should be counted as one result.**

## Differences

| | 2612.13256 | 2612.13260 |
|---|---|---|
| Purpose | Exposition with literature context and Lean correspondence | Companion proof of the variational identity |
| Coefficients in the main theorem | Any real r, a, b, β | a, b > 0 and β ≥ 0 (a later remark notes that the identities do not need β ≥ 0) |
| Solution regularity | C¹ in H² and continuous in H⁴ | C¹ in H⁴ |
| Energy balance | On [0, T] | On every subinterval [t₁, t₂] |
| Real and Wirtinger gradients | Separate section with the half-energy flow | Short remark |
| Lattice qualifications | Example of a missed shell, and a conditional proof that a finite shell is not invariant | Remark that an exact shell mode need not exist |
| Further remarks | None corresponding | Time-periodic solutions are stationary; the opposite fourth-order sign is not damping |
| Lean declaration map | Included | Refers to the repository registry |

The same Lean modules, [BandPassFlow](../../lean/MathProofs/BandPassFlow.lean) and [TorusFourier](../../lean/MathProofs/TorusFourier.lean), support both. `balance_interval` covers the subinterval form in the companion.

## Suggested wording for the author

Neither paper cites the other by its aiXiv ID. If 2612.13260 is revised to correct its title, this version note would make the relationship clear:

> This paper is a companion to aiXiv 2612.13256, which is the primary reference for these identities, their classical background and their Lean 4 verification. It gives a self-contained variational proof of the same core identities and does not claim an additional result. The title no longer uses internal project identifiers.

Any revision is the author's decision. Neither paper is withdrawn or replaced by this note.
