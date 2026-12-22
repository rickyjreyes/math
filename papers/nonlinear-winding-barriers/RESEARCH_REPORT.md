# Nonlinear confinement criticality and dimension-dependent topological protection

**Richard J. Reyes** · WCT mathematical research draft · December 21, 2026

**Verdict**  `VALID_EXTENSION_NOVELTY_UNRESOLVED`

The answer is yes on fixed periodic domains in dimensions one through three, for low enough excess in the specified complex amplitude energy. Every trajectory starting strictly below the point-zero threshold has a uniform amplitude margin for all time. That margin follows from the energy. The flow preserves every component of torus winding. The model does not select a unique winding for arbitrary initial data.

## What matters for the next paper

A zero and a reversal of winding have different variational definitions. Let $B$ minimize the excess under a point-zero constraint and $C_q$ minimize the maximum excess on a continuous path between opposite ground waves. Use $V\delta^2/\beta$ as the unit of energy and write $\mathcal B,\mathcal M_q$ for their dimensionless values. Consider only nonzero minimizing $q$ in claims about reversal.

| Regime | Point cost | Reversal cost |
|---|---|---|
| Fixed torus, $d\le3$ | Positive, attained | Positive, at least the point cost |
| Single minimizing pair, sufficiently small positive $\delta$, $d\le3$ | Exactly equal to reversal | $1/6-2\delta/(27\lambda_{3q})+O(\delta^2)$ in normalized units |
| Periods $(2\pi,\pi,\pi)$ and $b=\beta=k_0=\mu=1$ | $\mathcal B\le 0.161908$ by an integer certificate | $0.165\le\mathcal M_q<1/6$ |
| Fixed torus, $d\ge4$ | Zero infimum even among smooth fields | Positive by projection, for any dimension |
| Expanding rectangular tori with side lengths at least one, $d\le3$, fixed positive $\delta$ | Total cost bounded above and below uniformly | Same two-sided bound on rings. Sharp higher-dimensional growth open |

Here $\lambda_j=b(|j|^2-k_0^2)^2-\mu_c$. The small-parameter neighborhood may shrink with geometry. When the only minimizing mode is zero there is no reversal between distinct ground waves.

The strongest result is the change from exact equality near onset to strict separation on the **same fixed three-dimensional box** as the parameter increases. A solver finding a cheap hole can substantially underestimate a switching cost. A separate proof shows that even in high dimension any two continuous nonvanishing endpoints of a sufficiently low-energy path have identical windings. Neither point capacity nor this model bounds the dimension of the physical universe.

## Deliverables

- [main.pdf](main.pdf) and [main.tex](main.tex) contain the complete manuscript, proofs and three vector figures. Run `pdflatex main.tex` twice from this directory with a current full TeX Live installation. Figure PDFs are included.
- [THEOREM_INVENTORY.md](THEOREM_INVENTORY.md) records the status of T1 through T7, the eight extensions and the source audit.
- [PROOFS.md](PROOFS.md) supplies a proof map, independent checks, additional corollaries and the integer certificate argument.
- [COUNTEREXAMPLES.md](COUNTEREXAMPLES.md) separates valid implications from failure cases and gives explicit GC204 endpoints.
- [NOVELTY_AUDIT.md](NOVELTY_AUDIT.md) records a direct prior-art match for the two-wave polynomial and a comparison with neighboring literature.
- [NUMERICAL_VALIDATION.md](NUMERICAL_VALIDATION.md) gives reproduction commands, results, convergence and limitations. [scripts](scripts) and [results](results) contain code and run data.
- [LEAN_VERIFICATION.md](LEAN_VERIFICATION.md) lists the 21 checked declarations and the mathematical inputs that remain external to Lean.

## Release and research decisions

The directive suggested Release 29. This draft reserves no number and changes no publication chronology. No Zenodo deposit, DOI request, merge or public announcement is part of this work. This repository was chosen because E13, E61, the scoped topology questions and their formal support are adjacent here. The named RCA repository was unavailable. The scalar comparison uses the accessible Release 28 sources documented in the inventory.

The analytical arguments are research proofs subject to review. The most useful independent check is an adversarial review of the uniform two-derivative expansion and the point constraint in Theorem 5, followed by the Fourier-to-integer conversion in Theorem 6. The tests and formal lemmas have narrower scopes. No continuum PDE, physical identification, global numerical optimality or publication priority is certified by CI.
