# M6B theorem-fidelity audit

Manuscript: [main.tex](main.tex) and [nonlinear-curvature-nonuniqueness.pdf](nonlinear-curvature-nonuniqueness.pdf). Both are **unchanged** by this audit.

- PDF SHA-256: `f899d1b24bb3b8dd33371cca4f4e82e23dba71bb20dfa0cbce4879bc3820c8e5`, equal to the `submission/manifest.json` entry (action "new submission"; `aixiv_id` null).
- LaTeX SHA-256 at `9a19e89c11a066ef94dc5824443ebb735413174b`: `8025226a4e445ce9f0c76cde4247f337070c0c376a832b606259e860564810eb`.

**Source of truth.** The Lean declarations below are copied verbatim, by script, at `9a19e89c11a066ef94dc5824443ebb735413174b`. [theorem-map.json](theorem-map.json) records mapping commit `faca51bfd8b4d3d8f29f022028ee3841f603d47a`. Draft PR 140 reports that the 16 M6B source blobs are unchanged since that commit.

**Verification receipt reused.** [Run 53032117313](https://github.com/rickyjreyes/math/actions/runs/53032117313) ("M6B actual continuum Lean counterexamples", success) at `777ddc68f419ec7ec7bcbe508f582d8bc6ab6a77`. The compare view from `777ddc68` to `9a19e89c11a066ef94dc5824443ebb735413174b` shows no change under `lean/MathProofs/M6B*`. No Lean file was changed and no build was rerun. [verify.lean](verify.lean) prints the axioms.

**Relation to existing documentation.** This file adds the declaration-level comparison that the fidelity protocol requires (verbatim statements, then hypothesis-by-hypothesis and conclusion-by-conclusion comparisons, omitted consequences, literature). It builds on, and does not repeat:
- [docs/M6B_LEAN_MANUSCRIPT_MAPPING.md](../../docs/M6B_LEAN_MANUSCRIPT_MAPPING.md), the name-level mapping and CI history;
- the README;
- draft PR 140 (`docs/M6B_AI_XIV_AND_D4_PUBLICATION_AUDIT_2026-12-31.md`), the publication provenance and the D4 decision.

**Classification (A–E): C.** Exact, restricted, model-specific counterexamples about the repository's own operator. The manuscript cites no external literature, and no prior publication of these statements was located. The unregularized quotient $-\Delta\psi/\psi$ is a classical expression: it is the local energy $(H\psi)/\psi$ of variational quantum Monte Carlo with $H=-\Delta$ (Foulkes, Mitas, Needs and Rajagopal, Rev. Mod. Phys. 73 (2001) 33–83), and it is constant exactly on eigenfunctions. However, the nonuniqueness of the regularized closure and the noninjectivity modulo phase are statements about the M6B regularization specifically. No priority claim beyond that is made.

## Definitions

**`ReyesMath.M6B.denominator`** — `lean/MathProofs/M6BCurvature.lean`, line 22 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
def denominator (ε α lam S s : ℝ) : ℝ :=
  s + ε ^ 2 * Real.exp (-2 * α * s) * (1 + lam * s / (S + s))
```
**`ReyesMath.M6B.curvature`** — `lean/MathProofs/M6BCurvature.lean`, line 27 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
def curvature (ε α lam S : ℝ) (z w : ℂ) : ℂ :=
  -(w * (starRingEnd ℂ) z) /
    ((denominator ε α lam S (Complex.normSq z) : ℝ) : ℂ)
```
**`ReyesMath.M6B.laplacianD`** — `lean/MathProofs/M6BDimensionalField.lean`, line 24 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
def laplacianD (d : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  InnerProductSpace.laplacian ψ
```
**`ReyesMath.M6B.fieldCurvatureD`** — `lean/MathProofs/M6BDimensionalField.lean`, line 31 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
def fieldCurvatureD (d : ℕ) (ε α lam S : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  curvature ε α lam S (ψ x) (laplacianD d ψ x)
```
**`ReyesMath.M6B.IsAdmissibleRegularization`** — `lean/MathProofs/M6BDimensionalField.lean`, line 253 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
def IsAdmissibleRegularization (ε α lam S : ℝ) : Prop :=
  ContDiff ℝ ⊤ (fun p : ℂ × ℂ =>
    curvature ε α lam S p.1 p.2) ∧
  (∀ s : ℝ, 0 ≤ s → 0 < denominator ε α lam S s) ∧
  denominator ε α lam S 0 = ε ^ 2 ∧
  (∀ w : ℂ, curvature ε α lam S 0 w = 0) ∧
  (∀ u z w : ℂ, ‖u‖ = 1 →
    curvature ε α lam S (u * z) (u * w) =
      curvature ε α lam S z w) ∧
  (∀ z w : ℂ, z ≠ 0 →
    Filter.Tendsto (fun δ : ℝ => curvature δ α lam S z w)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(w / z))))
```
**`ReyesMath.M6B.openSquare`** — `lean/MathProofs/M6BFubini.lean`, line 21 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
def openSquare : Set (ℝ × ℝ) :=
  Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 Real.pi
```
**`ReyesMath.M6B.planarSquareMass`** — `lean/MathProofs/M6BFubini.lean`, line 25 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
def planarSquareMass (ψ : ℝ → ℝ → ℂ) : ℝ :=
  ∫ p in openSquare, Complex.normSq (ψ p.1 p.2)
    ∂((volume : Measure ℝ).prod volume)
```
**`ReyesMath.M6B.squareInterior`** — `lean/MathProofs/M6BManuscript.lean`, line 21 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
def squareInterior (x y : ℝ) : Prop :=
  0 < x ∧ x < Real.pi ∧ 0 < y ∧ y < Real.pi
```
**`ReyesMath.M6B.onSquareEdge`** — `lean/MathProofs/M6BStationary.lean`, line 101 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
def onSquareEdge (x y : ℝ) : Prop :=
  x = 0 ∨ x = Real.pi ∨ y = 0 ∨ y = Real.pi
```
**`ReyesMath.M6B.canonicalStationaryMap`** — `lean/MathProofs/M6BStationaryTheorem.lean`, line 20 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
def canonicalStationaryMap (ε α : ℝ) (ψ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  curvature ε α 0 1 (ψ x y) (laplaceComplex ψ x y)
```

## Proposition 1.1 (Node safety and the unregularized limit), label `prop:basic`

**`ReyesMath.M6B.denominator_pos`** — `lean/MathProofs/M6BCurvature.lean`, line 33 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
theorem denominator_pos (ε α lam S s : ℝ)
    (hε : 0 < ε) (hlam : 0 ≤ lam) (hS : 0 < S) (hs : 0 ≤ s) :
    0 < denominator ε α lam S s
```
**`ReyesMath.M6B.fieldCurvatureD_at_node`** — `lean/MathProofs/M6BDimensionalField.lean`, line 105 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
theorem fieldCurvatureD_at_node (d : ℕ)
    (ε α lam S : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (hnode : ψ x = 0) :
    fieldCurvatureD d ε α lam S ψ x = 0
```
**`ReyesMath.M6B.fieldCurvatureD_downarrow_zero`** — `lean/MathProofs/M6BDimensionalField.lean`, line 116 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
theorem fieldCurvatureD_downarrow_zero (d : ℕ)
    (α lam S : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (hψx : ψ x ≠ 0) :
    Filter.Tendsto
      (fun ε : ℝ => fieldCurvatureD d ε α lam S ψ x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(laplacianD d ψ x / ψ x)))
```
**`ReyesMath.M6B.fieldCurvatureD_phase_invariant_on_open`** — `lean/MathProofs/M6BDimensionalField.lean`, line 90 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
theorem fieldCurvatureD_phase_invariant_on_open (d : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (hψ : ContDiffOn ℝ 2 ψ Ω)
    (u : ℂ) (hu : ‖u‖ = 1)
    (ε α lam S : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ Ω) :
    fieldCurvatureD d ε α lam S (fun y => u * ψ y) x =
      fieldCurvatureD d ε α lam S ψ x
```

| Lean hypothesis | Manuscript | Comparison |
|---|---|---|
| `hε : 0 < ε`, `hs : 0 ≤ s` | ε > 0, s ≥ 0 | identical |
| `hlam : 0 ≤ lam`, `hS : 0 < S` | canonical operator = `lam = 0` | Lean is more general: it covers the whole family. At `lam = 0`, `denominator ε α 0 S s = s + ε²e^{-2αs}` for every S > 0, which is (eq:denominator) |
| `hnode : ψ x = 0` (no regularity) | C² field, zero of ψ | Lean is more general |
| `hψx : ψ x ≠ 0` (no regularity) | C² field, ψ ≠ 0 | Lean is more general: pointwise, with the Mathlib Laplacian |
| `hΩ : IsOpen Ω`, `hψ : ContDiffOn ℝ 2 ψ Ω`, `hx : x ∈ Ω`, `‖u‖ = 1` | Ω open, ψ ∈ C²(Ω), constant θ | identical (u = e^{iθ}) |

| Lean conclusion | Manuscript | Comparison |
|---|---|---|
| `0 < denominator ε α lam S s` | D_ε(s) > 0 | identical at lam = 0 |
| `fieldCurvatureD d ε α lam S ψ x = 0` | N[ψ] = 0 at zeros of ψ | identical |
| `Tendsto (fun ε => fieldCurvatureD …) (𝓝[>] 0) (𝓝 (-(laplacianD d ψ x / ψ x)))` | (eq:unreg) | identical |
| `fieldCurvatureD … (fun y => u * ψ y) x = fieldCurvatureD … ψ x` | (eq:invariance) | identical |

**Omitted consequences.** None.

## Theorem 2.1 (The stated structural axioms do not select a unique closure), label `thm:closure`

**`ReyesMath.M6B.manuscript_closure_nonuniqueness_all_dimensions`** — `lean/MathProofs/M6BDimensionalField.lean`, line 270 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
theorem manuscript_closure_nonuniqueness_all_dimensions
    (d : ℕ) (hd : 1 ≤ d)
    (ε α S : ℝ) (hε : 0 < ε) (hS : 0 < S) :
    (∀ lam : ℝ, 0 ≤ lam → IsAdmissibleRegularization ε α lam S) ∧
    Set.Infinite (Set.range
      (fun k : ℕ => fun p : ℂ × ℂ =>
        curvature ε α (k : ℝ) S p.1 p.2)) ∧
    (∀ lam mu : ℝ, 0 ≤ lam → 0 ≤ mu → lam ≠ mu →
      ∃ ψ : EuclideanSpace ℝ (Fin d) → ℂ,
        ContDiff ℝ ⊤ ψ ∧
        ∃ x : EuclideanSpace ℝ (Fin d),
          fieldCurvatureD d ε α lam S ψ x ≠
            fieldCurvatureD d ε α mu S ψ x)
```

| Lean hypothesis | Manuscript | Comparison |
|---|---|---|
| `hd : 1 ≤ d` | d ≥ 1 | identical |
| `hε : 0 < ε` | ε > 0 | identical |
| `α : ℝ` | α ∈ ℝ | identical |
| `hS : 0 < S` | S₀ > 0 | identical |

| Lean conclusion | Manuscript | Comparison |
|---|---|---|
| `∀ lam ≥ 0, IsAdmissibleRegularization ε α lam S` | properties 1–5 for every λ ≥ 0 | identical. Property 1: joint `ContDiff` in the jet (ψ, Δψ) and positive denominator. Property 2: `curvature … 0 w = 0`. Property 3: unit `u`. Property 4: the `Tendsto` clause. Property 5: `denominator … 0 = ε ^ 2` |
| `Set.Infinite (Set.range fun k : ℕ => …)` | infinite family | identical (witnessed on the integer parameters) |
| `∀ lam mu ≥ 0, lam ≠ mu → ∃ ψ, ContDiff ℝ ⊤ ψ ∧ ∃ x, fieldCurvatureD … lam … ψ x ≠ fieldCurvatureD … mu … ψ x` | pairwise distinct operators | Lean is stronger than "distinct as operators": distinctness is witnessed by a globally smooth field on ℝ^d in every d ≥ 1 (the quadratic field 1 + ‖x‖², jet (1, 2d)) |
| `lam = 0` gives the canonical `denominator` | "The family includes the canonical M6B operator" | definitional: `denominator ε α 0 S s = s + ε²e^{-2αs}` |

**Omitted consequences.** None. The manuscript's remark that uniqueness under additional principles is not excluded is consistent with the Lean statement.

## Theorem 3.1 (Two inequivalent fields with identical curvature, Dirichlet data, and mass), label `thm:stationary`

**`ReyesMath.M6B.manuscript_stationary_noninjectivity`** — `lean/MathProofs/M6BManuscript.lean`, line 106 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
theorem manuscript_stationary_noninjectivity
    (ε α m : ℝ) (hε : 0 < ε) (hm : 0 < m) :
    ∃ F : ℝ × ℝ → ℝ,
      ContDiff ℝ ⊤ F ∧
      ∃ psiPlus psiMinus : ℝ → ℝ → ℂ,
        ContDiff ℝ ⊤ (fun p : ℝ × ℝ => psiPlus p.1 p.2) ∧
        ContDiff ℝ ⊤ (fun p : ℝ × ℝ => psiMinus p.1 p.2) ∧
        planarSquareMass psiPlus = m ∧
        planarSquareMass psiMinus = m ∧
        (∀ x y : ℝ, squareInterior x y →
          canonicalStationaryMap ε α psiPlus x y = (F (x, y) : ℂ) ∧
          canonicalStationaryMap ε α psiMinus x y = (F (x, y) : ℂ)) ∧
        (∀ x y : ℝ, onSquareEdge x y →
          psiPlus x y = 0 ∧ psiMinus x y = 0) ∧
        ¬ ∃ u : ℂ, ∀ x y : ℝ, squareInterior x y →
          psiMinus x y = u * psiPlus x y
```

| Lean hypothesis | Manuscript | Comparison |
|---|---|---|
| `hε : 0 < ε`, `α : ℝ` | ε > 0, α ∈ ℝ | identical |
| `hm : 0 < m` | m > 0 | identical |
| canonical map `curvature ε α 0 1` | canonical N | identical (lam = 0) |

| Lean conclusion | Manuscript | Comparison |
|---|---|---|
| `∃ F : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ F` | real F_m ∈ C^∞(Ω̄) | Lean is stronger: F is globally smooth on ℝ² |
| `ContDiff ℝ ⊤` for ψ₊ and ψ₋ on ℝ² | ψ± ∈ C^∞(Ω̄; ℂ) | Lean is stronger: globally smooth |
| `planarSquareMass ψ± = m` | ‖ψ‖²_{L²(Ω)} = m | identical (product Lebesgue measure on the open square) |
| `canonicalStationaryMap ε α ψ± x y = F (x, y)` on `squareInterior` | N[ψ] = F_m in Ω | identical |
| `ψ± x y = 0` on `onSquareEdge` | ψ = 0 on ∂Ω | identical |
| `¬ ∃ u : ℂ, ∀ x y, squareInterior x y → ψ₋ x y = u * ψ₊ x y` | ψ₋ ≠ e^{iθ}ψ₊ for every constant θ ∈ ℝ | **Lean is stronger**: it excludes every complex constant u, not only unit-modulus ones, and already on the open square. The manuscript states the unit-modulus consequence. |

**Omitted consequences.** **Recorded omission (protocol items 1–2).** The Lean conclusion "ψ₋ ≠ cψ₊ on Ω for every constant c ∈ ℂ" is stronger than the printed "ψ₋ ≠ e^{iθ}ψ₊". The manuscript and PDF are not edited here: the assignment says to reuse them, and the PDF hash is recorded in `submission/manifest.json`. **Recommendation for author decision:** state the conclusion with c ∈ ℂ in a revision. This needs no new proof.

## Proposition 4.1 (Phase invariance is not phase equivariance), unlabelled

**`ReyesMath.M6B.fieldCurvatureD_phase_invariant_on_open`** — `lean/MathProofs/M6BDimensionalField.lean`, line 90 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
theorem fieldCurvatureD_phase_invariant_on_open (d : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (hψ : ContDiffOn ℝ 2 ψ Ω)
    (u : ℂ) (hu : ‖u‖ = 1)
    (ε α lam S : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ Ω) :
    fieldCurvatureD d ε α lam S (fun y => u * ψ y) x =
      fieldCurvatureD d ε α lam S ψ x
```
**`ReyesMath.M6B.phase_invariant_not_equivariant`** — `lean/MathProofs/M6BPhaseNonEquivariance.lean`, line 31 at `9a19e89c11a066ef94dc5824443ebb735413174b`:

```lean
theorem phase_invariant_not_equivariant (ε α : ℝ) (hε : 0 < ε) :
    curvature ε α 0 1 ((-1 : ℂ) * 1) ((-1 : ℂ) * 1) =
      curvature ε α 0 1 1 1 ∧
    curvature ε α 0 1 ((-1 : ℂ) * 1) ((-1 : ℂ) * 1) ≠
      (-1 : ℂ) * curvature ε α 0 1 1 1
```

| Lean hypothesis | Manuscript | Comparison |
|---|---|---|
| `hε : 0 < ε`, `α : ℝ` | ε > 0, α ∈ ℝ | identical |
| first identity: as Proposition 1.1 | ψ ∈ C²(Ω), θ constant | identical |

| Lean conclusion | Manuscript | Comparison |
|---|---|---|
| invariance | N[e^{iθ}ψ] = N[ψ] | identical |
| jet witness: `curvature ε α 0 1 (-1 * 1) (-1 * 1) ≠ -1 * curvature ε α 0 1 1 1` | "in general N[e^{iθ}ψ] ≠ e^{iθ}N[ψ]" | identical as an existential statement, at the jet level (ψ, Δψ) = (1, 1) with u = −1. The proof text (any θ with e^{iθ} ≠ 1, field 1 + |x|²) is stronger than this declaration; that field-level evaluation has no separate declaration, as the README and the theorem map already note. |

**Omitted consequences.** The claim "for every θ with e^{iθ} ≠ 1" in the proof text is elementary algebra, but it is not a Lean declaration. This is recorded, not hidden.

## Other M6B declarations

The 16 M6B modules contain further lemmas, listed with their roles in the mapping document. Examples: `curvature_contDiff`, `every_closure_is_admissible`, `squarePlus_laplace`, `exact_stationary_counterexample`, `distinct_closures_on_actual_smooth_field`, `planarSquareMass_eq_sq_norm`, `laplacianD_phase`. Each is a component of the four statements above, or an earlier and weaker form of one (iterated-square mass; jet-level distinctness). None is a substantive theorem missing from the manuscript, with two exceptions:
- the stronger Theorem 3.1 conclusion recorded above;
- `distinct_closures_on_actual_smooth_field`, a second field-level witness for Theorem 2.1 in dimension 2, which is subsumed by the all-dimensions declaration.

## Scope preserved

- Neither theorem asserts nonuniqueness for a time-dependent evolution with identical initial data.
- The forcing F_m is constructed, not arbitrary.

## Provenance of this audit

- The M6B mathematics and manuscript are by Richard J. Reyes, with formalization history recorded in the repository.
- This audit was prepared on 1 January 2027 with Anthropic Claude, used through Claude Code. Statements were copied from the Lean source by script; the comparison tables were written and checked against the LaTeX.
- No new mathematics was added, and no source, manuscript or PDF byte was changed.
