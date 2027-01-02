import Mathlib

/-!
# GC24: Dirac analysis of `L = ½(∂φ)² - (a/2)(□φ)² - V(φ)`, `a ≠ 0`

Two introductions of auxiliary variables are treated.

* Auxiliary field: `L₁ = ½(∂φ)² + ∂χ·∂φ + χ²/(2a) - V(φ)`, equivalent to `L` through
  `χ = a □φ` (`auxiliary_solution`).  The Legendre map is a bijection (`legendre_bijective`), so there
  are no constraints at all.
* Velocity variable with multiplier: `L₂ = ½ψ² - ½|∇φ|² - (a/2)(ψ_t - Δφ)² - V(φ) + λ(φ_t - ψ)`.
  The primary constraints are exactly `p_φ = λ`, `p_λ = 0` (`primary_constraints`); they are second
  class with bracket `-1` (`bracket_constraints`), and their conservation fixes the two multipliers
  (`multipliers_unique`), so there are no secondary constraints.

In both formulations the reduced Hamiltonian, a functional of smooth compactly supported fields on
`ℝ^d`, is unbounded below for every function `V` (`hamiltonian₁_unbounded`, `hamiltonian₂_unbounded`).
-/

open Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC24

/-! ### Auxiliary field -/

/-- The auxiliary terms `-χ□φ + χ²/(2a)` have the unique stationary point `χ = a □φ`, where they
equal `-(a/2)(□φ)²`; `-χ□φ` and `∂χ·∂φ` differ by a divergence. -/
theorem auxiliary_solution {a : ℝ} (ha : a ≠ 0) (b χ : ℝ) :
    (deriv (fun χ : ℝ => -χ * b + χ ^ 2 / (2 * a)) χ = 0 ↔ χ = a * b) ∧
      -(a * b) * b + (a * b) ^ 2 / (2 * a) = -(a / 2) * b ^ 2 := by
  constructor
  · have h : HasDerivAt (fun χ : ℝ => -χ * b + χ ^ 2 / (2 * a)) (-b + χ / a) χ := by
      have h1 := (((hasDerivAt_id χ).neg.mul_const b).add
        (((hasDerivAt_id χ).pow 2).div_const (2 * a)))
      refine h1.congr_deriv ?_
      simp
      field_simp
    rw [h.deriv]
    constructor
    · intro h2
      have h3 : χ / a = b := by linarith
      rw [← h3]; field_simp
    · rintro rfl
      field_simp
      ring
  · field_simp
    ring

/-- The velocity-dependent part of `L₁`; `w` collects the terms without velocities. -/
def L₁ (w : ℝ) (v : ℝ × ℝ) : ℝ := 1 / 2 * v.1 ^ 2 + v.1 * v.2 - w

/-- The momenta `p_φ = φ_t + χ_t`, `p_χ = φ_t`. -/
def legendre₁ (v : ℝ × ℝ) : ℝ × ℝ := (v.1 + v.2, v.1)

theorem legendre₁_eq (w : ℝ) (v : ℝ × ℝ) :
    legendre₁ v = (fderiv ℝ (L₁ w) v (1, 0), fderiv ℝ (L₁ w) v (0, 1)) := by
  have h1 : HasFDerivAt (fun v : ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) v := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ => v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) v := hasFDerivAt_snd
  have h := (((h1.pow 2).const_mul (1 / 2 : ℝ)).add (h1.mul h2)).sub_const w
  have h' : fderiv ℝ (L₁ w) v = _ := h.fderiv
  rw [h', legendre₁]
  ext <;> simp

/-- **No constraints**: the Legendre map is a bijection. -/
theorem legendre_bijective : Function.Bijective legendre₁ := by
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [legendre₁, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, by linarith [h.1, h.2]⟩
  · rintro ⟨p, q⟩
    exact ⟨(q, p - q), by simp [legendre₁]⟩

/-- The Hamiltonian density as a function of the momenta. -/
def H₁ (w : ℝ) (p : ℝ × ℝ) : ℝ := p.1 * p.2 - 1 / 2 * p.2 ^ 2 + w

theorem legendre_transform₁ (w : ℝ) (v : ℝ × ℝ) :
    H₁ w (legendre₁ v) = (legendre₁ v).1 * v.1 + (legendre₁ v).2 * v.2 - L₁ w v := by
  simp only [H₁, legendre₁, L₁]
  ring

/-! ### Velocity variable with multiplier -/

/-- `L₂` as a function of the velocities of `φ, ψ, λ`, at given `ψ, λ`, `D = Δφ`, and
`w = ½|∇φ|² + V(φ)`. -/
def L₂ (a ψ lam D w : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  1 / 2 * ψ ^ 2 - a / 2 * (v 1 - D) ^ 2 + lam * (v 0 - ψ) - w

/-- The momenta conjugate to `φ, ψ, λ`. -/
def legendre₂ (a lam D : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![lam, -a * (v 1 - D), 0]

theorem legendre₂_eq (a ψ lam D w : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    legendre₂ a lam D v i = fderiv ℝ (L₂ a ψ lam D w) v (Pi.single i 1) := by
  have h : ∀ j : Fin 3, HasFDerivAt (fun v : Fin 3 → ℝ => v j)
      (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ) v := fun j => hasFDerivAt_apply j v
  have h1 := ((((((h 1).sub_const D).pow 2).const_mul (a / 2)).const_sub (1 / 2 * ψ ^ 2)).add
    (((h 0).sub_const ψ).const_mul lam)).sub_const w
  have h' : fderiv ℝ (L₂ a ψ lam D w) v = _ := h1.fderiv
  rw [h']
  fin_cases i <;> simp [legendre₂] <;> ring

/-- **The primary constraints** are exactly `p_φ = λ` and `p_λ = 0`. -/
theorem primary_constraints {a : ℝ} (ha : a ≠ 0) (lam D : ℝ) :
    range (legendre₂ a lam D) = {p | p 0 = lam ∧ p 2 = 0} := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h2⟩
    refine ⟨![0, D - p 1 / a, 0], funext fun i => ?_⟩
    fin_cases i
    · simp [legendre₂, h0]
    · simp [legendre₂]
      field_simp
    · simp [legendre₂, h2]

/-- The canonical Hamiltonian on the primary constraint surface. -/
def H₂ (a ψ lam D w pψ : ℝ) : ℝ := -pψ ^ 2 / (2 * a) + pψ * D + lam * ψ - 1 / 2 * ψ ^ 2 + w

theorem legendre_transform₂ {a : ℝ} (ha : a ≠ 0) (ψ lam D w : ℝ) (v : Fin 3 → ℝ) :
    H₂ a ψ lam D w (legendre₂ a lam D v 1) =
      ∑ i, legendre₂ a lam D v i * v i - L₂ a ψ lam D w v := by
  simp only [H₂, legendre₂, L₂, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp
  ring

/-- The canonical Poisson bracket in the local variables `(φ, ψ, λ)` and their momenta.  The
constraints contain no spatial derivatives, so their field brackets are this matrix times `δ(x-y)`. -/
def bracket (f g : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ) (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  ∑ i, (fderiv ℝ f z (Pi.single i 1, 0) * fderiv ℝ g z (0, Pi.single i 1) -
    fderiv ℝ f z (0, Pi.single i 1) * fderiv ℝ g z (Pi.single i 1, 0))

/-- The constraint `p_φ - λ`. -/
def C₁ (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ := z.2 0 - z.1 2
/-- The constraint `p_λ`. -/
def C₂ (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ := z.2 2

/-- **The constraints are second class.** -/
theorem bracket_constraints (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    bracket C₁ C₂ z = -1 ∧ bracket C₂ C₁ z = 1 ∧ bracket C₁ C₁ z = 0 ∧ bracket C₂ C₂ z = 0 := by
  have hq : ∀ j : Fin 3, HasFDerivAt (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => z.1 j)
      ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ _ _)) z :=
    fun j => ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).hasFDerivAt
  have hp : ∀ j : Fin 3, HasFDerivAt (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) => z.2 j)
      ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ _ _)) z :=
    fun j => ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).hasFDerivAt
  have h1 : fderiv ℝ C₁ z = _ := ((hp 0).sub (hq 2)).fderiv
  have h2 : fderiv ℝ C₂ z = _ := (hp 2).fderiv
  simp only [bracket, h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three, Pi.single_apply]

/-- **No secondary constraints.** With total Hamiltonian `H₂ + u₁C₁ + u₂C₂`, conservation of the two
constraints has exactly one solution `(u₁, u₂)`, whatever the brackets `A₁ = {C₁, H₂}` and
`A₂ = {C₂, H₂}` are. -/
theorem multipliers_unique (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (A₁ A₂ : ℝ) :
    ∃! u : ℝ × ℝ, A₁ + u.1 * bracket C₁ C₁ z + u.2 * bracket C₁ C₂ z = 0 ∧
      A₂ + u.1 * bracket C₂ C₁ z + u.2 * bracket C₂ C₂ z = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := bracket_constraints z
  rw [h1, h2, h3, h4]
  refine ⟨(-A₂, A₁), ⟨by ring, by ring⟩, fun u hu => ?_⟩
  obtain ⟨e1, e2⟩ := hu
  ext
  · simp only; linarith
  · simp only; linarith

/-! ### The reduced Hamiltonians -/

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Smooth compactly supported fields. -/
def Test (f : E → ℝ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f

/-- The Laplacian. -/
def lapl (φ : E → ℝ) (x : E) : ℝ :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)

/-- The Hamiltonian of the auxiliary-field formulation, normalized to vanish on the zero field. -/
def hamiltonian₁ (a : ℝ) (V : ℝ → ℝ) (φ χ pφ pχ : E → ℝ) : ℝ :=
  ∫ x, H₁ (1 / 2 * ‖gradient φ x‖ ^ 2 + inner ℝ (gradient χ x) (gradient φ x) -
    χ x ^ 2 / (2 * a) + (V (φ x) - V 0)) (pφ x, pχ x)

/-- The Hamiltonian of the multiplier formulation on the constraint surface `λ = p_φ`, `p_λ = 0`,
normalized to vanish on the zero field. -/
def hamiltonian₂ (a : ℝ) (V : ℝ → ℝ) (φ ψ pφ pψ : E → ℝ) : ℝ :=
  ∫ x, H₂ a (ψ x) (pφ x) (lapl φ x) (1 / 2 * ‖gradient φ x‖ ^ 2 + (V (φ x) - V 0)) (pψ x)

theorem exists_test : ∃ b : E → ℝ, Test b ∧ 0 < ∫ x, b x ^ 2 := by
  let f : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨f, ⟨f.contDiff, f.hasCompactSupport⟩, ?_⟩
  refine (f.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero ?_ (x := 0)
    (fun x => sq_nonneg _) ?_
  · exact f.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  · rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)]
    norm_num

theorem test_zero : Test (fun _ : E => 0) := ⟨contDiff_const, HasCompactSupport.zero⟩

theorem test_smul {b : E → ℝ} (hb : Test b) (s : ℝ) : Test fun x => s * b x :=
  ⟨contDiff_const.mul hb.1, hb.2.mul_left⟩

/-- **The reduced Hamiltonian is unbounded below for every potential (auxiliary field).** -/
theorem hamiltonian₁_unbounded (a : ℝ) (V : ℝ → ℝ) (B : ℝ) :
    ∃ φ χ pφ pχ : E → ℝ, Test φ ∧ Test χ ∧ Test pφ ∧ Test pχ ∧
      hamiltonian₁ a V φ χ pφ pχ < B := by
  obtain ⟨b, hb, hpos⟩ := exists_test (d := d)
  obtain ⟨s, hs⟩ : ∃ s, s = -((|B| + 1) / ∫ x, b x ^ 2) := ⟨_, rfl⟩
  refine ⟨fun _ => 0, fun _ => 0, fun x => s * b x, b, test_zero, test_zero, test_smul hb s, hb, ?_⟩
  have h : hamiltonian₁ a V (fun _ : E => 0) (fun _ => 0) (fun x => s * b x) b =
      (s - 1 / 2) * ∫ x, b x ^ 2 := by
    rw [hamiltonian₁, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [H₁, gradient]
    ring
  rw [h, sub_mul, hs, neg_mul, div_mul_cancel₀ _ hpos.ne']
  linarith [neg_abs_le B]

/-- **The reduced Hamiltonian is unbounded below for every potential (multiplier).** -/
theorem hamiltonian₂_unbounded (a : ℝ) (V : ℝ → ℝ) (B : ℝ) :
    ∃ φ ψ pφ pψ : E → ℝ, Test φ ∧ Test ψ ∧ Test pφ ∧ Test pψ ∧
      hamiltonian₂ a V φ ψ pφ pψ < B := by
  obtain ⟨b, hb, hpos⟩ := exists_test (d := d)
  obtain ⟨s, hs⟩ : ∃ s, s = -((|B| + 1) / ∫ x, b x ^ 2) := ⟨_, rfl⟩
  refine ⟨fun _ => 0, b, fun x => s * b x, fun _ => 0, test_zero, hb, test_smul hb s, test_zero, ?_⟩
  have h : hamiltonian₂ a V (fun _ : E => 0) b (fun x => s * b x) (fun _ => 0) =
      (s - 1 / 2) * ∫ x, b x ^ 2 := by
    rw [hamiltonian₂, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [H₂, gradient]
    ring
  rw [h, sub_mul, hs, neg_mul, div_mul_cancel₀ _ hpos.ne']
  linarith [neg_abs_le B]

end ReyesMath.GC24
