import Mathlib

/-!
GC41. On the unit circle, write D = ∂t + ∂x. The rational system
Du = 0, Dv = -uw, Dw = uv is solved in characteristic coordinates,
so x labels the point x+t at time t. Normalized Haar measure is
translation invariant. Constant equilibria have singleton translation
orbits. The decision input here is a fast rational name, not source code.
-/

open MeasureTheory
noncomputable section
namespace ReyesMath.GC41Transport

abbrev Circle1 := AddCircle (1 : ℝ)
local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
local notation "μ" => (AddCircle.haarAddCircle (T := (1 : ℝ)))
abbrev State := ℝ × ℝ × ℝ
abbrev Field := Circle1 → State

def evolve (z : State) (t : ℝ) : State :=
  (z.1, z.2.1 * Real.cos (z.1 * t) - z.2.2 * Real.sin (z.1 * t),
    z.2.1 * Real.sin (z.1 * t) + z.2.2 * Real.cos (z.1 * t))

theorem solves (z : State) (t : ℝ) :
    HasDerivAt (fun s => (evolve z s).1) 0 t ∧
    HasDerivAt (fun s => (evolve z s).2.1) (-(evolve z t).1 * (evolve z t).2.2) t ∧
    HasDerivAt (fun s => (evolve z s).2.2) ((evolve z t).1 * (evolve z t).2.1) t := by
  have h := (hasDerivAt_id' t).const_mul z.1
  refine ⟨hasDerivAt_const _ _, ?_, ?_⟩
  · convert (h.cos.const_mul z.2.1).sub (h.sin.const_mul z.2.2) using 1 <;>
      simp [evolve] <;> ring
  · convert (h.sin.const_mul z.2.1).add (h.cos.const_mul z.2.2) using 1 <;>
      simp [evolve] <;> ring

theorem initial (z : State) : evolve z 0 = z := by simp [evolve]

def rest (a : ℝ) : State := (0, a, 0)

theorem stationary (a t : ℝ) : evolve (rest a) t = rest a := by simp [rest, evolve]

def sq (a : ℝ) (z : State) := z.1 ^ 2 + (z.2.1 - a) ^ 2 + z.2.2 ^ 2

theorem conserved (z : State) (t : ℝ) : sq 0 (evolve z t) = sq 0 z := by
  simp only [sq, evolve, sub_zero]
  linear_combination (z.2.1 ^ 2 + z.2.2 ^ 2) * Real.sin_sq_add_cos_sq (z.1 * t)

def Hzero (f : Field) : Prop :=
  Measurable f ∧ Integrable (fun x => sq 0 (f x)) μ

theorem preserves_Hzero {f : Field} (hf : Hzero f) (t : ℝ) :
    Hzero (fun x => evolve (f x) t) := by
  have hc : Continuous (fun z : State => evolve z t) := by unfold evolve; fun_prop
  exact ⟨hc.measurable.comp hf.1, by simpa only [conserved] using hf.2⟩

def distanceSq (a : ℝ) (f : Field) (t : ℝ) : ℝ :=
  ∫ x, sq a (evolve (f x) t) ∂μ

/-- Squared radii give the same H⁰ neighborhoods. -/
def Stable (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f : Field, Hzero f →
    distanceSq a f 0 < δ → ∀ t : ℝ, 0 ≤ t → distanceSq a f t < ε

theorem stable_zero : Stable 0 := by
  intro ε hε
  refine ⟨ε,hε,fun f _ hf t _ => ?_⟩
  simpa only [distanceSq, conserved] using hf

theorem const_dist (a : ℝ) (z : State) (t : ℝ) :
    distanceSq a (fun _ => z) t = sq a (evolve z t) := by
  simp [distanceSq]

/-- A constant perturbation rotates the transverse component through π. -/
theorem stable_iff (a : ℝ) : Stable a ↔ a = 0 := by
  refine ⟨fun h => ?_, fun ha => by rw [ha]; exact stable_zero⟩
  by_contra hn
  have ha : 0 < a ^ 2 := sq_pos_of_ne_zero hn
  obtain ⟨δ,hδ,hs⟩ := h _ ha
  let b := Real.sqrt δ / 2
  have hb : 0 < b := by unfold b; positivity
  have hb2 : b ^ 2 < δ := by
    unfold b
    rw [div_pow, Real.sq_sqrt hδ.le]
    linarith
  let z : State := (b,a,0)
  have hz : Hzero (fun _ => z) := ⟨measurable_const, integrable_const _⟩
  have hd : distanceSq a (fun _ => z) 0 < δ := by
    rw [const_dist, initial]
    simpa [sq,z] using hb2
  have hbad := hs _ hz hd (Real.pi / b) (by positivity)
  rw [const_dist] at hbad
  have hp : b * (Real.pi / b) = Real.pi := by field_simp
  simp only [sq, evolve, z, hp, Real.cos_pi, Real.sin_pi] at hbad
  nlinarith [sq_nonneg b]

/-- Every observation is rational, with a fixed absolute error budget. -/
def Names (p : ℕ → ℚ) (a : ℚ) : Prop :=
  ∀ n, |(p n : ℝ) - (a : ℝ)| ≤ (1 / 2 : ℝ) ^ n

/-- Even the all-zero transcript cannot certify stability after any finite
number of observations. The second name is eventually constant. -/
theorem ambiguous_prefix (N : ℕ) :
    ∃ a : ℚ, ∃ p : ℕ → ℚ, Names p a ∧ (∀ n ≤ N, p n = 0) ∧
      (∀ n > N, p n = a) ∧ ¬ Stable (a : ℝ) := by
  let a : ℚ := (1 / 2 : ℚ) ^ N
  have ha : (a : ℝ) = (1 / 2 : ℝ) ^ N := by unfold a; push_cast <;> rfl
  refine ⟨a, fun n => if n ≤ N then 0 else a, ?_, ?_, ?_, ?_⟩
  · intro n
    by_cases h : n ≤ N
    · simp only [if_pos h, Rat.cast_zero, zero_sub, abs_neg, ha, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ N)]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    · simp only [if_neg h, sub_self, abs_zero]
      positivity
  · intro n h; exact if_pos h
  · intro n h; exact if_neg (not_le.mpr h)
  · rw [stable_iff, ha]
    positivity

/-- Finite observation at the zero name alone contradicts correctness
even on rational equilibria with eventually constant fast names. -/
theorem no_finite_decision :
    ¬ ∃ D : (ℕ → ℚ) → Prop,
      (∀ p a, Names p a → (∃ N : ℕ, ∀ n > N, p n = a) → (D p ↔ Stable (a : ℝ))) ∧
      (∃ N : ℕ, ∀ p : ℕ → ℚ, (∀ n ≤ N, p n = 0) → (D p ↔ D (fun _ => 0))) := by
  rintro ⟨D, hD, N, hN⟩
  have hz : Names (fun _ => 0) 0 := by
    intro n
    simp only [Rat.cast_zero, sub_self, abs_zero]
    positivity
  have hd := (hD _ _ hz ⟨0, fun _ _ => rfl⟩).mpr (by simpa only [Rat.cast_zero] using stable_zero)
  obtain ⟨a,p,hp,h0,he,hbad⟩ := ambiguous_prefix N
  exact hbad ((hD p a hp ⟨N,he⟩).mp ((hN p h0).mpr hd))

end ReyesMath.GC41Transport

#print axioms ReyesMath.GC41Transport.solves
#print axioms ReyesMath.GC41Transport.initial
#print axioms ReyesMath.GC41Transport.stationary
#print axioms ReyesMath.GC41Transport.conserved
#print axioms ReyesMath.GC41Transport.preserves_Hzero
#print axioms ReyesMath.GC41Transport.stable_zero
#print axioms ReyesMath.GC41Transport.const_dist
#print axioms ReyesMath.GC41Transport.stable_iff
#print axioms ReyesMath.GC41Transport.ambiguous_prefix
#print axioms ReyesMath.GC41Transport.no_finite_decision
