import Mathlib

namespace ReyesMath.MultiplicativeSelection

-- Integral identity after division of each virial by its positive inverse size.
theorem dilation_bound (A B C K u v j₁ j₂ : ℝ)
    (hc : 0 < C) (hu : 0 < u) (hv : u ≤ v)
    (h₁ : 4*A*u^2+C*u+j₁ = B) (h₂ : 4*A*v^2+2*C*v+j₂ = B)
    (hi : j₁ ≤ 4*K*u^2) (hj : 0 ≤ j₂) :
    A * ((v/u)^2-1) < K := by
  have hm : 0 < C*(2*v-u) := mul_pos hc (by linarith)
  have h : A*(v^2-u^2) < K*u^2 := by linarith
  rw [div_pow, div_sub_one (by positivity : u^2 ≠ 0), ← mul_div_assoc]
  exact (div_lt_iff₀ (by positivity : 0 < u^2)).2 h

theorem quotient_envelope (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (x+4)/(x+1)^2 ∧ (x+4)/(x+1)^2 ≤ 4 := by
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < (x+1)^2)).2
    nlinarith [sq_nonneg x]

theorem quotient_derivative (x : ℝ) (hx : 0 ≤ x) :
    4/(1+x)-3*x/(1+x)^2 = (x+4)/(1+x)^2 := by
  have h : 0 < 1+x := by positivity
  field_simp
  ring

-- Markov transition observables are exact differences of vertex labels.
theorem telescoping (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (x (i+1) - x i)) = x n - x 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem gauge_eigenmode {ι : Type*} [Fintype ι] (P : ι → ι → ℂ)
    (d f : ι → ℂ) (l : ℂ) (hd : ∀ i, d i ≠ 0)
    (h : ∀ i, ∑ j, P i j * f j = l * f i) (i : ι) :
    (∑ j, (d i * P i j / d j) * (d j * f j)) = l * (d i * f i) := by
  calc
    _ = ∑ j, d i * (P i j * f j) := by
      apply Finset.sum_congr rfl
      intro j _
      field_simp [hd j]
    _ = _ := by rw [← Finset.mul_sum, h]; ring

theorem arbitrary_retention (m f : ℝ) (hm : 0 < m) (hf : 0 < f) (hg : f ≤ 1) :
    ∃ rem loss : ℝ, 0 < rem ∧ 0 ≤ loss ∧ rem+loss=2*m ∧ rem/(2*m)=f := by
  refine ⟨2*m*f,2*m*(1-f),by positivity,mul_nonneg (by positivity) (by linarith),by ring,?_⟩
  field_simp

theorem phase_gain (r g : ℝ) (hr : 0 < r) : 1 < g*r ↔ 1/r < g :=
  (div_lt_iff₀ hr).symm

-- No unbounded geometric inverse-radius ladder at fixed shape and additive norm.
theorem finite_ladder (A B C u r : ℝ) (n : ℕ) (ha : 0 < A)
    (hc : 0 < C) (hu : 0 < u) (hr : 1 ≤ r) (j : ℝ) (hj : 0 ≤ j)
    (h : 4*A*(u*r^n)^2 + C*2^n*(u*r^n) + j = B) :
    (2*r)^n < B/(C*u) := by
  have hr' : 0 < r := by linarith
  apply (lt_div_iff₀ (mul_pos hc hu)).2
  rw [mul_pow]
  have hp : 0 < 4*A*(u*r^n)^2 := by positivity
  linarith

end ReyesMath.MultiplicativeSelection
#print axioms ReyesMath.MultiplicativeSelection.dilation_bound
#print axioms ReyesMath.MultiplicativeSelection.quotient_envelope
#print axioms ReyesMath.MultiplicativeSelection.quotient_derivative
#print axioms ReyesMath.MultiplicativeSelection.telescoping
#print axioms ReyesMath.MultiplicativeSelection.gauge_eigenmode
#print axioms ReyesMath.MultiplicativeSelection.arbitrary_retention
#print axioms ReyesMath.MultiplicativeSelection.phase_gain
#print axioms ReyesMath.MultiplicativeSelection.finite_ladder
