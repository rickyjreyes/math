import Mathlib

/-!
# Fractional-root branches of the flat toroidal spectrum `N(a,b) = a² + 2b²`

Exact algebra behind `papers/fractional-root/`. Nothing here selects a branch for a
physical system: these theorems state what the spectrum and the scale-winding map
contain, and one way the spectrum differs from an unrestricted set of integers.
-/

namespace ReyesMath.FractionalRoot

open Real

/-- Composition of fractional-root recurrences: `√(b/a) · √(c/b) = √(c/a)`. -/
theorem root_ratio_compose {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.sqrt (b / a) * Real.sqrt (c / b) = Real.sqrt (c / a) := by
  rw [← Real.sqrt_mul (le_of_lt (div_pos hb ha)), div_mul_div_comm, mul_comm b c,
    mul_div_mul_right c a hb.ne']

/-- Inverse of the scale-winding map for a squared ratio `r > 1`:
if `k = 4π / log r` then `exp (4π / k) = r`. -/
theorem exp_four_pi_div_k {r : ℝ} (hr : 1 < r) :
    Real.exp (4 * π / (4 * π / Real.log r)) = r := by
  have hpi : (4 * π : ℝ) ≠ 0 := by positivity
  rw [div_div_cancel₀ hpi]
  exact Real.exp_log (by linarith)

/-- `λ = √r` and `k = 2π / log λ` give the same `k` as `4π / log r`. -/
theorem two_pi_log_sqrt {r : ℝ} (hr : 0 < r) :
    2 * π / Real.log (Real.sqrt r) = 4 * π / Real.log r := by
  rw [Real.log_sqrt (le_of_lt hr), div_div_eq_mul_div]
  ring

/-- Norm composition (Brahmagupta identity for `a² + 2b²`). -/
theorem norm_mul (a b c d : ℤ) :
    (a * c - 2 * b * d) ^ 2 + 2 * (a * d + b * c) ^ 2 = (a ^ 2 + 2 * b ^ 2) * (c ^ 2 + 2 * d ^ 2) := by
  ring

/-- The TORUS.md halving step: an even norm with `a = 2c` is twice the norm of `(b, c)`. -/
theorem halve_even_norm (b c : ℤ) :
    (2 * c) ^ 2 + 2 * b ^ 2 = 2 * (b ^ 2 + 2 * c ^ 2) := by
  ring

/-- The three norms used by the two candidate assignments are represented:
`2 = 0² + 2·1²`, `3 = 1² + 2·1²`, `11 = 3² + 2·1²`. -/
theorem candidate_norms_represented :
    (0 : ℤ) ^ 2 + 2 * 1 ^ 2 = 2 ∧ (1 : ℤ) ^ 2 + 2 * 1 ^ 2 = 3 ∧ (3 : ℤ) ^ 2 + 2 * 1 ^ 2 = 11 := by
  norm_num

/-- `a² + 2b²` takes only the residues `0,1,2,3,4,6` modulo 8. -/
theorem residues_mod_eight (x y : ZMod 8) :
    x ^ 2 + 2 * y ^ 2 ≠ 5 ∧ x ^ 2 + 2 * y ^ 2 ≠ 7 := by
  revert x y
  decide

/-- 5 is not represented by `a² + 2b²`. -/
theorem five_not_represented (a b : ℤ) : a ^ 2 + 2 * b ^ 2 ≠ 5 := by
  intro h
  have h8 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h8
  exact (residues_mod_eight (a : ZMod 8) (b : ZMod 8)).1 h8

/-- 7 is not represented by `a² + 2b²`. -/
theorem seven_not_represented (a b : ℤ) : a ^ 2 + 2 * b ^ 2 ≠ 7 := by
  intro h
  have h8 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h8
  exact (residues_mod_eight (a : ZMod 8) (b : ZMod 8)).2 h8

/-- Neither candidate ratio is an integer step (multiplication by one norm):
`2 ∤ 3` and `3 ∤ 11`. -/
theorem candidate_steps_not_integral : ¬ ((2 : ℤ) ∣ 3) ∧ ¬ ((3 : ℤ) ∣ 11) := by
  constructor <;> norm_num

end ReyesMath.FractionalRoot

#print axioms ReyesMath.FractionalRoot.root_ratio_compose
#print axioms ReyesMath.FractionalRoot.exp_four_pi_div_k
#print axioms ReyesMath.FractionalRoot.two_pi_log_sqrt
#print axioms ReyesMath.FractionalRoot.norm_mul
#print axioms ReyesMath.FractionalRoot.halve_even_norm
#print axioms ReyesMath.FractionalRoot.candidate_norms_represented
#print axioms ReyesMath.FractionalRoot.residues_mod_eight
#print axioms ReyesMath.FractionalRoot.five_not_represented
#print axioms ReyesMath.FractionalRoot.seven_not_represented
#print axioms ReyesMath.FractionalRoot.candidate_steps_not_integral
