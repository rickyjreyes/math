import Mathlib

namespace ReyesMath.CrossScale

theorem transfer (p k c x y : ℝ) (hp : p ≠ 0) (hx : x = c + p * y) :
    (k / p) * x - k / p * c = k * y := by
  rw [hx]
  field_simp
  <;> ring

theorem span_constraint (a b p q L M n m t : ℝ)
    (ha : a * p * L = t * n) (hb : b * q * M = t * m) :
    a * p * L * m = b * q * M * n := by
  rw [ha, hb]
  ring

-- Even a fixed nonzero winding and a common carrier cannot fix two free log maps.
theorem arbitrary_pair (a b k : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ k / p = a ∧ k / q = b := by
  refine ⟨k/a,k/b, div_pos hk ha, div_pos hk hb, ?_, ?_⟩
  · field_simp
  · field_simp

theorem closure_family (k t : ℝ) (hk : 0 < k) (ht : 0 < t) :
    ∃ L : ℝ, 0 < L ∧ k * L = t := by
  exact ⟨t/k, div_pos ht hk, by field_simp⟩

theorem gap_map (l h c : ℝ) : c*h - c*l = c*(h-l) := by ring

theorem shell_order (a b q r : ℝ) :
    (a*q^2-b*q^4)-(a*r^2-b*r^4) =
      (q^2-r^2)*(a-b*(q^2+r^2)) := by ring

-- A geometric ladder with an imperfect phase transfer loses coherence.
theorem coherence_loss (p x y u v : ℝ) (hp : 0 < p) (hq : p < 1)
    (h : x^2+y^2=1) (g : u^2+v^2=1)
    (hd : 0 < (x-u)^2+(y-v)^2) :
    (p*x+(1-p)*u)^2+(p*y+(1-p)*v)^2 < 1 := by
  have hv := mul_pos (mul_pos hp (sub_pos.mpr hq)) hd
  have e : (p*x+(1-p)*u)^2+(p*y+(1-p)*v)^2 =
      p*(x^2+y^2)+(1-p)*(u^2+v^2)-p*(1-p)*((x-u)^2+(y-v)^2) := by ring
  rw [e,h,g]
  linarith

-- Cancellation of the n^2 factor requires a sign choice only at the last step.
theorem speed_rigidity (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (h : (p*a)^2=(p*b)^2) : a=b := by
  have eq : p*a=p*b := by nlinarith [mul_pos hp ha,mul_pos hp hb]
  exact mul_left_cancel₀ hp.ne' eq

end ReyesMath.CrossScale
#print axioms ReyesMath.CrossScale.transfer
#print axioms ReyesMath.CrossScale.span_constraint
#print axioms ReyesMath.CrossScale.arbitrary_pair
#print axioms ReyesMath.CrossScale.closure_family
#print axioms ReyesMath.CrossScale.gap_map
#print axioms ReyesMath.CrossScale.shell_order
#print axioms ReyesMath.CrossScale.coherence_loss
#print axioms ReyesMath.CrossScale.speed_rigidity
