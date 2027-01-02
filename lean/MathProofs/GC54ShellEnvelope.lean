import Mathlib

/-! GC54: scalar envelope of the shell spectral multiplier.
The operator expansion and the spectral input are separate analytic obligations. -/
namespace ReyesMath.GC54

noncomputable def pulse (a t : ℝ) : ℝ := a * t / (a^2 + t^2)

theorem ceiling (a t : ℝ) (ht : 0 < t) : pulse a t ≤ 1 / 2 := by
  unfold pulse
  apply (div_le_iff₀ (by positivity : 0 < a^2 + t^2)).2
  nlinarith [sq_nonneg (a - t)]

theorem peak (a : ℝ) (ha : 0 < a) : pulse a a = 1 / 2 := by
  unfold pulse
  apply (div_eq_iff (by positivity : a^2 + a^2 ≠ 0)).2
  ring

/-- A multiplicative spectral gap makes every channel small at its center. -/
theorem gap (a t e : ℝ) (ht : 0 < t) (he : 0 < e)
    (h : a ≤ e*t ∨ t ≤ e*a) : pulse a t ≤ e := by
  unfold pulse
  apply (div_le_iff₀ (by positivity : 0 < a^2 + t^2)).2
  rcases h with h | h
  · nlinarith [mul_le_mul_of_nonneg_right h ht.le, mul_nonneg he.le (sq_nonneg a)]
  · have ha : 0 < a := pos_of_mul_pos_right (ht.trans_le h) he.le
    nlinarith [mul_le_mul_of_nonneg_left h ha.le, mul_nonneg he.le (sq_nonneg t)]

/-- Exact endpoints in epsilon form for a norm with a vanishing uniform error. -/
theorem oscillation (S : Set ℝ) (F : ℝ → ℝ)
    (peaks : ∀ d : ℝ, 0 < d → ∃ a ∈ S, 0 < a ∧ a < d)
    (gaps : ∀ d e : ℝ, 0 < d → 0 < e → ∃ t : ℝ, 0 < t ∧ t < d ∧
      ∀ a ∈ S, a ≤ e*t ∨ t ≤ e*a)
    (approximation : ∀ e : ℝ, 0 < e → ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r →
      0 ≤ F t ∧ (∀ a ∈ S, pulse a t ≤ F t + e) ∧
      ∀ b : ℝ, (∀ a ∈ S, pulse a t ≤ b) → F t ≤ b + e) :
    ∀ d e : ℝ, 0 < d → 0 < e →
      (∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r → 0 ≤ F t ∧ F t ≤ 1/2 + e) ∧
      (∃ t : ℝ, 0 < t ∧ t < d ∧ 1/2 - e < F t) ∧
      (∃ t : ℝ, 0 < t ∧ t < d ∧ F t < e) := by
  intro d e hd he
  have he' : 0 < e/3 := by linarith
  obtain ⟨r, hr, H⟩ := approximation (e/3) he'
  refine ⟨⟨r, hr, ?_⟩, ?_, ?_⟩
  · intro t ht htr
    have B := (H t ht htr).2.2 (1/2) (fun a _ => ceiling a t ht)
    exact ⟨(H t ht htr).1, by linarith⟩
  · obtain ⟨a, ha, hp, hl⟩ := peaks (min d r) (lt_min hd hr)
    obtain ⟨had, har⟩ := lt_min_iff.mp hl
    have B := (H a hp har).2.1 a ha
    rw [peak a hp] at B
    exact ⟨a, hp, had, by linarith⟩
  · obtain ⟨t, ht, hl, hg⟩ := gaps (min d r) (e/3) (lt_min hd hr) he'
    obtain ⟨htd, htr⟩ := lt_min_iff.mp hl
    have B := (H t ht htr).2.2 (e/3) (fun a ha => gap a t (e/3) ht he' (hg a ha))
    exact ⟨t, ht, htd, by linarith⟩

#print axioms ReyesMath.GC54.oscillation
end ReyesMath.GC54
