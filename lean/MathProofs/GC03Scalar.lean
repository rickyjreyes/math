import MathProofs.GC10Fourier

/-!
# Scalar inequalities for the relative energy of a power nonlinearity

For real exponents `s > 1` the relative energy density
`x^{s+1} - y^{s+1} - (s+1)/2 · y^{s-1}(x² - y²)` controls the square of
`x^{(s+1)/2} - y^{(s+1)/2}` and the force difference `|x^{s-1} - y^{s-1}| x y`.
-/

open Real
namespace ReyesMath.GC03

/-- The relative energy density of `|u|^{s+1}` with respect to a reference modulus `y`. -/
noncomputable def rel (s x y : ℝ) : ℝ :=
  x ^ (s + 1) - y ^ (s + 1) - (s + 1) / 2 * (y ^ (s - 1) * (x ^ 2 - y ^ 2))

theorem pow_succ_eq {s x : ℝ} (hs : 1 < s) (hx : 0 ≤ x) : x ^ (s + 1) = x ^ (s - 1) * x ^ 2 := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_add_of_nonneg hx (by linarith) (by norm_num)]
  congr 1; push_cast; ring

theorem half_sq {s x : ℝ} (hx : 0 ≤ x) : (x ^ ((s + 1) / 2)) ^ 2 = x ^ (s + 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; push_cast; ring

theorem force_le {s x y : ℝ} (hs : 1 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ (s - 1) - y ^ (s - 1)| * (x * y) ≤ |x ^ (s + 1) - y ^ (s + 1)| := by
  have key : ∀ {x y : ℝ}, 0 ≤ y → y ≤ x →
      |x ^ (s - 1) - y ^ (s - 1)| * (x * y) ≤ |x ^ (s + 1) - y ^ (s + 1)| := by
    intro x y hy hyx
    have hx : 0 ≤ x := hy.trans hyx
    have h1 : y ^ (s - 1) ≤ x ^ (s - 1) := Real.rpow_le_rpow hy hyx (by linarith)
    have h2 : 0 ≤ y ^ (s - 1) := Real.rpow_nonneg hy _
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    refine le_trans ?_ (le_abs_self _)
    rw [pow_succ_eq hs hx, pow_succ_eq hs hy]
    nlinarith [mul_nonneg (mul_nonneg (h2.trans h1) hx) (sub_nonneg.2 hyx),
      mul_nonneg (mul_nonneg h2 hy) (sub_nonneg.2 hyx)]
  rcases le_total y x with h | h
  · exact key hy h
  · have := key hx h
    rwa [abs_sub_comm, abs_sub_comm (y ^ (s + 1)), mul_comm y x] at this

/-- Strict convexity of `t ↦ t^{(s+1)/2}` in quantitative form. -/
theorem rel_ge {s x y : ℝ} (hs : 1 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min 1 ((s - 1) / 2) * (x ^ ((s + 1) / 2) - y ^ ((s + 1) / 2)) ^ 2 ≤ rel s x y := by
  obtain ⟨m, hm⟩ : ∃ m, m = (s + 1) / 2 := ⟨_, rfl⟩
  have hm1 : 1 < m := by rw [hm]; linarith
  have hm0 : 0 < m := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = x ^ m := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y ^ m := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; exact Real.rpow_nonneg hx _
  have hY0 : 0 ≤ Y := by rw [hY]; exact Real.rpow_nonneg hy _
  have eX : x ^ (s + 1) = X ^ 2 := by rw [hX, hm, half_sq hx]
  have eY : y ^ (s + 1) = Y ^ 2 := by rw [hY, hm, half_sq hy]
  have e1 : y ^ (s - 1) * y ^ 2 = Y ^ 2 := by rw [← pow_succ_eq hs hy, eY]
  have rX : ∀ e : ℝ, X ^ e = x ^ (m * e) := fun e => by rw [hX, ← Real.rpow_mul hx]
  have rY : ∀ e : ℝ, Y ^ e = y ^ (m * e) := fun e => by rw [hY, ← Real.rpow_mul hy]
  have x2 : x ^ 2 = x ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have hmin : min 1 ((s - 1) / 2) ≤ 1 ∧ min 1 ((s - 1) / 2) ≤ m - 1 :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (by rw [hm]; linarith)⟩
  have hsq : 0 ≤ (X - Y) ^ 2 := sq_nonneg _
  have hrel : rel s x y = X ^ 2 - Y ^ 2 - m * (y ^ (s - 1) * x ^ 2) + m * Y ^ 2 := by
    rw [rel, eX, eY, ← hm, ← e1]; ring
  rw [← hm, ← hX, ← hY, hrel]
  rcases le_total 2 m with h2 | h2
  · have h3 : y ^ (s - 1) * x ^ 2 ≤ Y * ((1 - 2 / m) * Y + 2 / m * X) := by
      have h4 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - 2 / m) (w₂ := 2 / m)
        (by rw [sub_nonneg, div_le_one hm0]; exact h2) (by positivity) hY0 hX0 (by ring)
      have h5 : y ^ (s - 1) * x ^ 2 = Y * (Y ^ (1 - 2 / m) * X ^ (2 / m)) := by
        rw [rY, rX, hY, x2, ← mul_assoc, ← Real.rpow_add_of_nonneg hy hm0.le]
        · congr 2
          · field_simp; rw [hm]; ring
          · field_simp
        · rw [mul_sub, mul_div_cancel₀ _ hm0.ne']; linarith
      rw [h5]; exact mul_le_mul_of_nonneg_left h4 hY0
    have h6 : m * (y ^ (s - 1) * x ^ 2) ≤ (m - 2) * Y ^ 2 + 2 * (X * Y) := by
      refine (mul_le_mul_of_nonneg_left h3 hm0.le).trans (le_of_eq ?_)
      field_simp
    nlinarith [mul_le_mul_of_nonneg_right hmin.1 hsq]
  · have h3 : y ^ (s - 1) * x ^ 2 ≤ (2 / m - 1) * X ^ 2 + (2 - 2 / m) * (X * Y) := by
      have h4 := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 / m - 1) (w₂ := 2 - 2 / m)
        (by rw [sub_nonneg, one_le_div hm0]; exact h2)
        (by rw [sub_nonneg, div_le_iff₀ hm0]; linarith) (sq_nonneg X) (mul_nonneg hX0 hY0) (by ring)
      have h5 : y ^ (s - 1) * x ^ 2 = (X ^ 2) ^ (2 / m - 1) * (X * Y) ^ (2 - 2 / m) := by
        have hw : 0 ≤ 2 - 2 / m := by rw [sub_nonneg, div_le_iff₀ hm0]; linarith
        have hv : 0 ≤ 2 / m - 1 := by rw [sub_nonneg, one_le_div hm0]; exact h2
        have h7 : (X ^ 2) ^ (2 / m - 1) = X ^ (2 * (2 / m - 1)) := by
          rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hX0]; norm_num
        rw [h7, Real.mul_rpow hX0 hY0, ← mul_assoc, ← Real.rpow_add_of_nonneg hX0 (by linarith) hw,
          rX, rY, x2, mul_comm]
        congr 2
        · field_simp; ring
        · rw [mul_sub, mul_div_cancel₀ _ hm0.ne', hm]; ring
      rw [h5]; exact h4
    have h6 : m * (y ^ (s - 1) * x ^ 2) ≤ (2 - m) * X ^ 2 + (2 * m - 2) * (X * Y) := by
      refine (mul_le_mul_of_nonneg_left h3 hm0.le).trans (le_of_eq ?_)
      field_simp
    nlinarith [mul_le_mul_of_nonneg_right hmin.2 hsq]

theorem rel_nonneg {s x y : ℝ} (hs : 1 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ rel s x y :=
  (mul_nonneg (le_min zero_le_one (by linarith)) (sq_nonneg _)).trans (rel_ge hs hx hy)

/-- The force difference is controlled by the relative energy, with a free parameter. -/
theorem force_rel {s x y η : ℝ} (hs : 1 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hη : 0 < η) :
    |x ^ (s - 1) - y ^ (s - 1)| * (x * y) ≤
      (min 1 ((s - 1) / 2))⁻¹ * η⁻¹ * rel s x y + η * (x ^ (s + 1) + y ^ (s + 1)) := by
  refine (force_le hs hx hy).trans ?_
  have hc : 0 < min 1 ((s - 1) / 2) := lt_min one_pos (by linarith)
  have h1 := rel_ge hs hx hy
  obtain ⟨X, hX⟩ : ∃ X, X = x ^ ((s + 1) / 2) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y ^ ((s + 1) / 2) := ⟨_, rfl⟩
  rw [← hX, ← hY] at h1
  rw [← half_sq (s := s) hx, ← half_sq (s := s) hy, ← hX, ← hY]
  obtain ⟨c, hcc⟩ : ∃ c, c = min 1 ((s - 1) / 2) := ⟨_, rfl⟩
  rw [← hcc] at h1 hc ⊢
  have h2 : (X - Y) ^ 2 ≤ c⁻¹ * rel s x y := by
    rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith
  have h3 : |X ^ 2 - Y ^ 2| ≤ η⁻¹ * (X - Y) ^ 2 + η / 4 * (X + Y) ^ 2 := by
    have h4 : |X ^ 2 - Y ^ 2| = |X - Y| * |X + Y| := by rw [← abs_mul]; congr 1; ring
    rw [h4, ← sq_abs (X - Y), ← sq_abs (X + Y)]
    have h5 : 0 ≤ η⁻¹ * (|X - Y| - η / 2 * |X + Y|) ^ 2 := by positivity
    have h6 : η⁻¹ * (|X - Y| - η / 2 * |X + Y|) ^ 2 =
        η⁻¹ * |X - Y| ^ 2 + η / 4 * |X + Y| ^ 2 - |X - Y| * |X + Y| := by field_simp; ring
    linarith
  have h7 : η⁻¹ * (X - Y) ^ 2 ≤ η⁻¹ * (c⁻¹ * rel s x y) :=
    mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hη.le)
  have h8 : η / 4 * (X + Y) ^ 2 ≤ η * (X ^ 2 + Y ^ 2) := by
    nlinarith [mul_nonneg hη.le (sq_nonneg (X - Y)), mul_nonneg hη.le (sq_nonneg X),
      mul_nonneg hη.le (sq_nonneg Y)]
  calc _ ≤ _ := h3
    _ ≤ _ := by rw [show c⁻¹ * η⁻¹ * rel s x y = η⁻¹ * (c⁻¹ * rel s x y) by ring]; linarith

/-- Intermediate powers are controlled by the extreme ones. -/
theorem mid_pow {r s x : ℝ} (hr : 1 < r) (hrs : r < s) (hx : 0 ≤ x) :
    x ^ (r + 1) ≤ x ^ 2 + x ^ (s + 1) := by
  have h2 : x ^ 2 = x ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have h3 : 0 ≤ x ^ 2 := by positivity
  have h4 : 0 ≤ x ^ (s + 1) := Real.rpow_nonneg hx _
  rcases le_total x 1 with h | h
  · rcases hx.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by linarith)]; positivity
    · have := Real.rpow_le_rpow_of_exponent_ge h0 h (show (2 : ℝ) ≤ r + 1 by linarith)
      rw [← h2] at this; linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (show r + 1 ≤ s + 1 by linarith)
    linarith

theorem mix_pow {q x y K : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hK : 0 < K) :
    x ^ q * y ≤ K * x ^ (q + 1) + K ^ (-q) * y ^ (q + 1) := by
  have e : ∀ {z : ℝ}, 0 ≤ z → z ^ (q + 1) = z ^ q * z := fun hz => by
    rw [Real.rpow_add_of_nonneg hz hq.le zero_le_one, Real.rpow_one]
  have h1 : 0 ≤ x ^ q := Real.rpow_nonneg hx _
  have h2 : 0 ≤ y ^ q := Real.rpow_nonneg hy _
  have h3 : 0 ≤ K ^ (-q) := Real.rpow_nonneg hK.le _
  rw [e hx, e hy]
  rcases le_total y (K * x) with h | h
  · have := mul_le_mul_of_nonneg_left h h1
    nlinarith [mul_nonneg h3 (mul_nonneg h2 hy)]
  · have h4 : x ^ q ≤ K ^ (-q) * y ^ q := by
      have h5 : (K * x) ^ q ≤ y ^ q := Real.rpow_le_rpow (by positivity) h hq.le
      rw [Real.mul_rpow hK.le hx] at h5
      rw [Real.rpow_neg hK.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hK _)]
      linarith
    have := mul_le_mul_of_nonneg_right h4 hy
    nlinarith [mul_nonneg hK.le (mul_nonneg h1 hx)]

/-! ### Symbol inequalities -/

theorem one_add_pow_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : (1 + a) ^ n ≤ 2 ^ n * (1 + a ^ n) := by
  rcases le_total a 1 with h | h
  · calc (1 + a) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ ≤ _ := by nlinarith [show (0 : ℝ) < 2 ^ n by positivity, pow_nonneg ha n,
                    mul_nonneg (show (0 : ℝ) ≤ 2 ^ n by positivity) (pow_nonneg ha n)]
  · calc (1 + a) ^ n ≤ (2 * a) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = 2 ^ n * a ^ n := mul_pow _ _ _
      _ ≤ _ := by nlinarith [show (0 : ℝ) < 2 ^ n by positivity]

theorem low_pow {ε b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b) (q : ℕ) :
    (1 + b) ^ (2 * q) ≤ 4 ^ q * (ε ^ 2 * b ^ (2 * q + 2) + (ε⁻¹) ^ (2 * q)) := by
  have hi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1
  have h4 : (4 : ℝ) ^ q = 2 ^ (2 * q) := by rw [pow_mul]; norm_num
  rcases le_total b ε⁻¹ with h | h
  · calc (1 + b) ^ (2 * q) ≤ (2 * ε⁻¹) ^ (2 * q) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 4 ^ q * (ε⁻¹) ^ (2 * q) := by rw [mul_pow, h4]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  · have h5 : 1 ≤ ε * b := by
      calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
        _ ≤ _ := by gcongr
    calc (1 + b) ^ (2 * q) ≤ (2 * b) ^ (2 * q) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 4 ^ q * (1 * b ^ (2 * q)) := by rw [mul_pow, h4, one_mul]
      _ ≤ 4 ^ q * ((ε * b) ^ 2 * b ^ (2 * q)) := by
          gcongr; exact one_le_pow₀ h5
      _ = 4 ^ q * (ε ^ 2 * b ^ (2 * q + 2)) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

theorem pow_sub_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (n : ℕ) :
    a ^ (n + 1) - b ^ (n + 1) ≤ (n + 1) * (a - b) * a ^ n := by
  have ha : 0 ≤ a := hb.trans hab
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : b ^ (n + 1) ≤ a ^ (n + 1) := pow_le_pow_left₀ hb hab _
    have h2 := mul_le_mul_of_nonneg_left ih ha
    have h3 : (a - b) * b ^ (n + 1) ≤ (a - b) * a ^ (n + 1) :=
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hab)
    push_cast
    calc a ^ (n + 1 + 1) - b ^ (n + 1 + 1) = a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by
          ring
      _ ≤ a * ((n + 1) * (a - b) * a ^ n) + (a - b) * a ^ (n + 1) := add_le_add h2 h3
      _ = _ := by ring

/-- The symbol difference gains one derivative: the basis of the commutator estimate. -/
theorem symbol_diff {p : ℕ} (hp : 1 ≤ p) {a b z G H ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : |a - b| ≤ z) (hG : 0 ≤ G) (hH : 0 ≤ H) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |a ^ (2 * p) - b ^ (2 * p)| * (G * H) ≤ p * 4 ^ p * (1 + z) ^ p *
      (ε * (a ^ (2 * p) * G ^ 2 + b ^ (2 * p) * H ^ 2) + (ε⁻¹) ^ (2 * p - 1) * (G ^ 2 + H ^ 2)) := by
  have key : ∀ {a b G H : ℝ}, 0 ≤ b → b ≤ a → a - b ≤ z → 0 ≤ G → 0 ≤ H →
      (a ^ (2 * p) - b ^ (2 * p)) * (G * H) ≤ p * 4 ^ p * (1 + z) ^ p *
        (ε * (a ^ (2 * p) * G ^ 2 + b ^ (2 * p) * H ^ 2) + (ε⁻¹) ^ (2 * p - 1) * (G ^ 2 + H ^ 2)) := by
    intro a b G H hb hab hz hG hH
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have ha : 0 ≤ a := hb.trans hab
    have hz0 : 0 ≤ z := (sub_nonneg.2 hab).trans hz
    have h1 := pow_sub_le hb hab (2 * q + 1)
    have h2 : a ^ (2 * q + 1) ≤ a ^ (q + 1) * ((1 + z) ^ q * (1 + b) ^ q) := by
      calc a ^ (2 * q + 1) = a ^ (q + 1) * a ^ q := by rw [← pow_add]; congr 1; ring
        _ ≤ _ := by
          gcongr; rw [← mul_pow]
          exact pow_le_pow_left₀ ha (by nlinarith) _
    have h3 : a ^ (2 * (q + 1)) - b ^ (2 * (q + 1)) ≤
        2 * (q + 1) * ((1 + z) ^ (q + 1)) * (a ^ (q + 1) * (1 + b) ^ q) := by
      have e : 2 * (q + 1) = 2 * q + 1 + 1 := by ring
      rw [e]
      refine h1.trans ?_
      push_cast
      calc (2 * (q : ℝ) + 1 + 1) * (a - b) * a ^ (2 * q + 1)
          ≤ (2 * (q : ℝ) + 1 + 1) * (1 + z) * (a ^ (q + 1) * ((1 + z) ^ q * (1 + b) ^ q)) := by
            gcongr; linarith
        _ = _ := by ring
    have hεi : 0 < ε⁻¹ := inv_pos.2 hε
    have h4 : 2 * (a ^ (q + 1) * (1 + b) ^ q * (G * H)) ≤
        ε * (a ^ (2 * (q + 1)) * G ^ 2) + ε⁻¹ * ((1 + b) ^ (2 * q) * H ^ 2) := by
      have h5 : 0 ≤ ε⁻¹ * (ε * (a ^ (q + 1) * G) - (1 + b) ^ q * H) ^ 2 := by positivity
      have h6 : ε⁻¹ * (ε * (a ^ (q + 1) * G) - (1 + b) ^ q * H) ^ 2 =
          ε * (a ^ (2 * (q + 1)) * G ^ 2) + ε⁻¹ * ((1 + b) ^ (2 * q) * H ^ 2) -
            2 * (a ^ (q + 1) * (1 + b) ^ q * (G * H)) := by field_simp; ring
      linarith
    have h7 : ε⁻¹ * ((1 + b) ^ (2 * q) * H ^ 2) ≤
        4 ^ q * (ε * (b ^ (2 * (q + 1)) * H ^ 2) + (ε⁻¹) ^ (2 * (q + 1) - 1) * H ^ 2) := by
      have h8 := low_pow hε hε1 hb q
      calc ε⁻¹ * ((1 + b) ^ (2 * q) * H ^ 2)
          ≤ ε⁻¹ * (4 ^ q * (ε ^ 2 * b ^ (2 * q + 2) + (ε⁻¹) ^ (2 * q)) * H ^ 2) := by gcongr
        _ = _ := by
          have e : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
          rw [e, pow_succ (ε⁻¹) (2 * q)]; field_simp; ring
    have h9 : (1 : ℝ) ≤ 4 ^ q := one_le_pow₀ (by norm_num)
    have h10 : 0 ≤ (ε⁻¹) ^ (2 * (q + 1) - 1) * G ^ 2 := by positivity
    have h11 : 0 ≤ ε * (a ^ (2 * (q + 1)) * G ^ 2) := by positivity
    have h12 : 0 ≤ ε * (b ^ (2 * (q + 1)) * H ^ 2) := by positivity
    have h13 : 0 ≤ (ε⁻¹) ^ (2 * (q + 1) - 1) * H ^ 2 := by positivity
    have h14 : 2 * (a ^ (q + 1) * (1 + b) ^ q * (G * H)) ≤ 4 ^ q *
        (ε * (a ^ (2 * (q + 1)) * G ^ 2 + b ^ (2 * (q + 1)) * H ^ 2) +
          (ε⁻¹) ^ (2 * (q + 1) - 1) * (G ^ 2 + H ^ 2)) := by
      nlinarith [mul_le_mul_of_nonneg_right h9 h11, mul_le_mul_of_nonneg_right h9 h10]
    calc (a ^ (2 * (q + 1)) - b ^ (2 * (q + 1))) * (G * H)
        ≤ 2 * (q + 1) * ((1 + z) ^ (q + 1)) * (a ^ (q + 1) * (1 + b) ^ q) * (G * H) := by gcongr
      _ = (q + 1) * (1 + z) ^ (q + 1) * (2 * (a ^ (q + 1) * (1 + b) ^ q * (G * H))) := by ring
      _ ≤ (q + 1) * (1 + z) ^ (q + 1) * (4 ^ q *
        (ε * (a ^ (2 * (q + 1)) * G ^ 2 + b ^ (2 * (q + 1)) * H ^ 2) +
          (ε⁻¹) ^ (2 * (q + 1) - 1) * (G ^ 2 + H ^ 2))) := by gcongr
      _ = ((q : ℝ) + 1) * 4 ^ q * (1 + z) ^ (q + 1) * (ε * (a ^ (2 * (q + 1)) * G ^ 2 + b ^ (2 * (q + 1)) * H ^ 2) +
          (ε⁻¹) ^ (2 * (q + 1) - 1) * (G ^ 2 + H ^ 2)) := by ring
      _ ≤ _ := by
          push_cast; gcongr
          · norm_num
          · omega
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hb h _))]
    exact key hb h ((le_abs_self _).trans hz) hG hH
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ ha h _))]
    have := key ha h ((le_abs_self _).trans ((abs_sub_comm b a).le.trans hz)) hH hG
    calc _ = (b ^ (2 * p) - a ^ (2 * p)) * (H * G) := by ring
      _ ≤ _ := this
      _ = _ := by ring

theorem symbol_split {p : ℕ} {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : |a - b| ≤ z) :
    a ^ (2 * p) ≤ 4 ^ p * (1 + z) ^ (2 * p) * (1 + b ^ (2 * p)) := by
  have hz0 : 0 ≤ z := (abs_nonneg _).trans hz
  have h1 : a ≤ (1 + z) * (1 + b) := by nlinarith [le_abs_self (a - b)]
  calc a ^ (2 * p) ≤ ((1 + z) * (1 + b)) ^ (2 * p) := pow_le_pow_left₀ ha h1 _
    _ = (1 + z) ^ (2 * p) * (1 + b) ^ (2 * p) := mul_pow _ _ _
    _ ≤ (1 + z) ^ (2 * p) * (2 ^ (2 * p) * (1 + b ^ (2 * p))) := by
        gcongr; exact one_add_pow_le hb _
    _ = _ := by rw [pow_mul 2 2 p]; norm_num; ring

end ReyesMath.GC03
