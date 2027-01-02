import MathProofs.GC03Weak

/-!
# Truncated powers

For `a > 0` and `N > 0`: the truncated power `tp a N z = min(|z|²,N)^a z`, its potential
`th a N x = ½ ∫₀ˣ min(t,N)^a dt`, the Lipschitz bound, the second-order Taylor bound, and the
inequalities used in the limit `N → ∞`.
-/

open Filter Topology Complex MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace ReyesMath.GC03

/-- `min(x,N)^a`. -/
def mp (a N x : ℝ) : ℝ := (min (max x 0) N) ^ a

/-- The truncated power. -/
def tp (a N : ℝ) (z : ℂ) : ℂ := ((mp a N (‖z‖ ^ 2) : ℝ) : ℂ) * z

/-- The truncated potential. -/
def th (a N x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, mp a N t / 2

variable {a N : ℝ}

theorem mp_nonneg (hN : 0 ≤ N) (x : ℝ) : 0 ≤ mp a N x :=
  Real.rpow_nonneg (le_min (le_max_right _ _) hN) _

theorem mp_le (ha : 0 ≤ a) (hN : 0 ≤ N) (x : ℝ) : mp a N x ≤ N ^ a :=
  Real.rpow_le_rpow (le_min (le_max_right _ _) hN) (min_le_right _ _) ha

theorem mp_le_pow (ha : 0 ≤ a) (hN : 0 ≤ N) {x : ℝ} (hx : 0 ≤ x) : mp a N x ≤ x ^ a := by
  refine Real.rpow_le_rpow (le_min (le_max_right _ _) hN) ((min_le_left _ _).trans ?_) ha
  rw [max_eq_left hx]

theorem mp_eq {x : ℝ} (hx : 0 ≤ x) (h : x ≤ N) : mp a N x = x ^ a := by
  rw [mp, max_eq_left hx, min_eq_left h]

theorem continuous_mp (ha : 0 ≤ a) : Continuous (mp a N) :=
  ((continuous_id.max continuous_const).min continuous_const).rpow_const fun _ => Or.inr ha

/-- Concavity of the truncation: `mp (t) ≥ (t/x)^a mp (x)` for `0 ≤ t ≤ x`. -/
theorem mp_concave (ha : 0 ≤ a) (hN : 0 ≤ N) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) (htx : t ≤ x) :
    (t / x) ^ a * mp a N x ≤ mp a N t := by
  have h0 : 0 ≤ t / x := by positivity
  have h1 : t / x ≤ 1 := (div_le_one hx).2 htx
  have h2 : 0 ≤ min x N := le_min hx.le hN
  rw [mp, mp, max_eq_left ht, max_eq_left hx.le, ← Real.mul_rpow h0 h2]
  refine Real.rpow_le_rpow (by positivity) (le_min ?_ ?_) ha
  · calc t / x * min x N ≤ t / x * x := mul_le_mul_of_nonneg_left (min_le_left _ _) h0
      _ = t := div_mul_cancel₀ _ hx.ne'
  · calc t / x * min x N ≤ 1 * N := mul_le_mul h1 (min_le_right _ _) h2 zero_le_one
      _ = N := one_mul _

/-- Lipschitz bound for the truncated power. -/
theorem tp_lip (ha : 0 < a) (hN : 0 ≤ N) (z w : ℂ) :
    ‖tp a N z - tp a N w‖ ≤ (N ^ a * (1 + max 1 (2 * a))) * ‖z - w‖ := by
  wlog h : ‖w‖ ≤ ‖z‖ generalizing z w
  · rw [norm_sub_rev, norm_sub_rev z]; exact this w z (le_of_not_ge h)
  have hNa : 0 ≤ N ^ a := Real.rpow_nonneg hN _
  have hC : 1 ≤ max 1 (2 * a) := le_max_left _ _
  rcases (norm_nonneg z).eq_or_lt with hz | hz
  · have h1 : z = 0 := norm_eq_zero.1 hz.symm
    have h2 : w = 0 := norm_eq_zero.1 (le_antisymm (hz ▸ h) (norm_nonneg _))
    rw [h1, h2]; simp
  have hw := norm_nonneg w
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ‖w‖ / ‖z‖ := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 := by rw [hτ]; exact (div_le_one hz).2 h
  have hwτ : ‖w‖ = τ * ‖z‖ := by rw [hτ]; field_simp
  have h1 : mp a N (‖w‖ ^ 2) ≤ mp a N (‖z‖ ^ 2) := by
    refine Real.rpow_le_rpow (le_min (le_max_right _ _) hN) ?_ ha.le
    gcongr
  have h2 : mp a N (‖z‖ ^ 2) - mp a N (‖w‖ ^ 2) ≤ N ^ a * (1 - τ ^ (2 * a)) := by
    have h3 := mp_concave ha.le hN (sq_nonneg ‖w‖) (by positivity : 0 < ‖z‖ ^ 2)
      (pow_le_pow_left₀ hw h 2)
    have h4 : (‖w‖ ^ 2 / ‖z‖ ^ 2) ^ a = τ ^ (2 * a) := by
      rw [← div_pow, ← hτ, Real.rpow_mul hτ0, Real.rpow_two]
    rw [h4] at h3
    have h5 := mp_le ha.le hN (‖z‖ ^ 2)
    have h6 : τ ^ (2 * a) ≤ 1 := Real.rpow_le_one hτ0 hτ1 (by linarith)
    nlinarith
  have h3 : 1 - τ ^ (2 * a) ≤ max 1 (2 * a) * (1 - τ) := by
    rcases le_total 1 (2 * a) with h4 | h4
    · have h5 := one_add_mul_self_le_rpow_one_add (s := τ - 1) (by linarith) h4
      rw [add_sub_cancel] at h5
      have h6 := mul_le_mul_of_nonneg_right (le_max_right 1 (2 * a)) (sub_nonneg.2 hτ1)
      linarith
    · have h5 : τ ≤ τ ^ (2 * a) := by
        rcases hτ0.eq_or_lt with h6 | h6
        · rw [← h6]; exact Real.rpow_nonneg le_rfl _
        · have := Real.rpow_le_rpow_of_exponent_ge h6 hτ1 h4
          rwa [Real.rpow_one] at this
      have h6 := mul_le_mul_of_nonneg_right hC (sub_nonneg.2 hτ1)
      linarith
  have h4 : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le _ _
  have e : tp a N z - tp a N w = ((mp a N (‖z‖ ^ 2) : ℝ) : ℂ) * (z - w) +
      ((mp a N (‖z‖ ^ 2) - mp a N (‖w‖ ^ 2) : ℝ) : ℂ) * w := by
    rw [tp, tp]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (mp_nonneg hN _), Real.norm_of_nonneg (sub_nonneg.2 h1)]
  have h5 : mp a N (‖z‖ ^ 2) * ‖z - w‖ ≤ N ^ a * ‖z - w‖ :=
    mul_le_mul_of_nonneg_right (mp_le ha.le hN _) (norm_nonneg _)
  have h6 : (mp a N (‖z‖ ^ 2) - mp a N (‖w‖ ^ 2)) * ‖w‖ ≤ N ^ a * max 1 (2 * a) * ‖z - w‖ := by
    calc _ ≤ N ^ a * (max 1 (2 * a) * (1 - τ)) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 hNa)) hw
      _ = N ^ a * max 1 (2 * a) * ((‖z‖ - ‖w‖) * τ) := by rw [hwτ]; ring
      _ ≤ N ^ a * max 1 (2 * a) * ((‖z‖ - ‖w‖) * 1) := by
          have := sub_nonneg.2 h
          gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  linarith

theorem norm_tp (hN : 0 ≤ N) (z : ℂ) : ‖tp a N z‖ = mp a N (‖z‖ ^ 2) * ‖z‖ := by
  rw [tp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mp_nonneg hN _)]

theorem tp_zero : tp a N 0 = 0 := by simp [tp]

theorem hasDerivAt_th (ha : 0 ≤ a) (x : ℝ) : HasDerivAt (th a N) (mp a N x / 2) x :=
  intervalIntegral.integral_hasDerivAt_right
    (((continuous_mp ha).div_const 2).intervalIntegrable _ _)
    ((continuous_mp ha).div_const 2).stronglyMeasurable.stronglyMeasurableAtFilter
    ((continuous_mp ha).div_const 2).continuousAt

theorem continuous_th (ha : 0 ≤ a) : Continuous (th a N) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_th ha x).continuousAt

/-- Second-order Taylor bound for the truncated potential. -/
theorem th_taylor (ha : 0 < a) (hN : 0 ≤ N) (z w : ℂ) :
    |th a N (‖w‖ ^ 2) - th a N (‖z‖ ^ 2) - (tp a N z * conj (w - z)).re| ≤
      (N ^ a * (1 + max 1 (2 * a))) * ‖w - z‖ ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℂ, c = fun θ : ℝ => z + (θ : ℂ) * (w - z) := ⟨_, rfl⟩
  have hder : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => th a N (‖c θ‖ ^ 2))
      ((tp a N (c θ) * conj (w - z)).re) θ := by
    intro θ
    have h1 : HasDerivAt c (w - z) θ := by
      have h2 := ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const (w - z)).const_add z
      rw [hc]
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using h2
    have h2 : HasDerivAt (fun θ => ‖c θ‖ ^ 2) (2 * (c θ * conj (w - z)).re) θ := by
      have h3 := h1.norm_sq
      convert h3 using 2
      rw [Complex.inner, mul_comm, ← Complex.conj_re, map_mul, Complex.conj_conj]
    have h3 := (hasDerivAt_th (a := a) (N := N) ha.le (‖c θ‖ ^ 2)).comp θ h2
    convert h3 using 1
    rw [tp, mul_assoc, Complex.re_ofReal_mul]; ring
  obtain ⟨ξ, hξ, h1⟩ := exists_hasDerivAt_eq_slope (fun θ : ℝ => th a N (‖c θ‖ ^ 2))
    (fun θ => (tp a N (c θ) * conj (w - z)).re) zero_lt_one
    (fun θ _ => (hder θ).continuousAt.continuousWithinAt) (fun θ _ => hder θ)
  have c0 : c 0 = z := by rw [hc]; simp
  have c1 : c 1 = w := by rw [hc]; simp
  simp only [c0, c1, sub_zero, div_one] at h1
  rw [← h1, ← Complex.sub_re, ← sub_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
  have h2 : ‖c ξ - z‖ ≤ ‖w - z‖ := by
    rw [hc]; simp only
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hξ.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hξ.2.le
  have h3 : 0 ≤ N ^ a * (1 + max 1 (2 * a)) :=
    mul_nonneg (Real.rpow_nonneg hN _) (by have := le_max_left 1 (2 * a); linarith)
  calc _ ≤ (N ^ a * (1 + max 1 (2 * a))) * ‖c ξ - z‖ * ‖w - z‖ :=
        mul_le_mul_of_nonneg_right (tp_lip ha hN _ _) (norm_nonneg _)
    _ ≤ (N ^ a * (1 + max 1 (2 * a))) * ‖w - z‖ * ‖w - z‖ := by gcongr
    _ = _ := by ring

theorem th_zero : th a N 0 = 0 := intervalIntegral.integral_same

theorem ii_mp (ha : 0 ≤ a) (x y : ℝ) : IntervalIntegrable (fun t => mp a N t / 2) volume x y :=
  ((continuous_mp ha).div_const 2).intervalIntegrable _ _

theorem th_nonneg (hN : 0 ≤ N) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ th a N x :=
  intervalIntegral.integral_nonneg hx fun t _ => by have := mp_nonneg (a := a) hN t; positivity

theorem th_le (ha : 0 ≤ a) (hN : 0 ≤ N) {x : ℝ} (hx : 0 ≤ x) : th a N x ≤ N ^ a / 2 * x := by
  have h := intervalIntegral.integral_mono_on hx (ii_mp (N := N) ha 0 x)
    (intervalIntegrable_const (c := N ^ a / 2)) fun t _ => by
      have := mp_le ha hN t; linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h
  exact h

/-- The untruncated potential. -/
theorem th_eq (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ N) :
    th a N x = x ^ (a + 1) / (2 * (a + 1)) := by
  have h1 : th a N x = ∫ t in (0 : ℝ)..x, t ^ a / 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx] at ht
    rw [mp_eq ht.1 (ht.2.trans h)]
  rw [h1, intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero]
  field_simp

theorem th_le_pow (ha : 0 < a) (hN : 0 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    th a N x ≤ x ^ (a + 1) / (2 * (a + 1)) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ a / 2) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inl ha.le)).div_const 2
  have h := intervalIntegral.integral_mono_on hx (ii_mp (N := N) ha.le 0 x) hi fun t ht => by
    have := mp_le_pow ha.le hN ht.1; linarith
  rw [intervalIntegral.integral_div (f := fun t : ℝ => t ^ a), integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero] at h
  refine h.trans (le_of_eq ?_)
  field_simp

/-- `x min(x,N)^a` is controlled by the potential. -/
theorem mul_mp_le (ha : 0 < a) (hN : 0 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    x * mp a N x ≤ 2 * (a + 1) * th a N x := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, th_zero]; simp
  have hi : IntervalIntegrable (fun t : ℝ => (t / x) ^ a * mp a N x / 2) volume 0 x := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact ((((continuous_id.div_const x).rpow_const fun _ => Or.inr ha.le)).mul
      continuous_const).div_const 2
  have h := intervalIntegral.integral_mono_on hx hi (ii_mp (N := N) ha.le 0 x) fun t ht => by
    have := mp_concave ha.le hN ht.1 h0 ht.2; linarith
  have h1 : ∫ t in (0 : ℝ)..x, (t / x) ^ a * mp a N x / 2 = x * mp a N x / (2 * (a + 1)) := by
    have h2 : ∀ t ∈ uIcc 0 x, (t / x) ^ a * mp a N x / 2 = mp a N x / 2 / x ^ a * t ^ a := by
      intro t ht
      rw [uIcc_of_le hx] at ht
      rw [Real.div_rpow ht.1 hx]; ring
    rw [intervalIntegral.integral_congr h2, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
      Real.rpow_add_one h0.ne']
    have : 0 < x ^ a := Real.rpow_pos_of_pos h0 a
    field_simp
  rw [h1, div_le_iff₀ (by positivity)] at h
  rw [th]; linarith

/-- Young's inequality for the truncated power, uniformly in the truncation. -/
theorem tp_young (ha : 0 < a) (hN : 0 ≤ N) {ρ y K : ℝ} (hρ : 0 ≤ ρ) (hy : 0 ≤ y) (hK : 0 < K) :
    mp a N (ρ ^ 2) * ρ * y ≤ K * (2 * (a + 1) * th a N (ρ ^ 2)) +
      K ^ (-(2 * a + 1)) * y ^ (2 * a + 2) := by
  have h0 := mp_nonneg (a := a) hN (ρ ^ 2)
  have h1 := mul_mp_le ha hN (sq_nonneg ρ)
  have h2 : 0 ≤ K ^ (-(2 * a + 1)) * y ^ (2 * a + 2) := by positivity
  have h3 : 0 ≤ 2 * (a + 1) * th a N (ρ ^ 2) :=
    mul_nonneg (by linarith) (th_nonneg hN (sq_nonneg _))
  rcases le_total y (K * ρ) with h | h
  · calc mp a N (ρ ^ 2) * ρ * y ≤ mp a N (ρ ^ 2) * ρ * (K * ρ) := by gcongr
      _ = K * (ρ ^ 2 * mp a N (ρ ^ 2)) := by ring
      _ ≤ K * (2 * (a + 1) * th a N (ρ ^ 2)) := mul_le_mul_of_nonneg_left h1 hK.le
      _ ≤ _ := by linarith
  · have h4 : ρ ≤ y / K := by rw [le_div_iff₀ hK, mul_comm]; exact h
    have h5 : mp a N (ρ ^ 2) * ρ ≤ (y / K) ^ (2 * a + 1) := by
      calc mp a N (ρ ^ 2) * ρ ≤ (ρ ^ 2) ^ a * ρ :=
            mul_le_mul_of_nonneg_right (mp_le_pow ha.le hN (sq_nonneg _)) hρ
        _ = ρ ^ (2 * a + 1) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hρ, Real.rpow_add_of_nonneg hρ (by linarith)
              zero_le_one, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow hρ h4 (by linarith)
    have h6 : (y / K) ^ (2 * a + 1) * y = K ^ (-(2 * a + 1)) * y ^ (2 * a + 2) := by
      rw [Real.div_rpow hy hK.le, Real.rpow_neg hK.le, show 2 * a + 2 = (2 * a + 1) + 1 by ring,
        Real.rpow_add_of_nonneg hy (by linarith : 0 ≤ 2 * a + 1) zero_le_one, Real.rpow_one]
      ring
    calc mp a N (ρ ^ 2) * ρ * y ≤ (y / K) ^ (2 * a + 1) * y := mul_le_mul_of_nonneg_right h5 hy
      _ = _ := h6
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hK.le h3)

/-- The lower potential is controlled by the upper potential and the mass. -/
theorem th_interp {b : ℝ} (hb : 0 < b) (hba : b < a) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 0 ≤ N → ∀ x, 0 ≤ x → th b N x ≤ η * th a N x + C * x := by
  have ha : 0 < a := hb.trans hba
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ 1 ≤ η * M ^ (a - b) := by
    have h1 : Tendsto (fun M : ℝ => η * M ^ (a - b)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).const_mul_atTop hη
    obtain ⟨M, h2, h3⟩ := ((h1.eventually_ge_atTop 1).and (eventually_gt_atTop 0)).exists
    exact ⟨M, h3, h2⟩
  have key : ∀ y : ℝ, 0 ≤ y → y ^ b ≤ η * y ^ a + M ^ b := by
    intro y hy
    rcases le_total y M with h | h
    · have := Real.rpow_le_rpow hy h hb.le
      have : 0 ≤ η * y ^ a := by positivity
      linarith
    · have hy0 : 0 < y := hM0.trans_le h
      have h1 : 1 ≤ η * y ^ (a - b) := hM.trans (by gcongr; linarith)
      have h2 : y ^ a = y ^ (a - b) * y ^ b := by rw [← Real.rpow_add hy0]; congr 1; ring
      have h3 : 0 ≤ y ^ b := by positivity
      have h4 : 0 ≤ M ^ b := by positivity
      rw [h2]; nlinarith
  refine ⟨M ^ b / 2, by positivity, fun N hN x hx => ?_⟩
  have h := intervalIntegral.integral_mono_on hx (ii_mp (N := N) hb.le 0 x)
    (((ii_mp (N := N) ha.le 0 x).const_mul η).add (intervalIntegrable_const (c := M ^ b / 2)))
    fun t _ => by
      have := key (min (max t 0) N) (le_min (le_max_right _ _) hN)
      simp only [mp]; linarith
  rw [intervalIntegral.integral_add ((ii_mp ha.le 0 x).const_mul η) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_comm x] at h
  exact h

end ReyesMath.GC03
