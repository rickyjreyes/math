import Mathlib

/-!
# The cost of a radial transition

For a solution of `f'' + f'/r + k²f = h` on `(0, ∞)` put `e = (|f|² + |f'|²/k²)/2`.  If `e` drops from `9/32` to
`3/32` beyond the radius `r₀`, then

`∫ r (|h|² + |f|²(|f|² - 3/4)²/3) dr ≥ 10⁻⁴ r₀ min(k, r₀)`   (`transition_cost`).

The reason: `√e` changes at rate at most `|h|/k + √e/r`, so a transition of length `ℓ` costs about `k² r₀/ℓ` in `h`;
and during the transition `|f|² ≤ 2e ≤ 9/16` stays away from the preferred density `3/4`, which costs about `r₀ ℓ`.
-/

open Set MeasureTheory intervalIntegral Filter Topology
open scoped RealInnerProductSpace
namespace ReyesMath.GC18

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A radial field: `f'' + f'/r + k²f = h` on `(0, ∞)`. -/
structure RadialODE (k : ℝ) (f f' h : ℝ → E) : Prop where
  d1 : ∀ r, 0 < r → HasDerivAt f (f' r) r
  d2 : ∀ r, 0 < r → HasDerivAt f' (h r - (1 / r) • f' r - k ^ 2 • f r) r
  ch : ContinuousOn h (Ioi 0)

/-- The action density. -/
noncomputable def act (k : ℝ) (f f' : ℝ → E) (r : ℝ) : ℝ := (‖f r‖ ^ 2 + ‖f' r‖ ^ 2 / k ^ 2) / 2

/-- The potential density `|f|²(|f|² - 3/4)²/3`. -/
noncomputable def pot (x : E) : ℝ := ‖x‖ ^ 2 * (‖x‖ ^ 2 - 3 / 4) ^ 2 / 3

theorem pot_nonneg (x : E) : 0 ≤ pot x := by unfold pot; positivity

variable {k : ℝ} {f f' h : ℝ → E}

theorem RadialODE.cf (H : RadialODE k f f' h) : ContinuousOn f (Ioi 0) := fun r hr =>
  (H.d1 r hr).continuousAt.continuousWithinAt

theorem RadialODE.cf' (H : RadialODE k f f' h) : ContinuousOn f' (Ioi 0) := fun r hr =>
  (H.d2 r hr).continuousAt.continuousWithinAt

theorem RadialODE.cact (H : RadialODE k f f' h) : ContinuousOn (act k f f') (Ioi 0) := by
  have h1 := H.cf; have h2 := H.cf'
  unfold act; fun_prop

theorem hasDerivAt_act (H : RadialODE k f f' h) (hk : k ≠ 0) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (act k f f') (⟪f' r, h r⟫ / k ^ 2 - ‖f' r‖ ^ 2 / (r * k ^ 2)) r := by
  have h1 := (((H.d1 r hr).norm_sq).add ((H.d2 r hr).norm_sq.div_const (k ^ 2))).div_const 2
  refine h1.congr_deriv ?_
  rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (f' r) (f r)]
  field_simp; ring

theorem norm_sq_le_act (r : ℝ) : ‖f r‖ ^ 2 ≤ 2 * act k f f' r := by
  unfold act; have : 0 ≤ ‖f' r‖ ^ 2 / k ^ 2 := by positivity
  linarith

theorem norm_mul_le_act (hk : 0 < k) (r : ℝ) : ‖f r‖ * ‖f' r‖ ≤ k * act k f f' r := by
  unfold act
  have h1 : 0 ≤ (‖f r‖ - ‖f' r‖ / k) ^ 2 := sq_nonneg _
  have h2 : k * ((‖f r‖ ^ 2 + ‖f' r‖ ^ 2 / k ^ 2) / 2) - ‖f r‖ * ‖f' r‖ = k / 2 * (‖f r‖ - ‖f' r‖ / k) ^ 2 := by
    field_simp; ring
  have h3 : 0 ≤ k / 2 * (‖f r‖ - ‖f' r‖ / k) ^ 2 := by positivity
  linarith

/-- The rate of change of `√e`. -/
theorem sqrt_act_rate (H : RadialODE k f f' h) (hk : 0 < k) {r : ℝ} (hr : 0 < r) (he : 0 < act k f f' r) :
    HasDerivAt (fun r => √(act k f f' r)) ((⟪f' r, h r⟫ / k ^ 2 - ‖f' r‖ ^ 2 / (r * k ^ 2)) / (2 * √(act k f f' r))) r ∧
    -(‖h r‖ / k + √(act k f f' r) / r) ≤
      (⟪f' r, h r⟫ / k ^ 2 - ‖f' r‖ ^ 2 / (r * k ^ 2)) / (2 * √(act k f f' r)) := by
  refine ⟨(hasDerivAt_act H hk.ne' hr).sqrt he.ne', ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = √(act k f f' r) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact Real.sqrt_pos.2 he
  have hy2 : y ^ 2 = act k f f' r := by rw [hy]; exact Real.sq_sqrt he.le
  rw [← hy]
  have h1 : ‖f' r‖ ^ 2 ≤ 2 * k ^ 2 * y ^ 2 := by
    rw [hy2]; unfold act
    have : 2 * k ^ 2 * ((‖f r‖ ^ 2 + ‖f' r‖ ^ 2 / k ^ 2) / 2) = k ^ 2 * ‖f r‖ ^ 2 + ‖f' r‖ ^ 2 := by field_simp
    rw [this]; have : 0 ≤ k ^ 2 * ‖f r‖ ^ 2 := by positivity
    linarith
  have h2 : ‖f' r‖ ≤ 2 * k * y := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (k * y)]
  have h3 : -(‖f' r‖ * ‖h r‖) ≤ ⟪f' r, h r⟫ := neg_le_of_abs_le (abs_real_inner_le_norm _ _)
  have h4 : ‖f' r‖ * ‖h r‖ ≤ 2 * k * y * ‖h r‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  have h5 : -(2 * y * ‖h r‖ / k) ≤ ⟪f' r, h r⟫ / k ^ 2 := by
    rw [show -(2 * y * ‖h r‖ / k) = (-(2 * k * y * ‖h r‖)) / k ^ 2 by field_simp]
    gcongr; linarith
  have h6 : ‖f' r‖ ^ 2 / (r * k ^ 2) ≤ 2 * y ^ 2 / r := by
    rw [div_le_div_iff₀ (by positivity) hr]
    calc ‖f' r‖ ^ 2 * r ≤ 2 * k ^ 2 * y ^ 2 * r := by gcongr
      _ = _ := by ring
  have h7 : -(‖h r‖ / k + y / r) * (2 * y) = -(2 * y * ‖h r‖ / k) - 2 * y ^ 2 / r := by field_simp; ring
  rw [h7]; linarith

/-- The drop of `√e` over `[a, b]`. -/
theorem drop_le (H : RadialODE k f f' h) (hk : 0 < k) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (he : ∀ r ∈ Icc a b, 3 / 32 ≤ act k f f' r ∧ act k f f' r ≤ 9 / 32) :
    √(act k f f' a) - √(act k f f' b) ≤ ∫ r in a..b, (r / a * ‖h r‖ ^ 2 / k + 1 / (4 * k) + 27 / (50 * a)) := by
  have hsub : Icc a b ⊆ Ioi 0 := fun r hr => ha.trans_le hr.1
  have hsub' : uIcc a b ⊆ Ioi 0 := by rwa [uIcc_of_le hab]
  have c1 := H.cf'.mono hsub'
  have c2 := H.ch.mono hsub'
  have c3 := (Real.continuous_sqrt.comp_continuousOn H.cact).mono hsub'
  have c4 : ∀ r ∈ uIcc a b, r ≠ 0 := fun r hr => (hsub' hr).ne'
  have hpos : ∀ r ∈ uIcc a b, 0 < act k f f' r := fun r hr => by
    rw [uIcc_of_le hab] at hr; linarith [(he r hr).1]
  have hd : ∀ r ∈ uIcc a b, HasDerivAt (fun r => √(act k f f' r))
      ((⟪f' r, h r⟫ / k ^ 2 - ‖f' r‖ ^ 2 / (r * k ^ 2)) / (2 * √(act k f f' r))) r := fun r hr =>
    (sqrt_act_rate H hk (hsub' hr) (hpos r hr)).1
  have hcd : ContinuousOn (fun r => (⟪f' r, h r⟫ / k ^ 2 - ‖f' r‖ ^ 2 / (r * k ^ 2)) / (2 * √(act k f f' r)))
      (uIcc a b) := by
    refine ContinuousOn.div ((ContinuousOn.div_const (ContinuousOn.inner (𝕜 := ℝ) c1 c2) _).sub ((c1.norm.pow 2).div (by fun_prop) fun r hr => ?_))
      (continuousOn_const.mul c3) fun r hr => ?_
    · exact mul_ne_zero (c4 r hr) (pow_ne_zero 2 hk.ne')
    · have := Real.sqrt_pos.2 (hpos r hr); positivity
  have hftc := integral_eq_sub_of_hasDerivAt hd hcd.intervalIntegrable
  have hint2 : IntervalIntegrable (fun r => r / a * ‖h r‖ ^ 2 / k + 1 / (4 * k) + 27 / (50 * a)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    fun_prop
  have hmono : ∫ r in a..b, -(r / a * ‖h r‖ ^ 2 / k + 1 / (4 * k) + 27 / (50 * a)) ≤
      ∫ r in a..b, (⟪f' r, h r⟫ / k ^ 2 - ‖f' r‖ ^ 2 / (r * k ^ 2)) / (2 * √(act k f f' r)) := by
    refine integral_mono_on hab hint2.neg hcd.intervalIntegrable fun r hr => ?_
    have hr0 : 0 < r := hsub hr
    refine le_trans ?_ (sqrt_act_rate H hk hr0 (by linarith [(he r hr).1])).2
    have h1 : √(act k f f' r) ≤ 27 / 50 := by
      refine Real.sqrt_le_iff.2 ⟨by norm_num, (he r hr).2.trans (by norm_num)⟩
    have h2 : √(act k f f' r) / r ≤ 27 / (50 * a) := by
      rw [div_le_div_iff₀ hr0 (by positivity)]
      calc √(act k f f' r) * (50 * a) ≤ 27 / 50 * (50 * a) := by gcongr
        _ = 27 * a := by ring
        _ ≤ 27 * r := by linarith [hr.1]
    have h3 : ‖h r‖ / k ≤ r / a * ‖h r‖ ^ 2 / k + 1 / (4 * k) := by
      have h4 : ‖h r‖ ≤ r / a * ‖h r‖ ^ 2 + 1 / 4 := by
        have h5 : 1 ≤ r / a := by rw [le_div_iff₀ ha]; linarith [hr.1]
        nlinarith [sq_nonneg (‖h r‖ - 1 / 2), sq_nonneg ‖h r‖]
      calc ‖h r‖ / k ≤ (r / a * ‖h r‖ ^ 2 + 1 / 4) / k := by gcongr
        _ = _ := by field_simp
    linarith
  rw [intervalIntegral.integral_neg, hftc] at hmono
  linarith

/-- Equipartition: `∫ r|f|²` is comparable with `∫ r e`. -/
theorem mass_ge (H : RadialODE k f f' h) (hk : 0 < k) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (he : ∀ r ∈ Icc a b, 3 / 32 ≤ act k f f' r ∧ act k f f' r ≤ 9 / 32) :
    3 / 16 * k ^ 2 * a * (b - a) - 9 / 16 * k * b ≤
      2 * k ^ 2 * (∫ r in a..b, r * ‖f r‖ ^ 2) + ∫ r in a..b, (r * ‖h r‖ ^ 2 + r / 4) := by
  have hsub : Icc a b ⊆ Ioi 0 := fun r hr => ha.trans_le hr.1
  have hsub' : uIcc a b ⊆ Ioi 0 := by rwa [uIcc_of_le hab]
  have c0 := H.cf.mono hsub'
  have c1 := H.cf'.mono hsub'
  have c2 := H.ch.mono hsub'
  have c3 := H.cact.mono hsub'
  have hd : ∀ r ∈ uIcc a b, HasDerivAt (fun r => r * ⟪f r, f' r⟫)
      (r * ⟪f r, h r⟫ + 2 * k ^ 2 * (r * act k f f' r) - 2 * k ^ 2 * (r * ‖f r‖ ^ 2)) r := by
    intro r hr
    have hr0 : 0 < r := hsub' hr
    have h1 := (hasDerivAt_id r).mul ((H.d1 r hr0).inner ℝ (H.d2 r hr0))
    refine h1.congr_deriv ?_
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    unfold act
    simp only [id]
    field_simp; ring
  have i1 : IntervalIntegrable (fun r => r * ⟪f r, h r⟫) volume a b :=
    (continuousOn_id.mul (ContinuousOn.inner (𝕜 := ℝ) c0 c2)).intervalIntegrable
  have i2 : IntervalIntegrable (fun r => r * act k f f' r) volume a b := (continuousOn_id.mul c3).intervalIntegrable
  have i3 : IntervalIntegrable (fun r => r * ‖f r‖ ^ 2) volume a b :=
    (continuousOn_id.mul (c0.norm.pow 2)).intervalIntegrable
  have i4 : IntervalIntegrable (fun r => r * ‖h r‖ ^ 2 + r / 4) volume a b :=
    ContinuousOn.intervalIntegrable (by fun_prop)
  have hftc := integral_eq_sub_of_hasDerivAt hd ((i1.add (i2.const_mul _)).sub (i3.const_mul _))
  rw [intervalIntegral.integral_sub (i1.add (i2.const_mul _)) (i3.const_mul _),
    intervalIntegral.integral_add i1 (i2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  have hb0 : 0 < b := ha.trans_le hab
  have b1 : |b * ⟪f b, f' b⟫| ≤ 9 / 32 * k * b := by
    rw [abs_mul, abs_of_pos hb0]
    have h1 := (abs_real_inner_le_norm (f b) (f' b)).trans (norm_mul_le_act hk b)
    have h2 := mul_le_mul_of_nonneg_left (he b (right_mem_Icc.2 hab)).2 hk.le
    nlinarith
  have b2 : |a * ⟪f a, f' a⟫| ≤ 9 / 32 * k * b := by
    rw [abs_mul, abs_of_pos ha]
    have h1 := (abs_real_inner_le_norm (f a) (f' a)).trans (norm_mul_le_act hk a)
    have h2 := mul_le_mul_of_nonneg_left (he a (left_mem_Icc.2 hab)).2 hk.le
    have h3 : a * |⟪f a, f' a⟫| ≤ a * (k * (9 / 32)) := mul_le_mul_of_nonneg_left (h1.trans h2) ha.le
    have h4 : a * (k * (9 / 32)) ≤ b * (k * (9 / 32)) := by gcongr
    linarith
  have b3 : 3 / 32 * a * (b - a) ≤ ∫ r in a..b, r * act k f f' r := by
    have h1 : ∫ r in a..b, (3 / 32 * a : ℝ) ≤ ∫ r in a..b, r * act k f f' r := by
      refine integral_mono_on hab _root_.intervalIntegrable_const i2 fun r hr => ?_
      have := (he r hr).1
      have h3 : 0 ≤ r := (hsub hr).le
      nlinarith [hr.1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have b4 : ∫ r in a..b, -(r * ⟪f r, h r⟫) ≤ ∫ r in a..b, (r * ‖h r‖ ^ 2 + r / 4) := by
    refine integral_mono_on hab i1.neg i4 fun r hr => ?_
    have hr0 : 0 < r := hsub hr
    have h1 : -⟪f r, h r⟫ ≤ ‖f r‖ * ‖h r‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h2 : ‖f r‖ ≤ 1 := by
      have h3 := norm_sq_le_act (k := k) (f := f) (f' := f') r
      have h4 := (he r hr).2
      have h5 : ‖f r‖ ^ 2 ≤ 1 ^ 2 := by linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h5
    have h3 : ‖f r‖ * ‖h r‖ ≤ ‖h r‖ ^ 2 + 1 / 4 := by
      nlinarith [sq_nonneg (‖h r‖ - 1 / 2), norm_nonneg (h r)]
    have h4 : r * -⟪f r, h r⟫ ≤ r * (‖h r‖ ^ 2 + 1 / 4) := mul_le_mul_of_nonneg_left (h1.trans h3) hr0.le
    linarith
  rw [intervalIntegral.integral_neg] at b4
  have b5 := abs_le.1 b1
  have b6 := abs_le.1 b2
  have b7 : 2 * k ^ 2 * (3 / 32 * a * (b - a)) ≤ 2 * k ^ 2 * ∫ r in a..b, r * act k f f' r :=
    mul_le_mul_of_nonneg_left b3 (by positivity)
  have b8 : 2 * k ^ 2 * (3 / 32 * a * (b - a)) = 3 / 16 * k ^ 2 * a * (b - a) := by ring
  linarith [b5.1, b5.2, b6.1, b6.2]

/-- Inside a drop of `e` there is an interval on which `e` stays between the two levels. -/
theorem exists_window (H : RadialODE k f f' h) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h1 : 9 / 32 ≤ act k f f' a)
    (h2 : act k f f' b ≤ 3 / 32) : ∃ s t, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ 9 / 32 ≤ act k f f' s ∧ act k f f' t ≤ 3 / 32 ∧
      ∀ r ∈ Icc s t, 3 / 32 ≤ act k f f' r ∧ act k f f' r ≤ 9 / 32 := by
  have hc : ContinuousOn (act k f f') (Icc a b) := H.cact.mono fun r hr => ha.trans_le hr.1
  have cA : IsCompact (Icc a b ∩ act k f f' ⁻¹' Iic (3 / 32)) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t, ht, htl⟩ := cA.exists_isLeast ⟨b, right_mem_Icc.2 hab, h2⟩
  have hct : ContinuousOn (act k f f') (Icc a t) := hc.mono (Icc_subset_Icc_right ht.1.2)
  have cB : IsCompact (Icc a t ∩ act k f f' ⁻¹' Ici (9 / 32)) :=
    isCompact_Icc.of_isClosed_subset (hct.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨s, hs, hsg⟩ := cB.exists_isGreatest ⟨a, left_mem_Icc.2 ht.1.1, h1⟩
  have hst : s < t := hs.1.2.lt_of_ne fun h => by
    have e1 : act k f f' t ≤ 3 / 32 := ht.2
    have e2 : 9 / 32 ≤ act k f f' s := hs.2
    rw [h] at e2; linarith
  have hopen : ∀ r ∈ Ioo s t, 3 / 32 ≤ act k f f' r ∧ act k f f' r ≤ 9 / 32 := by
    intro r hr
    have hra : a ≤ r := hs.1.1.trans hr.1.le
    refine ⟨?_, ?_⟩
    · by_contra hcon; push_neg at hcon
      exact absurd (htl ⟨⟨hra, hr.2.le.trans ht.1.2⟩, hcon.le⟩) (not_le.2 hr.2)
    · by_contra hcon; push_neg at hcon
      exact absurd (hsg ⟨⟨hra, hr.2.le⟩, hcon.le⟩) (not_le.2 hr.1)
  have hcl : Icc s t ⊆ Icc s t ∩ act k f f' ⁻¹' Icc (3 / 32) (9 / 32) := by
    have hcs : ContinuousOn (act k f f') (Icc s t) := hct.mono (Icc_subset_Icc_left hs.1.1)
    have hcl := hcs.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Icc (a := (3 / 32 : ℝ)) (b := 9 / 32))
    have h3 : Ioo s t ⊆ Icc s t ∩ act k f f' ⁻¹' Icc (3 / 32) (9 / 32) :=
      fun r hr => ⟨Ioo_subset_Icc_self hr, hopen r hr⟩
    have h4 := closure_minimal h3 hcl
    rwa [closure_Ioo hst.ne] at h4
  exact ⟨s, t, hs.1.1, hst.le, ht.1.2, hs.2, ht.2, fun r hr => (hcl hr).2⟩

theorem ii_h (H : RadialODE k f f' h) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => r * ‖h r‖ ^ 2) volume s t := by
  have hsub : uIcc s t ⊆ Ioi 0 := fun r hr => by rw [uIcc_of_le hst] at hr; exact hs.trans_le hr.1
  have c2 := H.ch.mono hsub
  exact ContinuousOn.intervalIntegrable (by fun_prop)

theorem ii_f (H : RadialODE k f f' h) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => r * ‖f r‖ ^ 2) volume s t := by
  have hsub : uIcc s t ⊆ Ioi 0 := fun r hr => by rw [uIcc_of_le hst] at hr; exact hs.trans_le hr.1
  have c2 := H.cf.mono hsub
  exact ContinuousOn.intervalIntegrable (by fun_prop)

/-- A transition that is cheap in `h` is not too short. -/
theorem length_ge (H : RadialODE k f f' h) (hk0 : 0 < k) {s t m₁ : ℝ} (hs0 : 0 < s) (hst : s ≤ t)
    (hmk : m₁ ≤ k) (hms : m₁ ≤ s) (e1 : 9 / 32 ≤ act k f f' s) (e2 : act k f f' t ≤ 3 / 32)
    (he : ∀ r ∈ Icc s t, 3 / 32 ≤ act k f f' r ∧ act k f f' r ≤ 9 / 32)
    (hT : ∫ r in s..t, r * ‖h r‖ ^ 2 ≤ 1 / 10000 * (s * m₁)) : m₁ / 5 ≤ t - s := by
  by_contra hshort
  push_neg at hshort
  have hd := drop_le H hk0 hs0 hst he
  have e3 : ∫ r in s..t, (r / s * ‖h r‖ ^ 2 / k + 1 / (4 * k) + 27 / (50 * s)) =
      1 / (s * k) * (∫ r in s..t, r * ‖h r‖ ^ 2) + (t - s) * (1 / (4 * k) + 27 / (50 * s)) := by
    have : (fun r => r / s * ‖h r‖ ^ 2 / k + 1 / (4 * k) + 27 / (50 * s)) =
        fun r => 1 / (s * k) * (r * ‖h r‖ ^ 2) + (1 / (4 * k) + 27 / (50 * s)) := by
      funext r; field_simp; ring
    rw [this, intervalIntegral.integral_add ((ii_h H hs0 hst).const_mul _) _root_.intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  rw [e3] at hd
  have e4 : 53 / 100 ≤ √(act k f f' s) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have e5 : √(act k f f' t) ≤ 307 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
  have e6 : 1 / (s * k) * (∫ r in s..t, r * ‖h r‖ ^ 2) ≤ 1 / 10000 := by
    calc 1 / (s * k) * (∫ r in s..t, r * ‖h r‖ ^ 2) ≤ 1 / (s * k) * (1 / 10000 * (s * m₁)) := by gcongr
      _ = m₁ / k * (1 / 10000) := by field_simp
      _ ≤ 1 * (1 / 10000) := by gcongr; exact (div_le_one hk0).2 hmk
      _ = _ := one_mul _
  have h3 : (t - s) * (1 / (4 * k)) ≤ 1 / 20 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h4 : (t - s) * (27 / (50 * s)) ≤ 27 / 250 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [mul_add] at hd
  linarith

/-- The mass on a window of length `m₁/5`. -/
theorem window_mass (H : RadialODE k f f' h) (hk : 40 ≤ k) {s u m₁ : ℝ} (hs0 : 0 < s) (hm1 : 1 ≤ m₁)
    (hmk : m₁ ≤ k) (hms : m₁ ≤ s) (hu : u = s + m₁ / 5)
    (heu : ∀ r ∈ Icc s u, 3 / 32 ≤ act k f f' r ∧ act k f f' r ≤ 9 / 32)
    (hT : ∫ r in s..u, r * ‖h r‖ ^ 2 ≤ 1 / 10000 * (s * m₁)) :
    3 / 320 * (s * m₁) ≤ ∫ r in s..u, r * ‖f r‖ ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hsu : s ≤ u := by rw [hu]; linarith
  have hmass := mass_ge H hk0 hs0 hsu heu
  have i2 : IntervalIntegrable (fun r : ℝ => r / 4) volume s u :=
    (by fun_prop : Continuous fun r : ℝ => r / 4).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (ii_h H hs0 hsu) i2] at hmass
  have e2 : ∫ r in s..u, r / 4 ≤ (u - s) * (u / 4) := by
    have h3 : ∫ r in s..u, r / 4 ≤ ∫ r in s..u, (u / 4 : ℝ) :=
      integral_mono_on hsu i2 _root_.intervalIntegrable_const fun r hr => by linarith [hr.2]
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h3
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ r in s..u, r * ‖f r‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ r in s..u, r * ‖h r‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ r in s..u, r / 4 := ⟨_, rfl⟩
  rw [← hY] at hT
  rw [← hZ] at e2
  rw [← hX, ← hY, ← hZ] at hmass
  rw [← hX]
  have hus : u - s = m₁ / 5 := by rw [hu]; ring
  have hu65 : u ≤ 6 / 5 * s := by rw [hu]; linarith
  rw [hus] at hmass e2
  have g1 : 9 / 16 * k * u ≤ 27 / 40 * (k * s) := by
    calc 9 / 16 * k * u ≤ 9 / 16 * k * (6 / 5 * s) := by gcongr
      _ = _ := by ring
  have g2 : m₁ / 5 * (u / 4) ≤ 3 / 50 * (k * s) := by
    have hu0 : 0 ≤ u := by linarith
    calc m₁ / 5 * (u / 4) ≤ k / 5 * (6 / 5 * s / 4) := by gcongr
      _ = _ := by ring
  have g3 : 1 / 10000 * (s * m₁) ≤ 1 / 10000 * (k * s) := by
    calc 1 / 10000 * (s * m₁) ≤ 1 / 10000 * (s * k) := by gcongr
      _ = _ := by ring
  have g4 : 3 / 4 * (k * s) ≤ 3 / 160 * (k ^ 2 * s * m₁) := by
    have h3 : 40 * 1 ≤ k * m₁ := mul_le_mul hk hm1 zero_le_one hk0.le
    have h4 : 0 ≤ 3 / 160 * (k * s) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    calc 3 / 4 * (k * s) = 3 / 160 * (k * s) * (40 * 1) := by ring
      _ ≤ 3 / 160 * (k * s) * (k * m₁) := h5
      _ = _ := by ring
  have h3 : 3 / 16 * k ^ 2 * s * (m₁ / 5) = 3 / 80 * (k ^ 2 * s * m₁) := by ring
  rw [h3] at hmass
  have h4 : 0 ≤ k * s := by positivity
  have g5 : 3 / 160 * (k ^ 2 * s * m₁) ≤ 2 * k ^ 2 * X := by
    clear hX hY hZ hu heu H hms hm1 h3 hmk hus hu65 hsu i2
    linarith only [hmass, g1, g2, g3, g4, hT, e2, h4]
  have g6 : 2 * k ^ 2 * (3 / 320 * (s * m₁)) ≤ 2 * k ^ 2 * X := by
    calc 2 * k ^ 2 * (3 / 320 * (s * m₁)) = 3 / 160 * (k ^ 2 * s * m₁) := by ring
      _ ≤ _ := g5
  exact le_of_mul_le_mul_left g6 (by positivity)

/-- The energy density of a radial field. -/
noncomputable def rdens (f h : ℝ → E) (r : ℝ) : ℝ := r * (‖h r‖ ^ 2 + pot (f r))

theorem rdens_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ rdens f h r :=
  mul_nonneg hr (add_nonneg (sq_nonneg _) (pot_nonneg _))

theorem ii_dens (H : RadialODE k f f' h) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    IntervalIntegrable (rdens f h) volume s t := by
  have hsub : uIcc s t ⊆ Ioi 0 := fun r hr => by rw [uIcc_of_le hst] at hr; exact hs.trans_le hr.1
  have c1 := H.cf.mono hsub
  have c2 := H.ch.mono hsub
  refine ContinuousOn.intervalIntegrable ?_
  unfold rdens pot; fun_prop

theorem h_le_dens (H : RadialODE k f f' h) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ∫ r in s..t, r * ‖h r‖ ^ 2 ≤ ∫ r in s..t, rdens f h r := by
  refine integral_mono_on hst (ii_h H hs hst) (ii_dens H hs hst) fun r hr => ?_
  have hr0 : 0 < r := hs.trans_le hr.1
  have := mul_nonneg hr0.le (pot_nonneg (f r))
  unfold rdens; linarith

theorem f_le_dens (H : RadialODE k f f' h) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (he : ∀ r ∈ Icc s t, act k f f' r ≤ 9 / 32) :
    3 / 256 * (∫ r in s..t, r * ‖f r‖ ^ 2) ≤ ∫ r in s..t, rdens f h r := by
  rw [← intervalIntegral.integral_const_mul]
  refine integral_mono_on hst ((ii_f H hs hst).const_mul _) (ii_dens H hs hst) fun r hr => ?_
  have hr0 : 0 < r := hs.trans_le hr.1
  have h3 := norm_sq_le_act (k := k) (f := f) (f' := f') r
  have h4 := he r hr
  have h5 : ‖f r‖ ^ 2 ≤ 9 / 16 := by linarith
  have h6 : 9 / 256 ≤ (‖f r‖ ^ 2 - 3 / 4) ^ 2 := by nlinarith
  have h7 : 3 / 256 * ‖f r‖ ^ 2 ≤ pot (f r) := by
    unfold pot
    have := mul_le_mul_of_nonneg_left h6 (sq_nonneg ‖f r‖)
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hr0.le
  have h9 : 0 ≤ r * ‖h r‖ ^ 2 := by positivity
  unfold rdens; linarith

/-- **The cost of a transition.** -/
theorem transition_cost (H : RadialODE k f f' h) (hk : 40 ≤ k) {r₀ a b : ℝ} (hr₀ : 1 ≤ r₀) (ha : r₀ ≤ a) (hab : a ≤ b)
    (h1 : 9 / 32 ≤ act k f f' a) (h2 : act k f f' b ≤ 3 / 32) :
    1 / 10000 * (r₀ * min k r₀) ≤ ∫ r in a..b, rdens f h r := by
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨s, t, has, hst, htb, e1, e2, he⟩ := exists_window H ha0 hab h1 h2
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨m₁, hm⟩ : ∃ m₁, m₁ = min k s := ⟨_, rfl⟩
  have hm1 : 1 ≤ m₁ := by rw [hm]; exact le_min (by linarith) hs1
  have hmk : m₁ ≤ k := by rw [hm]; exact min_le_left _ _
  have hms : m₁ ≤ s := by rw [hm]; exact min_le_right _ _
  have hgoal : r₀ * min k r₀ ≤ s * m₁ := by
    rw [hm]
    exact mul_le_mul (ha.trans has) (min_le_min_left _ (ha.trans has)) (le_min hk0.le (by linarith)) hs0.le
  refine le_trans (mul_le_mul_of_nonneg_left hgoal (by norm_num)) ?_
  have hmono : ∀ u, s ≤ u → u ≤ t → ∫ r in s..u, rdens f h r ≤ ∫ r in a..b, rdens f h r := fun u hu hut =>
    integral_mono_interval has hu (hut.trans htb) ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun r hr => rdens_nonneg (ha0.trans hr.1).le)) (ii_dens H ha0 hab)
  by_contra hcon
  push_neg at hcon
  have hT : ∀ u, s ≤ u → u ≤ t → ∫ r in s..u, r * ‖h r‖ ^ 2 ≤ 1 / 10000 * (s * m₁) := fun u hu hut =>
    (h_le_dens H hs0 hu).trans ((hmono u hu hut).trans hcon.le)
  have hlen := length_ge H hk0 hs0 hst hmk hms e1 e2 he (hT t hst le_rfl)
  have hsu : s ≤ s + m₁ / 5 := by linarith
  have hut : s + m₁ / 5 ≤ t := by linarith
  have heu : ∀ r ∈ Icc s (s + m₁ / 5), 3 / 32 ≤ act k f f' r ∧ act k f f' r ≤ 9 / 32 :=
    fun r hr => he r ⟨hr.1, hr.2.trans hut⟩
  have hX := window_mass H hk hs0 hm1 hmk hms rfl heu (hT _ hsu hut)
  have hfin := (f_le_dens H hs0 hsu fun r hr => (heu r hr).2).trans ((hmono _ hsu hut).trans hcon.le)
  have g7 : 0 < s * m₁ := by positivity
  linarith

end ReyesMath.GC18
