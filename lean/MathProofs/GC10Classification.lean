import MathProofs.GC10Compactness

/-!
# GC10: in which dimensions and at which masses a minimizer exists

`E_d(u) = ∫_{ℝ^d} |Δu|² + |u|² - |u|⁴ + |u|⁶` on `{‖u‖²₂ = m}`.

`gc10`: for every `d ≥ 1` there is `m_c(d) ≥ 0`, equal to `0` exactly for `d ≤ 3`, such that
* `d ≤ 4`: a finite-energy minimizer exists if and only if `m > m_c(d)`;
* `d ≥ 5`: a finite-energy minimizer exists if and only if `m ≥ m_c(d)`.
`m_c(d)` is the largest mass up to which `∫|u|⁴ ≤ ∫|Δu|² + ∫|u|⁶`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC10
open Sobolev Sobolev.H2 SpectralConc FMult

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-! ### Low frequencies control `∫|u|⁴ - ∫|u|⁶` -/

/-- The weight used in the layer-cake formula. -/
def hw (t : ℝ) : ℝ := (Iic (1 : ℝ)).indicator (fun t => 4 * t) t

theorem hw_of_le {t : ℝ} (h : t ≤ 1) : hw t = 4 * t := indicator_of_mem (show t ∈ Iic (1 : ℝ) from h) _
theorem hw_of_gt {t : ℝ} (h : 1 < t) : hw t = 0 := indicator_of_notMem (by simpa using h) _

theorem hw_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ hw t := by
  rcases le_or_gt t 1 with h1 | h1
  · rw [hw_of_le h1]; positivity
  · rw [hw_of_gt h1]

theorem hw_int (t : ℝ) : IntervalIntegrable hw volume 0 t := by
  have h : IntervalIntegrable (fun t : ℝ => 4 * t) volume 0 t := by
    exact (by fun_prop : Continuous fun t : ℝ => 4 * t).intervalIntegrable _ _
  exact ⟨h.1.indicator measurableSet_Iic, h.2.indicator measurableSet_Iic⟩

theorem hw_int' (t : ℝ) : IntervalIntegrable (fun t => t ^ 2 * hw t) volume 0 t := by
  have h : IntervalIntegrable (fun t : ℝ => t ^ 2 * (4 * t)) volume 0 t := by
    exact (by fun_prop : Continuous fun t : ℝ => t ^ 2 * (4 * t)).intervalIntegrable _ _
  have e : (fun t => t ^ 2 * hw t) = (Iic (1 : ℝ)).indicator fun t => t ^ 2 * (4 * t) := by
    funext t
    by_cases h1 : t ≤ 1
    · rw [hw_of_le h1, indicator_of_mem (show t ∈ Iic (1 : ℝ) from h1)]
    · rw [hw_of_gt (not_le.1 h1), indicator_of_notMem (by simpa using h1), mul_zero]
  rw [e]
  exact ⟨h.1.indicator measurableSet_Iic, h.2.indicator measurableSet_Iic⟩

theorem hw_primitive {T : ℝ} (hT : 0 ≤ T) : ∫ t in (0 : ℝ)..T, hw t ≤ 2 * T ^ 2 := by
  have h1 : ∫ t in (0 : ℝ)..T, hw t ≤ ∫ t in (0 : ℝ)..T, 4 * t := by
    refine intervalIntegral.integral_mono_on hT (hw_int T)
      ((by fun_prop : Continuous fun t : ℝ => 4 * t).intervalIntegrable _ _) fun t ht => ?_
    rcases le_or_gt t 1 with h2 | h2
    · rw [hw_of_le h2]
    · rw [hw_of_gt h2]; linarith [ht.1]
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_id]; ring

theorem hw_lower {T : ℝ} (hT : 0 ≤ T) : T ^ 4 - T ^ 6 ≤ ∫ t in (0 : ℝ)..T, t ^ 2 * hw t := by
  rcases le_or_gt T 1 with h1 | h1
  · have h2 : ∫ t in (0 : ℝ)..T, t ^ 2 * hw t = ∫ t in (0 : ℝ)..T, 4 * t ^ 3 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hT] at ht
      beta_reduce
      rw [hw_of_le (ht.2.trans h1)]; ring
    rw [h2, intervalIntegral.integral_const_mul, integral_pow]
    have : 0 ≤ T ^ 6 := by positivity
    norm_num; linarith
  · have h2 : 0 ≤ ∫ t in (0 : ℝ)..T, t ^ 2 * hw t :=
      intervalIntegral.integral_nonneg hT fun t ht => mul_nonneg (sq_nonneg _) (hw_nonneg ht.1)
    have h3 : T ^ 4 ≤ T ^ 6 := pow_le_pow_right₀ h1.le (by norm_num)
    linarith

/-- If `∫_{|ξ|<r} |û| ≤ r² / 2` for `r ≤ 1`, then `∫|u|⁴ - ∫|u|⁶ ≤ ½ ∫|Δu|²`. -/
theorem defocus {U : H2 d} (h6 : Six U) (h : ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∫ ξ in Metric.ball (0 : Rd) r, ‖fourierL2 U.val ξ‖ ≤ r ^ 2 / 2) : Q U - S U ≤ D U / 2 := by
  have hset : ∀ t : ℝ, 0 < t → {ξ : Rd | ‖ξ‖ ^ 2 < t} = Metric.ball 0 (√t) := fun t ht => by
    ext ξ
    rw [mem_setOf_eq, mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _)]
  have h1 := layer U.val (Λ := fun ξ : Rd => ‖ξ‖ ^ 2) (by fun_prop) (fun ξ => sq_nonneg _)
    (h := hw) (fun t ht => hw_nonneg ht.le) (fun t _ => hw_int t) (fun t _ => hw_int' t)
    (fun t ht hne => by
      have ht1 : t ≤ 1 := by
        by_contra hcon; exact hne (hw_of_gt (not_le.1 hcon))
      rw [hset t ht]
      refine ⟨integrableOn_L2 _ (ball_fin _), (h _ (Real.sqrt_pos.2 ht) (Real.sqrt_le_one.2 ht1)).trans ?_⟩
      rw [Real.sq_sqrt ht.le])
  have hi : Integrable fun x => ‖U.val x‖ ^ 4 - ‖U.val x‖ ^ 6 := h6.four.sub h6
  have h2 : ENNReal.ofReal (Q U - S U) ≤
      ∫⁻ x, ENNReal.ofReal (∫ t in (0 : ℝ)..‖U.val x‖, t ^ 2 * hw t) := by
    have e : Q U - S U = ∫ x, (‖U.val x‖ ^ 4 - ‖U.val x‖ ^ 6) := by rw [integral_sub h6.four h6]; rfl
    rw [e]
    refine (ENNReal.ofReal_le_ofReal (integral_mono hi hi.pos_part fun x => le_max_left _ _)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hi.pos_part (Eventually.of_forall fun x => le_max_right _ _)]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal (max_le (hw_lower (norm_nonneg _)) ?_)
    exact intervalIntegral.integral_nonneg (norm_nonneg _) fun t ht =>
      mul_nonneg (sq_nonneg _) (hw_nonneg ht.1)
  have h3 : 4 * ∫⁻ ξ : Rd, ENNReal.ofReal (∫ t in (0 : ℝ)..‖ξ‖ ^ 2, hw t) *
      ENNReal.ofReal (‖fourierL2 U.val ξ‖ ^ 2) ≤ ENNReal.ofReal (D U / 2) := by
    have h4 : ∀ ξ : Rd, ENNReal.ofReal (∫ t in (0 : ℝ)..‖ξ‖ ^ 2, hw t) *
        ENNReal.ofReal (‖fourierL2 U.val ξ‖ ^ 2) ≤
        ENNReal.ofReal (1 / 8 * (qS ξ ^ 2 * ‖fourierL2 U.val ξ‖ ^ 2)) := fun ξ => by
      rw [← ENNReal.ofReal_mul' (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 := hw_primitive (sq_nonneg ‖ξ‖)
      have h6 : 2 * (‖ξ‖ ^ 2) ^ 2 ≤ 1 / 8 * qS ξ ^ 2 := by
        have h7 : 4 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
        have h8 : 4 * ‖ξ‖ ^ 2 ≤ qS ξ := by rw [qS]; gcongr
        nlinarith [pow_le_pow_left₀ (by positivity) h8 2]
      calc _ ≤ 1 / 8 * qS ξ ^ 2 * ‖fourierL2 U.val ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (h5.trans h6) (sq_nonneg _)
        _ = _ := by ring
    calc _ ≤ 4 * ∫⁻ ξ : Rd, ENNReal.ofReal (1 / 8 * (qS ξ ^ 2 * ‖fourierL2 U.val ξ‖ ^ 2)) := by
          gcongr with ξ; exact h4 ξ
      _ = ENNReal.ofReal 4 * ENNReal.ofReal (1 / 8 * D U) := by
          rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_D U).const_mul _)
            (Eventually.of_forall fun ξ => by positivity), integral_const_mul, ← D_eq,
            ENNReal.ofReal_ofNat]
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have h9 := (h2.trans h1).trans h3
  have hD := D_nonneg U
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h9

/-- The volume of the unit ball. -/
def om (d : ℕ) : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

theorem om_pos : 0 < om d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' (ball_fin 1)

theorem vol_ball {r : ℝ} (hr : 0 < r) : (volume (Metric.ball (0 : Rd) r)).toReal = r ^ d * om d := by
  rw [Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), om]

/-- Cauchy-Schwarz on a set of finite measure. -/
theorem cs_set (f : L2 d) {A : Set Rd} (hfin : volume A ≠ ⊤) :
    (∫ ξ in A, ‖f ξ‖) ^ 2 ≤ (volume A).toReal * ∫ ξ in A, ‖f ξ‖ ^ 2 := by
  have h1 : Integrable (fun ξ => ‖f ξ‖) (volume.restrict A) := (integrableOn_L2 f hfin).norm
  have h2 : Integrable (fun ξ => ‖f ξ‖ ^ 2) (volume.restrict A) := (integrable_norm_sq_L2 f).integrableOn
  have hc : ∀ c : ℝ, Integrable (fun _ : Rd => c) (volume.restrict A) := fun c => integrableOn_const hfin
  have h3 : ∀ c : ℝ, 0 ≤ c ^ 2 * (volume A).toReal - 2 * c * (∫ ξ in A, ‖f ξ‖) + ∫ ξ in A, ‖f ξ‖ ^ 2 := by
    intro c
    have h4 : 0 ≤ ∫ ξ in A, (c - ‖f ξ‖) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have e : ∫ ξ in A, (c - ‖f ξ‖) ^ 2 = ∫ ξ in A, ((c ^ 2 - 2 * c * ‖f ξ‖) + ‖f ξ‖ ^ 2) :=
      integral_congr_ae (Eventually.of_forall fun ξ => by simp only; ring)
    have i1 : Integrable (fun ξ => c ^ 2 - 2 * c * ‖f ξ‖) (volume.restrict A) :=
      (hc _).sub (h1.const_mul _)
    rw [e, integral_add i1 h2, integral_sub (hc _) (h1.const_mul _),
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real A)] at h4
    exact h4
  obtain ⟨v, hv⟩ : ∃ v, v = (volume A).toReal := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ ξ in A, ‖f ξ‖ := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by rw [hv]; exact ENNReal.toReal_nonneg
  rw [← hv, ← hI] at h3 ⊢
  rcases hv0.eq_or_lt with h0 | h0
  · have hA : volume.restrict A = 0 := Measure.restrict_eq_zero.2 (by
      rw [← h0, eq_comm, ENNReal.toReal_eq_zero_iff] at hv
      exact hv.resolve_right hfin)
    rw [hI, hA]; simp [← h0]
  · have h5 := h3 (I / v)
    have h6 : (I / v) ^ 2 * v - 2 * (I / v) * I = -(I ^ 2 / v) := by field_simp; ring
    rw [h6] at h5
    have h7 : I ^ 2 / v ≤ ∫ ξ in A, ‖f ξ‖ ^ 2 := by linarith
    rw [div_le_iff₀ h0] at h7; linarith

theorem low_int (U : H2 d) {r : ℝ} (hr : 0 < r) :
    (∫ ξ in Metric.ball (0 : Rd) r, ‖fourierL2 U.val ξ‖) ^ 2 ≤ r ^ d * om d * M U := by
  refine (cs_set _ (ball_fin r)).trans ?_
  rw [vol_ball hr, M_eq]
  have := om_pos (d := d)
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_norm_sq_L2 _)
    (Eventually.of_forall fun _ => sq_nonneg _)) (by positivity)

/-- **Small mass**, `d ≥ 4`. -/
theorem small_mass (hd : 4 ≤ d) {U : H2 d} (h6 : Six U) (hM : M U ≤ 1 / (4 * om d)) :
    Q U - S U ≤ D U / 2 := by
  refine defocus h6 fun r hr hr1 => ?_
  have hω := om_pos (d := d)
  refine le_of_sq_le_sq ((low_int U hr).trans ?_) (by positivity)
  have h1 : r ^ d ≤ r ^ 4 := pow_le_pow_of_le_one hr.le hr1 hd
  calc r ^ d * om d * M U ≤ r ^ 4 * om d * (1 / (4 * om d)) := by
        have := M_nonneg U; gcongr
    _ = _ := by field_simp; ring

/-- **Small `∫|Δu|²`**, `d ≥ 5`. -/
theorem small_D (hd : 5 ≤ d) {B : ℝ} (hB : 0 < B) : ∃ δ > 0, ∀ U : H2 d, Six U → M U ≤ B →
    D U ≤ δ → Q U - S U ≤ D U / 2 := by
  have hω := om_pos (d := d)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min 1 (1 / (16 * om d * B)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_min one_pos (by positivity)
  have hρ1 : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have hρ2 : 16 * om d * B * ρ ≤ 1 := by
    have : ρ ≤ 1 / (16 * om d * B) := by rw [hρ]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨ρ ^ 8 / (16 * om d), by positivity, fun U h6 hM hD => defocus h6 fun r hr hr1 => ?_⟩
  have hM0 := M_nonneg U
  have hsmall : ∀ s : ℝ, 0 < s → s ≤ ρ →
      ∫ ξ in Metric.ball (0 : Rd) s, ‖fourierL2 U.val ξ‖ ≤ s ^ 2 / 4 := fun s hs hsρ => by
    refine le_of_sq_le_sq ((low_int U hs).trans ?_) (by positivity)
    have h1 : s ^ d ≤ s ^ 5 := pow_le_pow_of_le_one hs.le (hsρ.trans hρ1) hd
    have h2 : 16 * om d * B * s ≤ 1 := le_trans (by gcongr) hρ2
    calc s ^ d * om d * M U ≤ s ^ 5 * om d * B := by gcongr
      _ = s ^ 4 * (16 * om d * B * s) / 16 := by ring
      _ ≤ s ^ 4 * 1 / 16 := by gcongr
      _ = _ := by ring
  rcases le_or_gt r ρ with h | h
  · exact (hsmall r hr h).trans (by nlinarith [sq_nonneg r])
  have hmeas : MeasurableSet (Metric.ball (0 : Rd) ρ) := measurableSet_ball
  have hsplit : ∫ ξ in Metric.ball (0 : Rd) r, ‖fourierL2 U.val ξ‖ =
      (∫ ξ in Metric.ball (0 : Rd) r ∩ Metric.ball 0 ρ, ‖fourierL2 U.val ξ‖) +
        ∫ ξ in Metric.ball (0 : Rd) r \ Metric.ball 0 ρ, ‖fourierL2 U.val ξ‖ :=
    (integral_inter_add_diff hmeas (integrableOn_L2 _ (ball_fin r)).norm).symm
  have hinter : Metric.ball (0 : Rd) r ∩ Metric.ball 0 ρ = Metric.ball 0 ρ :=
    inter_eq_right.2 (Metric.ball_subset_ball h.le)
  have hhigh : ∫ ξ in Metric.ball (0 : Rd) r \ Metric.ball 0 ρ, ‖fourierL2 U.val ξ‖ ≤ ρ ^ 2 / 4 := by
    have hfin : volume (Metric.ball (0 : Rd) r \ Metric.ball 0 ρ) ≠ ⊤ :=
      ne_top_of_le_ne_top (ball_fin r) (measure_mono diff_subset)
    refine le_of_sq_le_sq ((cs_set _ hfin).trans ?_) (by positivity)
    have h1 : (volume (Metric.ball (0 : Rd) r \ Metric.ball 0 ρ)).toReal ≤ om d := by
      rw [om]
      exact ENNReal.toReal_mono (ball_fin 1) (measure_mono (diff_subset.trans
        (Metric.ball_subset_ball hr1)))
    have h2 : ∫ ξ in Metric.ball (0 : Rd) r \ Metric.ball 0 ρ, ‖fourierL2 U.val ξ‖ ^ 2 ≤ D U / ρ ^ 4 := by
      refine le_trans ?_ ((norm_sub_cutF_sq hmeas U.val).symm.le.trans (norm_sub_low_sq hρ0 U))
      exact setIntegral_mono_set (integrable_norm_sq_L2 _).integrableOn
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun ξ hξ => hξ.2)
    have hD0 := D_nonneg U
    calc _ ≤ om d * (ρ ^ 8 / (16 * om d) / ρ ^ 4) := by
          refine mul_le_mul h1 (h2.trans (by gcongr)) (integral_nonneg fun _ => sq_nonneg _) hω.le
      _ = _ := by field_simp; ring
  rw [hsplit, hinter]
  have h3 := hsmall ρ hρ0 le_rfl
  have h4 : ρ ^ 2 ≤ r ^ 2 := by gcongr
  linarith

/-! ### The threshold mass -/

/-- The masses at which some finite-energy `u` has `∫|u|⁴ > ∫|Δu|² + ∫|u|⁶`. -/
def Bind (d : ℕ) : Set ℝ := {m | 0 < m ∧ ∃ U : H2 d, Six U ∧ M U = m ∧ J 1 U < 0}

theorem exists_six [NeZero d] : ∃ U : H2 d, Six U ∧ 0 < M U := by
  obtain ⟨φ, hφ⟩ : ∃ φ : SchwartzMap Rd ℂ, toL2 φ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 : ∀ f : L2 d, f = 0 := fun f =>
      denseRange_toL2.induction_on f (isClosed_eq continuous_id continuous_const) hcon
    have h2 := h1 (ind (Metric.ball 0 1) measurableSet_ball (ball_fin 1))
    have h3 := norm_ind_sq (Metric.ball (0 : Rd) 1) measurableSet_ball (ball_fin 1)
    rw [h2, norm_zero] at h3
    have := om_pos (d := d)
    rw [om] at this
    simp at h3
    linarith
  refine ⟨H2.ofSchwartz φ, ?_, ?_⟩
  · have h1 : MemLp (⇑φ) 6 (volume : Measure Rd) := φ.memLp 6 volume
    have h2 := h1.integrable_norm_pow (p := 6) (by norm_num)
    refine h2.congr ?_
    filter_upwards [coeFn_toL2 φ] with x e
    show _ = ‖(toL2 φ : Rd → ℂ) x‖ ^ 6
    rw [e]
  · exact pow_pos (norm_pos_iff.2 hφ) 2

theorem Q_pos' {U : H2 d} (h : Six U) (hM : 0 < M U) : 0 < Q U := by
  have := integral_pow_pos U hM (n := 2) two_ne_zero h.four
  simpa [Q] using this

theorem S_pos' {U : H2 d} (h : Six U) (hM : 0 < M U) : 0 < S U := by
  have := integral_pow_pos U hM (n := 3) three_ne_zero h
  simpa [S] using this

theorem bind_up [NeZero d] {m m' : ℝ} (h : m ∈ Bind d) (hm : m ≤ m') : m' ∈ Bind d := by
  obtain ⟨h0, U, h6, hM, hJ⟩ := h
  obtain ⟨s, hs1, hs⟩ := exists_root (d := d) (θ := m' / m) ((one_le_div h0).2 hm)
  have hs0 : 0 < s := by linarith
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := exists_stretch U hs0
  refine ⟨h0.trans_le hm, W, w5 h6, by rw [w1, hs, hM, div_mul_cancel₀ _ h0.ne'], ?_⟩
  have h3 : (s ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs1)
  have h5 : 0 < s ^ d := by positivity
  have h6 : J 1 W ≤ s ^ d * J 1 U := by
    rw [J, J, w2, w3, w4]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (D_nonneg U)) h5.le]
  exact h6.trans_lt (mul_neg_of_pos_of_neg h5 hJ)

theorem bind_open [NeZero d] {m : ℝ} (h : m ∈ Bind d) : ∃ m' ∈ Bind d, m' < m := by
  obtain ⟨h0, U, h6, hM, hJ⟩ := h
  have hc : Continuous fun a : ℝ => a ^ 2 * D U - a ^ 4 * Q U + a ^ 6 * S U := by fun_prop
  have h1 : ∀ᶠ a in 𝓝 (1 : ℝ), a ^ 2 * D U - a ^ 4 * Q U + a ^ 6 * S U < 0 := by
    refine hc.continuousAt.eventually_lt_const ?_
    rw [J] at hJ; simpa using hJ
  have h2 : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ^ 2 * D U - a ^ 4 * Q U + a ^ 6 * S U < 0 ∧ 0 < a ∧ a < 1 :=
    (h1.filter_mono nhdsWithin_le_nhds).and (((lt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin)
  obtain ⟨a, ha, ha0, ha1⟩ := h2.exists
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := exists_scale U ha0 one_pos
  refine ⟨a ^ 2 * m, ⟨by positivity, W, w5 h6, by rw [w1, hM], ?_⟩, ?_⟩
  · rw [J, w2, w3, w4, one_pow, one_pow]; linarith
  · have : a ^ 2 < 1 := pow_lt_one₀ ha0.le ha1 two_ne_zero
    nlinarith

theorem bind_nonempty [NeZero d] : (Bind d).Nonempty := by
  obtain ⟨U, h6, hM⟩ := exists_six (d := d)
  have hQ := Q_pos' h6 hM
  have hS := S_pos' h6 hM
  have hD := D_nonneg U
  -- small amplitude
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 * S U < Q U := by
    refine ⟨√(Q U / (2 * S U)), Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := exists_scale U ha0 one_pos
  rw [one_pow, mul_one] at w2 w3
  rw [one_pow, one_pow, mul_one] at w4
  have hW : 0 < Q W - S W := by
    rw [w3, w4]
    have : a ^ 4 * Q U - a ^ 6 * S U = a ^ 4 * (Q U - a ^ 2 * S U) := by ring
    rw [this]; exact mul_pos (by positivity) (by linarith)
  have hWD := D_nonneg W
  obtain ⟨s, hs1, hs⟩ : ∃ s : ℝ, 1 ≤ s ∧ (s ^ 4)⁻¹ * D W < Q W - S W := by
    refine ⟨1 + D W / (Q W - S W), by have := div_nonneg hWD hW.le; linarith, ?_⟩
    have h1 : 0 ≤ D W / (Q W - S W) := div_nonneg hWD hW.le
    have h2 : 1 + D W / (Q W - S W) ≤ (1 + D W / (Q W - S W)) ^ 4 :=
      le_self_pow₀ (by linarith) (by norm_num)
    rw [inv_mul_lt_iff₀ (by positivity)]
    have h3 : (1 + D W / (Q W - S W)) * (Q W - S W) = Q W - S W + D W := by field_simp
    nlinarith
  have hs0 : 0 < s := by linarith
  obtain ⟨V, v1, v2, v3, v4, v5⟩ := exists_stretch W hs0
  have hMW : 0 < M W := by rw [w1]; positivity
  refine ⟨M V, by rw [v1]; positivity, V, v5 (w5 h6), rfl, ?_⟩
  have h5 : 0 < s ^ d := by positivity
  rw [J, v2, v3, v4, show s ^ d * ((s ^ 4)⁻¹ * D W) - s ^ d * Q W + 1 * (s ^ d * S W) =
    s ^ d * ((s ^ 4)⁻¹ * D W - (Q W - S W)) by ring]
  exact mul_neg_of_pos_of_neg h5 (by linarith)

/-- The threshold mass in dimension `d`. -/
def mc (d : ℕ) : ℝ := sInf (Bind d)

theorem bdd : BddBelow (Bind d) := ⟨0, fun _ h => h.1.le⟩

theorem mc_nonneg : 0 ≤ mc d := Real.sInf_nonneg fun _ h => h.1.le

theorem mem_bind_iff [NeZero d] (m : ℝ) : m ∈ Bind d ↔ mc d < m := by
  constructor
  · intro h
    obtain ⟨m', h1, h2⟩ := bind_open h
    exact (csInf_le bdd h1).trans_lt h2
  · intro h
    obtain ⟨m', h1, h2⟩ := exists_lt_of_csInf_lt bind_nonempty h
    exact bind_up h1 h2.le

theorem J_nonneg [NeZero d] {U : H2 d} (h6 : Six U) (h : M U ≤ mc d) : 0 ≤ J 1 U := by
  rcases (M_nonneg U).eq_or_lt with h0 | h0
  · obtain ⟨h1, h2⟩ := QS_zero_of_M h0.symm
    rw [J, h1, h2, sub_zero, mul_zero, add_zero]; exact D_nonneg U
  · by_contra hcon
    push_neg at hcon
    exact not_lt.2 h ((mem_bind_iff _).1 ⟨h0, U, h6, rfl, hcon⟩)

theorem mc_zero [NeZero d] (hd : d ≤ 3) : mc d = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) mc_nonneg
  rw [zero_add]
  refine csInf_le bdd ⟨hε, ?_⟩
  obtain ⟨U, h6, hM⟩ := exists_six (d := d)
  obtain ⟨W, w1, -, -, -, w5⟩ := exists_scale U (a := √(ε / M U)) (Real.sqrt_pos.2 (by positivity)) one_pos
  have hW : M W = ε := by rw [w1, Real.sq_sqrt (by positivity)]; field_simp
  have hW6 := w5 h6
  have hQ := Q_pos' hW6 (by rw [hW]; exact hε)
  have hc : Continuous fun lam : ℝ => lam ^ (4 - d) * D W - Q W + lam ^ d * S W := by fun_prop
  have h1 : ∀ᶠ lam in 𝓝 (0 : ℝ), lam ^ (4 - d) * D W - Q W + lam ^ d * S W < 0 := by
    refine hc.continuousAt.eventually_lt_const ?_
    have e1 : (0 : ℝ) ^ (4 - d) = 0 := zero_pow (by omega)
    have e2 : (0 : ℝ) ^ d = 0 := zero_pow (NeZero.ne d)
    beta_reduce
    rw [e1, e2]; linarith
  have h2 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ^ (4 - d) * D W - Q W + lam ^ d * S W < 0 ∧ 0 < lam :=
    (h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨lam, hl, hl0⟩ := h2.exists
  obtain ⟨V, v1, v2, v3, v4, v5⟩ := exists_scale W one_pos hl0
  refine ⟨V, v5 hW6, by rw [v1, hW]; ring, ?_⟩
  have h3 : lam ^ 4 = lam ^ d * lam ^ (4 - d) := by rw [← pow_add]; congr 1; omega
  rw [J, v2, v3, v4, h3, show 1 ^ 2 * (lam ^ d * lam ^ (4 - d)) * D W - 1 ^ 4 * lam ^ d * Q W +
    1 * (1 ^ 6 * (lam ^ d) ^ 2 * S W) = lam ^ d * (lam ^ (4 - d) * D W - Q W + lam ^ d * S W) by ring]
  exact mul_neg_of_pos_of_neg (by positivity) hl

theorem mc_pos [NeZero d] (hd : 4 ≤ d) : 0 < mc d := by
  have hω := om_pos (d := d)
  refine lt_of_lt_of_le (by positivity : 0 < 1 / (4 * om d)) (le_csInf bind_nonempty ?_)
  rintro m ⟨-, U, h6, rfl, hJ⟩
  by_contra hcon
  push_neg at hcon
  have := small_mass hd h6 hcon.le
  rw [J] at hJ
  linarith [D_nonneg U]

/-! ### Minimizers -/

/-- The energy of GC10. -/
def E (U : H2 d) : ℝ :=
  ∫ x, (‖U.lap x‖ ^ 2 + ‖U.val x‖ ^ 2 - ‖U.val x‖ ^ 4 + ‖U.val x‖ ^ 6)

/-- `U` is a finite-energy minimizer of `E` at mass `m`. -/
def IsMin (m : ℝ) (U : H2 d) : Prop :=
  Six U ∧ M U = m ∧ ∀ V : H2 d, Six V → M V = m → E U ≤ E V

theorem E_eq {U : H2 d} (h6 : Six U) : E U = J 1 U + M U := by
  have i1 := integrable_norm_sq_L2 U.lap
  have i2 := integrable_sq_val U
  have j1 : Integrable fun x => ‖U.lap x‖ ^ 2 + ‖U.val x‖ ^ 2 := i1.add i2
  have j2 : Integrable fun x => ‖U.lap x‖ ^ 2 + ‖U.val x‖ ^ 2 - ‖U.val x‖ ^ 4 := j1.sub h6.four
  rw [E, integral_add j2 h6, integral_sub j1 h6.four, integral_add i1 i2, ← M_int,
    ← SpectralConc.norm_sq_L2, J, D, Q, S]
  ring

theorem isMin_iff {m : ℝ} {U : H2 d} : IsMin m U ↔
    Six U ∧ M U = m ∧ ∀ V : H2 d, Six V → M V = m → J 1 U ≤ J 1 V := by
  refine and_congr_right fun h6 => and_congr_right fun hM => forall_congr' fun V =>
    forall_congr' fun h6' => forall_congr' fun hM' => ?_
  rw [E_eq h6, E_eq h6', hM, hM', add_le_add_iff_right]

/-- At every mass the infimum of `J` is at most `0`. -/
theorem inf_le_zero [NeZero d] {U : H2 d} (h6 : Six U)
    (hmin : ∀ V : H2 d, Six V → M V = M U → J 1 U ≤ J 1 V) : J 1 U ≤ 0 := by
  have hc : Continuous fun lam : ℝ => lam ^ 4 * D U - lam ^ d * Q U + (lam ^ d) ^ 2 * S U := by fun_prop
  have h1 : Tendsto (fun lam : ℝ => lam ^ 4 * D U - lam ^ d * Q U + (lam ^ d) ^ 2 * S U) (𝓝[>] 0) (𝓝 0) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero_pow four_ne_zero, zero_pow (NeZero.ne d), zero_pow two_ne_zero, zero_mul, zero_mul,
      zero_mul, sub_zero, add_zero] at this
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hl : 0 < lam)
  obtain ⟨V, v1, v2, v3, v4, v5⟩ := exists_scale U one_pos hl
  have := hmin V (v5 h6) (by rw [v1]; ring)
  rw [J, J, v2, v3, v4] at this
  rw [J]; linarith

/-- Above the threshold a minimizer exists. -/
theorem exists_min_above [NeZero d] {m : ℝ} (hm : mc d < m) : ∃ U : H2 d, IsMin m U := by
  obtain ⟨hm0, U₀, h₀, hM₀, hJ₀⟩ := (mem_bind_iff m).2 hm
  obtain ⟨A, hA⟩ : ∃ A : Set ℝ, A = {x | ∃ V : H2 d, Six V ∧ M V = m ∧ J 1 V = x} := ⟨_, rfl⟩
  have hlow : ∀ V : H2 d, Six V → M V = m → D V + S V / 2 - m / 2 ≤ J 1 V := fun V h6 hM => by
    have := Q_le_half h6; rw [hM] at this; rw [J]; linarith
  have hbdd : BddBelow A := by
    refine ⟨-(m / 2), ?_⟩
    rw [hA]; rintro x ⟨V, h6, hM, rfl⟩
    linarith [hlow V h6 hM, D_nonneg V, S_nonneg V]
  have hne : A.Nonempty := ⟨J 1 U₀, by rw [hA]; exact ⟨U₀, h₀, hM₀, rfl⟩⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = sInf A := ⟨_, rfl⟩
  have hℓ0 : ℓ < 0 := by
    rw [hℓ]; exact (csInf_le hbdd (by rw [hA]; exact ⟨U₀, h₀, hM₀, rfl⟩)).trans_lt hJ₀
  have hℓle : ∀ V : H2 d, Six V → M V = m → ℓ ≤ J 1 V := fun V h6 hM => by
    rw [hℓ]; exact csInf_le hbdd (by rw [hA]; exact ⟨V, h6, hM, rfl⟩)
  have hseq : ∀ n : ℕ, ∃ V : H2 d, Six V ∧ M V = m ∧ J 1 V < ℓ + (-ℓ / 2) * (1 / ((n : ℝ) + 1)) := fun n => by
    have hpos : 0 < (-ℓ / 2) * (1 / ((n : ℝ) + 1)) := mul_pos (by linarith) (by positivity)
    obtain ⟨x, hx, hx2⟩ := exists_lt_of_csInf_lt hne (by rw [← hℓ]; linarith :
      sInf A < ℓ + (-ℓ / 2) * (1 / ((n : ℝ) + 1)))
    rw [hA] at hx
    obtain ⟨V, h6, hM, rfl⟩ := hx
    exact ⟨V, h6, hM, hx2⟩
  choose u u6 uM uJ using hseq
  have hneg : ∀ n, J 1 (u n) < ℓ / 2 := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 : (-ℓ / 2) * (1 / ((n : ℝ) + 1)) ≤ (-ℓ / 2) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith [uJ n]
  have uD := fun n => D_nonneg (u n)
  have uS := fun n => S_nonneg (u n)
  have hl := fun n => hlow (u n) (u6 n) (uM n)
  obtain ⟨U, h6, hM, hJ⟩ := compactness (B := m + 1) (q₀ := -ℓ / 2) hm0 hℓle (by linarith) (by linarith) u6
    (fun n => by rw [uM n]; linarith) (fun n => by linarith [hl n, uD n, uS n, hneg n])
    (fun n => by linarith [hl n, uD n, uS n, hneg n])
    (fun n => by have := hneg n; rw [J] at this; linarith [uD n, uS n])
    (by simp_rw [uM]; exact tendsto_const_nhds)
    (e := fun n : ℕ => (-ℓ / 2) * (1 / ((n : ℝ) + 1)))
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (-ℓ / 2))
    (fun n => (uJ n).le)
  exact ⟨U, isMin_iff.2 ⟨h6, hM, fun V h6' hM' => by rw [hJ]; exact hℓle V h6' hM'⟩⟩

/-- In dimension `d ≥ 5` a minimizer exists at the threshold. -/
theorem exists_min_at [NeZero d] (hd : 5 ≤ d) : ∃ U : H2 d, IsMin (mc d) U := by
  have hm := mc_pos (d := d) (by omega)
  have hseq : ∀ n : ℕ, ∃ V : H2 d, Six V ∧ M V = mc d * (1 + 1 / ((n : ℝ) + 1)) ∧ J 1 V < 0 := fun n => by
    have h1 : mc d < mc d * (1 + 1 / ((n : ℝ) + 1)) := by
      have : 0 < mc d * (1 / ((n : ℝ) + 1)) := by positivity
      linarith
    obtain ⟨-, V, h6, hM, hJ⟩ := (mem_bind_iff _).2 h1
    exact ⟨V, h6, hM, hJ⟩
  choose u u6 uM uJ using hseq
  have hM2 : ∀ n, M (u n) ≤ 2 * mc d := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [uM n]; nlinarith
  obtain ⟨δ, hδ, hD⟩ := small_D hd (B := 2 * mc d) (by positivity)
  have uD := fun n => D_nonneg (u n)
  have uS := fun n => S_nonneg (u n)
  have uJ' : ∀ n, D (u n) - Q (u n) + S (u n) < 0 := fun n => by have := uJ n; rw [J] at this; linarith
  have uDδ : ∀ n, δ < D (u n) := fun n => by
    by_contra hcon
    push_neg at hcon
    linarith [hD (u n) (u6 n) (hM2 n) hcon, uJ' n, uD n]
  have uQ := fun n => Q_le_half (u6 n)
  obtain ⟨U, h6, hM, hJ⟩ := compactness (γ := 1) (ℓ := 0) (B := 2 * mc d) (q₀ := δ) hm
    (fun V h6 hV => J_nonneg h6 hV.le) (by positivity) hδ u6 hM2
    (fun n => by linarith [uJ' n, uQ n, hM2 n, uS n, uD n])
    (fun n => by linarith [uJ' n, uQ n, hM2 n, uS n, uD n])
    (fun n => by linarith [uJ' n, uDδ n, uS n])
    (by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.const_add 1).const_mul (mc d)
      rw [add_zero, mul_one] at h1
      exact h1.congr fun n => (uM n).symm)
    (e := fun _ => 0) tendsto_const_nhds (fun n => by rw [add_zero]; exact (uJ n).le)
  exact ⟨U, isMin_iff.2 ⟨h6, hM, fun V h6' hM' => by rw [hJ]; exact J_nonneg h6' hM'.le⟩⟩

/-- Below the threshold there is no minimizer. -/
theorem no_min_below [NeZero d] {m : ℝ} (hm0 : 0 < m) (hm : m < mc d) (U : H2 d) : ¬ IsMin m U := by
  intro h
  obtain ⟨h6, hM, hmin⟩ := isMin_iff.1 h
  have hJ : J 1 U ≤ 0 := inf_le_zero h6 fun V h6' hV => hmin V h6' (hV.trans hM)
  have hU : 0 < M U := by rw [hM]; exact hm0
  obtain ⟨s, hs1, hs⟩ := exists_root (d := d) (θ := mc d / m) ((one_le_div hm0).2 hm.le)
  have hs0 : 0 < s := by linarith
  have hsne : 1 < s := by
    refine lt_of_le_of_ne hs1 fun e => ?_
    rw [← e, one_pow, eq_comm, div_eq_one_iff_eq hm0.ne'] at hs
    linarith
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := exists_stretch U hs0
  have h1 := J_nonneg (w5 h6) (by rw [w1, hs, hM, div_mul_cancel₀ _ hm0.ne'])
  have h2 : J 1 W = s ^ d * (J 1 U - (1 - (s ^ 4)⁻¹) * D U) := by rw [J, J, w2, w3, w4]; ring
  have h3 : (s ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hsne (by norm_num))
  have h4 : 0 < (1 - (s ^ 4)⁻¹) * D U := mul_pos (by linarith) (D_pos hU)
  rw [h2] at h1
  have h5 : s ^ d * (J 1 U - (1 - (s ^ 4)⁻¹) * D U) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

/-- In dimension `d ≤ 4` there is no minimizer at the threshold. -/
theorem no_min_at [NeZero d] (hd : d ≤ 4) (hm0 : 0 < mc d) (U : H2 d) : ¬ IsMin (mc d) U := by
  intro h
  obtain ⟨h6, hM, hmin⟩ := isMin_iff.1 h
  have hJ : J 1 U ≤ 0 := inf_le_zero h6 fun V h6' hV => hmin V h6' (hV.trans hM)
  have hU : 0 < M U := by rw [hM]; exact hm0
  obtain ⟨V, v1, v2, v3, v4, v5⟩ := exists_scale U one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have h1 := J_nonneg (v5 h6) (by rw [v1, hM]; ring_nf; rfl)
  rw [J, v2, v3, v4] at h1
  rw [J] at hJ
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 / 2) ^ d := ⟨_, rfl⟩
  rw [← ht] at h1
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t < 1 := by rw [ht]; exact pow_lt_one₀ (by norm_num) (by norm_num) (NeZero.ne d)
  have ht4 : ((1 : ℝ) / 2) ^ 4 ≤ t := by
    rw [ht]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  have hS := S_pos' h6 hU
  have hDn := D_nonneg U
  have h2 : ((1 : ℝ) / 2) ^ 4 * D U ≤ t * D U := mul_le_mul_of_nonneg_right ht4 hDn
  have h3 : t * (1 - t) * S U > 0 := mul_pos (mul_pos ht0 (by linarith)) hS
  nlinarith

/-- **GC10.** -/
theorem gc10 (d : ℕ) [NeZero d] : ∃ m_c : ℝ, 0 ≤ m_c ∧ (d ≤ 3 → m_c = 0) ∧ (4 ≤ d → 0 < m_c) ∧
    (∀ m > 0, (∃ U : H2 d, IsMin m U) ↔ if d ≤ 4 then m_c < m else m_c ≤ m) ∧
    (∀ U : H2 d, Six U → M U ≤ m_c → Q U ≤ D U + S U) ∧
    ∀ m > m_c, ∃ U : H2 d, Six U ∧ M U = m ∧ D U + S U < Q U := by
  refine ⟨mc d, mc_nonneg, mc_zero, mc_pos, fun m hm => ?_, fun U h6 hU => ?_, fun m hm => ?_⟩
  · split_ifs with hd
    · refine ⟨fun ⟨U, hU⟩ => ?_, exists_min_above⟩
      by_contra hcon
      push_neg at hcon
      rcases hcon.lt_or_eq with h | h
      · exact no_min_below hm h U hU
      · rw [h] at hU hm; exact no_min_at hd hm U hU
    · refine ⟨fun ⟨U, hU⟩ => ?_, fun h => ?_⟩
      · by_contra hcon
        push_neg at hcon
        exact no_min_below hm hcon U hU
      · rcases h.lt_or_eq with h | h
        · exact exists_min_above h
        · rw [← h]; exact exists_min_at (by omega)
  · have := J_nonneg h6 hU
    rw [J] at this; linarith
  · obtain ⟨-, U, h6, hM, hJ⟩ := (mem_bind_iff m).2 hm
    exact ⟨U, h6, hM, by rw [J] at hJ; linarith⟩

end ReyesMath.GC10
