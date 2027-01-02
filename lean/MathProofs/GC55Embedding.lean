import MathProofs.GC10Classification

/-!
# `H²(ℝ⁴)` in `L^s` for every `s > 2`, and an optimizer of `∫|u|⁴ ≤ C ∫|u|² ∫|Δu|²`

Both are consequences of the tools of GC10.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC55
open Sobolev Sobolev.H2 SpectralConc FMult GC10

local notation "R4" => EuclideanSpace ℝ (Fin 4)

/-- `∫ |u|^s`. -/
def T (s : ℝ) (U : H2 4) : ℝ := ∫ x, ‖U.val x‖ ^ s

theorem T_nonneg (s : ℝ) (U : H2 4) : 0 ≤ T s U :=
  integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _

theorem weight_sq_le (ξ : R4) : (1 + ‖ξ‖) ^ 4 ≤ 8 * (1 + qS ξ ^ 2) := by
  have h1 : ‖ξ‖ ^ 2 ≤ qS ξ := by
    have h3 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [qS]; nlinarith [sq_nonneg ‖ξ‖]
  have h2 : (‖ξ‖ ^ 2) ^ 2 ≤ qS ξ ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 := add_pow_le zero_le_one (norm_nonneg ξ) 4
  norm_num at h3
  nlinarith

theorem integrable_weight (U : H2 4) :
    Integrable fun ξ : R4 => (1 + ‖ξ‖) ^ 4 * ‖fourierL2 U.val ξ‖ ^ 2 := by
  have h1 := ((integrable_norm_sq_L2 (fourierL2 U.val)).add (integrable_D U)).const_mul 8
  refine h1.mono' ((by fun_prop : Continuous fun ξ : R4 => (1 + ‖ξ‖) ^ 4).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable _).norm.pow 2)) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  calc _ ≤ 8 * (1 + qS ξ ^ 2) * ‖fourierL2 U.val ξ‖ ^ 2 := by gcongr; exact weight_sq_le ξ
    _ = _ := by ring

theorem weight_bound (U : H2 4) :
    ∫ ξ : R4, (1 + ‖ξ‖) ^ 4 * ‖fourierL2 U.val ξ‖ ^ 2 ≤ 8 * (M U + D U) := by
  rw [M_eq, D_eq, ← integral_add (integrable_norm_sq_L2 _) (integrable_D U), ← integral_const_mul]
  refine integral_mono (integrable_weight U)
    (((integrable_norm_sq_L2 _).add (integrable_D U)).const_mul 8) fun ξ => ?_
  simp only [Pi.add_apply]
  calc _ ≤ 8 * (1 + qS ξ ^ 2) * ‖fourierL2 U.val ξ‖ ^ 2 := by gcongr; exact weight_sq_le ξ
    _ = _ := by ring

theorem tail_int {δ : ℝ} (hδ : 0 < δ) : Integrable fun ξ : R4 => (1 + ‖ξ‖) ^ (-(4 + 2 * δ)) := by
  refine integrable_one_add_norm ?_
  rw [finrank_euclideanSpace_fin]; push_cast; linarith

/-- The `L¹` norm of `û` on a sublevel set of `(1 + |ξ|)^δ`. -/
theorem low_L1 (U : H2 4) {δ : ℝ} (hδ : 0 < δ) {A t : ℝ} (hA : 0 < A) (ht : 0 < t) {C : ℝ}
    (hC : (8 * (M U + D U) + ∫ ξ : R4, (1 + ‖ξ‖) ^ (-(4 + 2 * δ))) / 2 ≤ C) :
    IntegrableOn (fourierL2 U.val : R4 → ℂ) {ξ | A * (1 + ‖ξ‖) ^ δ < t} ∧
      ∫ ξ in {ξ | A * (1 + ‖ξ‖) ^ δ < t}, ‖fourierL2 U.val ξ‖ ≤ t / A * C := by
  have hpos : ∀ ξ : R4, 0 < 1 + ‖ξ‖ := fun ξ => by positivity
  have hm : MeasurableSet {ξ : R4 | A * (1 + ‖ξ‖) ^ δ < t} := by
    have : Measurable fun ξ : R4 => A * (1 + ‖ξ‖) ^ δ := by fun_prop
    exact this measurableSet_Iio
  have hi : Integrable fun ξ : R4 => t / A * ((1 + ‖ξ‖) ^ 4 * ‖fourierL2 U.val ξ‖ ^ 2 / 2 +
      (1 + ‖ξ‖) ^ (-(4 + 2 * δ)) / 2) :=
    (((integrable_weight U).div_const 2).add ((tail_int hδ).div_const 2)).const_mul _
  have hpt : ∀ ξ ∈ {ξ : R4 | A * (1 + ‖ξ‖) ^ δ < t}, ‖fourierL2 U.val ξ‖ ≤
      t / A * ((1 + ‖ξ‖) ^ 4 * ‖fourierL2 U.val ξ‖ ^ 2 / 2 + (1 + ‖ξ‖) ^ (-(4 + 2 * δ)) / 2) := by
    intro ξ (hξ : A * (1 + ‖ξ‖) ^ δ < t)
    obtain ⟨p, hp⟩ : ∃ p, p = (1 + ‖ξ‖) ^ δ := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = 1 + ‖ξ‖ := ⟨_, rfl⟩
    have hw0 : 0 < w := by rw [hw]; exact hpos ξ
    have hp0 : 0 < p := by rw [hp]; exact Real.rpow_pos_of_pos (hpos ξ) _
    have e1 : (1 + ‖ξ‖) ^ (-(4 + 2 * δ)) = (w ^ 4 * p ^ 2)⁻¹ := by
      rw [Real.rpow_neg (hpos ξ).le, Real.rpow_add (hpos ξ), hp, ← hw, two_mul, Real.rpow_add hw0, sq]
      norm_num
    rw [← hp, mul_comm, ← lt_div_iff₀ hA] at hξ
    rw [e1, ← hw]
    obtain ⟨y, hy⟩ : ∃ y, y = ‖fourierL2 U.val ξ‖ := ⟨_, rfl⟩
    rw [← hy]
    have hy0 : 0 ≤ y := by rw [hy]; exact norm_nonneg _
    have h1 : y ≤ p * (w ^ 4 * y ^ 2 / 2 + (w ^ 4 * p ^ 2)⁻¹ / 2) := by
      have h2 := mul_nonneg (by positivity : 0 ≤ (w ^ 4 * p)⁻¹ / 2) (sq_nonneg (w ^ 4 * p * y - 1))
      have h3 : (w ^ 4 * p)⁻¹ / 2 * (w ^ 4 * p * y - 1) ^ 2 =
          p * (w ^ 4 * y ^ 2 / 2 + (w ^ 4 * p ^ 2)⁻¹ / 2) - y := by field_simp; ring
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hξ.le (by positivity))
  have hint : IntegrableOn (fourierL2 U.val : R4 → ℂ) {ξ | A * (1 + ‖ξ‖) ^ δ < t} :=
    hi.integrableOn.mono' (Lp.aestronglyMeasurable _).restrict ((ae_restrict_iff' hm).2
      (Eventually.of_forall hpt))
  refine ⟨hint, (setIntegral_mono_on hint.norm hi.integrableOn hm hpt).trans ?_⟩
  refine (setIntegral_le_integral hi (Eventually.of_forall fun ξ => by
    have := Real.rpow_pos_of_pos (hpos ξ) (-(4 + 2 * δ)); positivity)).trans ?_
  rw [integral_const_mul, integral_add ((integrable_weight U).div_const 2) ((tail_int hδ).div_const 2),
    integral_div, integral_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := weight_bound U
  linarith

/-- **`H²(ℝ⁴) ⊂ L^s` for every real `s > 2`**, uniformly on bounded sets. -/
theorem embed {s : ℝ} (hs : 2 < s) (B : ℝ) : ∃ C : ℝ, ∀ U : H2 4, M U ≤ B → D U ≤ B →
    (Integrable fun x => ‖U.val x‖ ^ s) ∧ T s U ≤ C := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 4 / (s - 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos (by norm_num) (by linarith)
  obtain ⟨W, hW⟩ : ∃ W, W = ∫ ξ : R4, (1 + ‖ξ‖) ^ (-(4 + 2 * δ)) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; exact integral_nonneg fun ξ => Real.rpow_nonneg (by positivity) _
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = (16 * |B| + W) / 2 + 1 := ⟨_, rfl⟩
  have hC₀0 : 0 < C₀ := by rw [hC₀]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * C₀ := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = s * (A ^ (s - 2) / (s - 2)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]; exact mul_nonneg (by linarith) (div_nonneg (Real.rpow_nonneg hA0.le _) (by linarith))
  refine ⟨4 * c * (16 * |B|), fun U hM hD => ?_⟩
  have hB := le_abs_self B
  have hMC : (8 * (M U + D U) + ∫ ξ : R4, (1 + ‖ξ‖) ^ (-(4 + 2 * δ))) / 2 ≤ C₀ := by
    rw [← hW, hC₀]; linarith
  have hprim : ∀ x : ℝ, 0 ≤ x → ∫ t in (0 : ℝ)..x, s * t ^ (s - 3) = s * (x ^ (s - 2) / (s - 2)) := by
    intro x _
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      show s - 3 + 1 = s - 2 by ring, Real.zero_rpow (by linarith), sub_zero]
  have hprim2 : ∀ x : ℝ, 0 ≤ x → ∫ t in (0 : ℝ)..x, t ^ 2 * (s * t ^ (s - 3)) = x ^ s := by
    intro x hx
    have h1 : ∫ t in (0 : ℝ)..x, t ^ 2 * (s * t ^ (s - 3)) = ∫ t in (0 : ℝ)..x, s * t ^ (s - 1) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hx] at ht
      have : t ^ (s - 1) = t ^ 2 * t ^ (s - 3) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht.1]; congr 1; push_cast; ring
      rw [this]; ring
    rw [h1, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      show s - 1 + 1 = s by ring, Real.zero_rpow (by linarith), sub_zero]
    field_simp
  have hi1 : ∀ x > 0, IntervalIntegrable (fun t : ℝ => s * t ^ (s - 3)) volume 0 x := fun x _ =>
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul s
  have hl := layer U.val (Λ := fun ξ : R4 => A * (1 + ‖ξ‖) ^ δ) (by fun_prop)
    (fun ξ => mul_nonneg hA0.le (Real.rpow_nonneg (by positivity) _)) (h := fun t => s * t ^ (s - 3))
    (fun t ht => mul_nonneg (by linarith) (Real.rpow_nonneg ht.le _)) hi1
    (fun x hx => (hi1 x hx).continuousOn_mul (by fun_prop)) (fun t ht _ => by
      obtain ⟨h1, h2⟩ := low_L1 U hδ0 hA0 ht hMC
      refine ⟨h1, h2.trans (le_of_eq ?_)⟩
      rw [hA]; field_simp)
  have h3 : ∫⁻ x, ENNReal.ofReal (‖U.val x‖ ^ s) ≤ ENNReal.ofReal (4 * c * (16 * |B|)) := by
    calc _ = ∫⁻ x, ENNReal.ofReal (∫ t in (0 : ℝ)..‖U.val x‖, t ^ 2 * (s * t ^ (s - 3))) := by
          refine lintegral_congr fun x => ?_
          rw [hprim2 _ (norm_nonneg _)]
      _ ≤ _ := hl
      _ = 4 * ∫⁻ ξ : R4, ENNReal.ofReal (c * ((1 + ‖ξ‖) ^ 4 * ‖fourierL2 U.val ξ‖ ^ 2)) := by
          congr 1
          refine lintegral_congr fun ξ => ?_
          have hp : 0 < 1 + ‖ξ‖ := by positivity
          rw [hprim _ (mul_nonneg hA0.le (Real.rpow_nonneg hp.le _)), ← ENNReal.ofReal_mul' (sq_nonneg _),
            Real.mul_rpow hA0.le (Real.rpow_nonneg hp.le _), ← Real.rpow_mul hp.le, hδ,
            div_mul_cancel₀ _ (by linarith : s - 2 ≠ 0), hc]
          congr 1
          have : (1 + ‖ξ‖) ^ (4 : ℝ) = (1 + ‖ξ‖) ^ (4 : ℕ) := by norm_cast
          rw [this]; ring
      _ = ENNReal.ofReal 4 * ENNReal.ofReal (c * ∫ ξ : R4, (1 + ‖ξ‖) ^ 4 * ‖fourierL2 U.val ξ‖ ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_weight U).const_mul _)
            (Eventually.of_forall fun ξ => by positivity), integral_const_mul, ENNReal.ofReal_ofNat]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : ∫ ξ : R4, (1 + ‖ξ‖) ^ 4 * ‖fourierL2 U.val ξ‖ ^ 2 ≤ 16 * |B| :=
            (weight_bound U).trans (by linarith)
          calc _ ≤ 4 * (c * (16 * |B|)) := by gcongr
            _ = _ := by ring
  have hmeas : AEStronglyMeasurable (fun x => ‖U.val x‖ ^ s) volume :=
    ((Lp.aestronglyMeasurable U.val).norm.aemeasurable.pow_const s).aestronglyMeasurable
  have hnn : ∀ x, 0 ≤ ‖U.val x‖ ^ s := fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hint : Integrable fun x => ‖U.val x‖ ^ s := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
    exact h3.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

theorem integrable_T {s : ℝ} (hs : 2 < s) (U : H2 4) : Integrable fun x => ‖U.val x‖ ^ s := by
  obtain ⟨C, hC⟩ := embed hs (max (M U) (D U))
  exact (hC U (le_max_left _ _) (le_max_right _ _)).1

theorem T_six (U : H2 4) : T 6 U = S U := by
  rw [T, S]; congr 1; funext x; exact_mod_cast Real.rpow_natCast _ 6

theorem six_all (U : H2 4) : Six U := by
  refine (integrable_T (by norm_num : (2 : ℝ) < 6) U).congr (Eventually.of_forall fun x => ?_)
  simp only; exact_mod_cast Real.rpow_natCast _ 6

/-- **Sharp inequality**: `∫|u|⁴ ≤ ∫|Δu|²` up to the threshold mass. -/
theorem Q_le_D {U : H2 4} (h : M U ≤ mc 4) : Q U ≤ D U := by
  by_contra hcon
  push_neg at hcon
  have h1 : ∀ᶠ lam in 𝓝 (0 : ℝ), D U - Q U + lam ^ 4 * S U < 0 := by
    have hc : Continuous fun lam : ℝ => D U - Q U + lam ^ 4 * S U := by fun_prop
    refine hc.continuousAt.eventually_lt_const ?_
    beta_reduce; rw [zero_pow four_ne_zero]; linarith
  have h2 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), D U - Q U + lam ^ 4 * S U < 0 ∧ 0 < lam :=
    (h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨lam, hl, hl0⟩ := h2.exists
  obtain ⟨V, v1, v2, v3, v4, v5⟩ := exists_scale U one_pos hl0
  have h3 := J_nonneg (v5 (six_all U)) (by rw [v1]; linarith)
  rw [J, v2, v3, v4] at h3
  have h4 : lam ^ 4 * (D U - Q U + lam ^ 4 * S U) < 0 := mul_neg_of_pos_of_neg (by positivity) hl
  linarith

/-- In amplitude form: `∫|u|⁴ ≤ (M(u) / m_c) ∫|Δu|²`. -/
theorem Q_le (U : H2 4) : mc 4 * Q U ≤ M U * D U := by
  have hm := mc_pos (d := 4) le_rfl
  rcases (M_nonneg U).eq_or_lt with h0 | h0
  · rw [(QS_zero_of_M h0.symm).1, ← h0]; simp
  obtain ⟨a, ha⟩ : ∃ a, a = √(mc 4 / M U) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = mc 4 / M U := by rw [ha, Real.sq_sqrt (by positivity)]
  obtain ⟨V, v1, v2, v3, v4, v5⟩ := exists_scale U ha0 one_pos
  have h1 := Q_le_D (U := V) (by rw [v1, ha2, div_mul_cancel₀ _ h0.ne'])
  rw [v2, v3, one_pow, mul_one, mul_one, show a ^ 4 = a ^ 2 * a ^ 2 by ring, mul_assoc] at h1
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [ha2, div_mul_eq_mul_div, div_le_iff₀ h0] at h2
  linarith

/-- **An optimizer exists.** -/
theorem exists_optimizer : ∃ U : H2 4, M U = mc 4 ∧ Q U = D U ∧ 0 < D U := by
  have hm := mc_pos (d := 4) le_rfl
  have hseq : ∀ n : ℕ, ∃ V : H2 4, M V = mc 4 * (1 + 1 / ((n : ℝ) + 1)) ∧ D V = 1 ∧ 1 ≤ Q V := fun n => by
    have h1 : mc 4 < mc 4 * (1 + 1 / ((n : ℝ) + 1)) := by
      have : 0 < mc 4 * (1 / ((n : ℝ) + 1)) := by positivity
      linarith
    obtain ⟨h0, V, h6, hM, hJ⟩ := (mem_bind_iff _).2 h1
    have hDV : 0 < D V := D_pos (by rw [hM]; exact h0)
    obtain ⟨lam, hl0, hl⟩ : ∃ lam : ℝ, 0 < lam ∧ lam ^ 4 = (D V)⁻¹ :=
      ⟨(D V)⁻¹ ^ ((4 : ℕ) : ℝ)⁻¹, Real.rpow_pos_of_pos (by positivity) _,
        Real.rpow_inv_natCast_pow (by positivity) (by norm_num)⟩
    obtain ⟨W, v1, v2, v3, v4, v5⟩ := exists_scale V one_pos hl0
    refine ⟨W, by rw [v1, hM]; ring, by rw [v2, hl]; field_simp, ?_⟩
    rw [v3, hl, one_pow, one_mul, inv_mul_eq_div, one_le_div hDV]
    rw [J] at hJ
    linarith [S_nonneg V]
  choose u uM uD uQ using hseq
  have hM2 : ∀ n, M (u n) ≤ 2 * mc 4 := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [uM n]; nlinarith
  obtain ⟨C, hC⟩ := embed (by norm_num : (2 : ℝ) < 6) (2 * mc 4 + 1)
  have hS : ∀ n, S (u n) ≤ C := fun n => by
    rw [← T_six]; exact (hC (u n) (by linarith [hM2 n]) (by rw [uD n]; linarith)).2
  have hCabs := le_abs_self C
  have hC0 := abs_nonneg C
  obtain ⟨U, h6, hM, hJ⟩ := compactness (γ := 0) (ℓ := 0) (B := 2 * mc 4 + 1 + |C|) (q₀ := 1) hm
    (fun V _ hV => by rw [J]; linarith [Q_le_D hV.le]) (by positivity) one_pos (fun n => six_all (u n))
    (fun n => by linarith [hM2 n]) (fun n => by rw [uD n]; linarith) (fun n => by linarith [hS n]) uQ
    (by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.const_add 1).const_mul (mc 4)
      rw [add_zero, mul_one] at h1
      exact h1.congr fun n => (uM n).symm)
    (e := fun _ => 0) tendsto_const_nhds (fun n => by rw [J, uD n]; linarith [uQ n])
  exact ⟨U, hM, by rw [J] at hJ; linarith, D_pos (by rw [hM]; exact hm)⟩

end ReyesMath.GC55
