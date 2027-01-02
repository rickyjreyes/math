import MathProofs.GC03Loss

/-!
# The Sobolev embedding `H^σ ⊂ L^{s+1}` for real `σ > 0`, including the critical exponent
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal NNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- Frequencies with `1 + |ξ| < ρ`. -/
def Sh (d : ℕ) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {ξ | 1 + ‖ξ‖ < ρ}

theorem Sh_sub (ρ : ℝ) : Sh d ρ ⊆ Metric.ball 0 ρ := fun ξ hξ => by
  rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt (by linarith) (show 1 + ‖ξ‖ < ρ from hξ)

theorem Sh_meas (ρ : ℝ) : MeasurableSet (Sh d ρ) :=
  measurableSet_lt (by fun_prop) measurable_const

theorem Sh_fin (ρ : ℝ) : volume (Sh d ρ) ≠ ⊤ := ne_top_of_le_ne_top (ball_fin ρ) (measure_mono (Sh_sub ρ))

theorem Sh_empty {ρ : ℝ} (h : ρ ≤ 1) : Sh d ρ = ∅ := by
  ext ξ
  simp only [Sh, mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
  linarith [norm_nonneg ξ]

/-- The Bessel weight. -/
def bw (p : ℝ) (ξ : Rd) : ℝ := ((1 + ‖ξ‖ ^ 2) ^ p)⁻¹

theorem continuous_wt (p : ℝ) : Continuous fun ξ : Rd => (1 + ‖ξ‖ ^ 2) ^ p :=
  (by fun_prop : Continuous fun ξ : Rd => 1 + ‖ξ‖ ^ 2).rpow_const fun ξ => Or.inl (by positivity)

theorem continuous_bw (p : ℝ) : Continuous (bw (d := d) p) := by
  unfold bw
  exact (continuous_wt p).inv₀ fun ξ => by positivity

theorem bw_pos (p : ℝ) (ξ : Rd) : 0 < bw p ξ := by unfold bw; positivity

theorem bw_le_one {p : ℝ} (hp : 0 ≤ p) (ξ : Rd) : bw p ξ ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_rpow (by nlinarith [sq_nonneg ‖ξ‖]) hp)

theorem bw_intOn {p : ℝ} (hp : 0 ≤ p) (ρ : ℝ) : IntegrableOn (bw (d := d) p) (Sh d ρ) := by
  refine (integrableOn_const (Sh_fin ρ) (C := (1 : ℝ)) (by simp)).mono'
    (continuous_bw p).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (bw_pos p ξ).le]; exact bw_le_one hp ξ

theorem vol_ball (ρ : ℝ) (hρ : 0 < ρ) :
    (volume (Metric.ball (0 : Rd) ρ)).toReal = ρ ^ d * (volume (Metric.ball (0 : Rd) 1)).toReal := by
  rw [Measure.addHaar_ball_of_pos volume 0 hρ, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

/-- The dyadic recursion. -/
theorem bw_step {p : ℝ} (hp : 0 ≤ p) (n : ℕ) : ∫ ξ in Sh d (2 ^ (n + 1)), bw p ξ ≤ (∫ ξ in Sh d (2 ^ n), bw p ξ) +
    2 ^ p * (((4 : ℝ) ^ n) ^ p)⁻¹ * (((2 : ℝ) ^ (n + 1)) ^ d *
      (volume (Metric.ball (0 : Rd) 1)).toReal) := by
  have hsub : Sh d (2 ^ n) ⊆ Sh d (2 ^ (n + 1)) := fun ξ (hξ : 1 + ‖ξ‖ < 2 ^ n) =>
    show 1 + ‖ξ‖ < 2 ^ (n + 1) by
      have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
      linarith
  have h1 := integral_diff (Sh_meas (d := d) (2 ^ n)) (bw_intOn hp (2 ^ (n + 1))) hsub
  have hfin : volume (Sh d (2 ^ (n + 1)) \ Sh d (2 ^ n)) < ⊤ :=
    (measure_mono diff_subset).trans_lt (Sh_fin _).lt_top
  have h2 : ‖∫ ξ in Sh d (2 ^ (n + 1)) \ Sh d (2 ^ n), bw p ξ‖ ≤ 2 ^ p * (((4 : ℝ) ^ n) ^ p)⁻¹ *
      volume.real (Sh d (2 ^ (n + 1)) \ Sh d (2 ^ n)) := by
    refine norm_setIntegral_le_of_norm_le_const hfin fun ξ hξ => ?_
    have h3 : (2 : ℝ) ^ n ≤ 1 + ‖ξ‖ := not_lt.1 hξ.2
    rw [Real.norm_of_nonneg (bw_pos p ξ).le, bw, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hp
    have h4 : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    have h5 : ((2 : ℝ) ^ n) ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    nlinarith [sq_nonneg (1 - ‖ξ‖)]
  have h6 : volume.real (Sh d (2 ^ (n + 1)) \ Sh d (2 ^ n)) ≤
      ((2 : ℝ) ^ (n + 1)) ^ d * (volume (Metric.ball (0 : Rd) 1)).toReal := by
    rw [← vol_ball _ (by positivity)]
    exact ENNReal.toReal_mono (ball_fin _) (measure_mono (diff_subset.trans (Sh_sub _)))
  have h7 := (le_abs_self _).trans (h2.trans (mul_le_mul_of_nonneg_left h6 (by positivity)))
  linarith

/-- The Bessel weight on `1 + |ξ| < ρ`, including the endpoint `d = 2p + 2α`. -/
theorem bw_bound {p : ℝ} (hp : 0 ≤ p) {α : ℝ} (hα : 0 < α) (hd : (d : ℝ) ≤ 2 * p + 2 * α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ, 1 ≤ ρ → ∫ ξ in Sh d ρ, bw p ξ ≤ C * ρ ^ (2 * α) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (2 : ℝ) ^ (2 * α) := ⟨_, rfl⟩
  have hθ1 : 1 < θ := by rw [hθ]; exact Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ p * 2 ^ d * (volume (Metric.ball (0 : Rd) 1)).toReal := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have h1 : (2 : ℝ) ^ d ≤ 4 ^ p * θ := by
    have e1 : (4 : ℝ) ^ p = (2 : ℝ) ^ (2 * p) := by
      rw [Real.rpow_mul (by norm_num)]; norm_num
    rw [hθ, e1, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd
  have h2 : ∀ n : ℕ, 2 ^ p * (((4 : ℝ) ^ n) ^ p)⁻¹ * (((2 : ℝ) ^ (n + 1)) ^ d *
      (volume (Metric.ball (0 : Rd) 1)).toReal) ≤ c * θ ^ n := fun n => by
    have h3 : ((2 : ℝ) ^ n) ^ d ≤ ((4 : ℝ) ^ n) ^ p * θ ^ n := by
      have e0 : ((4 : ℝ) ^ n) ^ p = ((4 : ℝ) ^ p) ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
      rw [e0, ← pow_mul, mul_comm n d, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1 n
    have e1 : 2 ^ p * (((4 : ℝ) ^ n) ^ p)⁻¹ * (((2 : ℝ) ^ (n + 1)) ^ d *
        (volume (Metric.ball (0 : Rd) 1)).toReal) = c * (((2 : ℝ) ^ n) ^ d * (((4 : ℝ) ^ n) ^ p)⁻¹) := by
      rw [hc, pow_succ, mul_pow]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have h4 : ∀ n : ℕ, ∫ ξ in Sh d (2 ^ n), bw p ξ ≤ c / (θ - 1) * θ ^ n := by
    intro n
    induction n with
    | zero =>
      rw [Sh_empty (by norm_num), setIntegral_empty]
      have : 0 < θ - 1 := by linarith
      positivity
    | succ n ih =>
      refine (bw_step hp n).trans ((add_le_add ih (h2 n)).trans (le_of_eq ?_))
      have : θ - 1 ≠ 0 := by linarith
      field_simp; ring
  have h5 : 0 ≤ c / (θ - 1) := div_nonneg hc0 (by linarith)
  refine ⟨c / (θ - 1) * θ, by positivity, fun ρ hρ => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hρ (show (1 : ℝ) < 2 by norm_num)
  have h6 : ∫ ξ in Sh d ρ, bw p ξ ≤ ∫ ξ in Sh d (2 ^ (n + 1)), bw p ξ :=
    setIntegral_mono_set (bw_intOn hp _) (Eventually.of_forall fun ξ => (bw_pos p ξ).le)
      (Eventually.of_forall fun ξ (hξ : 1 + ‖ξ‖ < ρ) => show 1 + ‖ξ‖ < 2 ^ (n + 1) from hξ.trans hn2)
  have h7 : θ ^ n ≤ ρ ^ (2 * α) := by
    have e1 : θ ^ n = ((2 : ℝ) ^ n) ^ (2 * α) := by
      rw [hθ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    rw [e1]
    exact Real.rpow_le_rpow (by positivity) hn1 (by linarith)
  refine h6.trans ((h4 _).trans ?_)
  rw [pow_succ]
  calc c / (θ - 1) * (θ ^ n * θ) = c / (θ - 1) * θ * θ ^ n := by ring
    _ ≤ _ := by gcongr

/-! ### `H^p` norms with integer order -/

theorem Hs_fin {p : ℕ} {M : ℝ} (hM : 0 ≤ M) {u : L2 d} (h : Hs p u ≤ ENNReal.ofReal M) :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ p * ‖fourierL2 u ξ‖ ^ 2) ∧
      ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ p * ‖fourierL2 u ξ‖ ^ 2 ≤ M := by
  have h0 : ∀ ξ : Rd, 0 ≤ (1 + ‖ξ‖ ^ 2) ^ p * ‖fourierL2 u ξ‖ ^ 2 := fun ξ => by positivity
  have h1 : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ p * ‖fourierL2 u ξ‖ ^ 2) ≤ ENNReal.ofReal M := by
    refine le_trans (le_of_eq (lintegral_congr fun ξ => ?_)) h
    rw [Real.rpow_natCast]
  have h2 : Integrable fun ξ => (1 + ‖ξ‖ ^ 2) ^ p * ‖fourierL2 u ξ‖ ^ 2 := by
    refine ⟨(by fun_prop : Continuous fun ξ : Rd => (1 + ‖ξ‖ ^ 2) ^ p).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).norm.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h2, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall h0)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 h1

theorem Hs_finr {p M : ℝ} (hM : 0 ≤ M) {u : L2 d} (h : Hs p u ≤ ENNReal.ofReal M) :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ p * ‖fourierL2 u ξ‖ ^ 2) ∧
      ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ p * ‖fourierL2 u ξ‖ ^ 2 ≤ M := by
  have h0 : ∀ ξ : Rd, 0 ≤ (1 + ‖ξ‖ ^ 2) ^ p * ‖fourierL2 u ξ‖ ^ 2 := fun ξ => by positivity
  have h1 : ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ p * ‖fourierL2 u ξ‖ ^ 2) ≤ ENNReal.ofReal M := h
  have h2 : Integrable fun ξ => (1 + ‖ξ‖ ^ 2) ^ p * ‖fourierL2 u ξ‖ ^ 2 := by
    refine ⟨(continuous_wt p).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h2, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall h0)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 h1

theorem low_sum {p : ℝ} (hp : 0 ≤ p) {α C : ℝ}
    (hC : ∀ ρ, 1 ≤ ρ → ∫ ξ in Sh d ρ, bw p ξ ≤ C * ρ ^ (2 * α)) {M : ℝ} (hM : 0 ≤ M) {u : L2 d}
    (h : Hs p u ≤ ENNReal.ofReal M) {ρ : ℝ} (hρ : 0 < ρ) (hC0 : 0 ≤ C) :
    ∫ ξ in Sh d ρ, ‖fourierL2 u ξ‖ ≤ (C + M) * ρ ^ α / 2 := by
  rcases le_or_gt ρ 1 with h1 | h1
  · rw [Sh_empty h1, setIntegral_empty]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ρ ^ α := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨i1, i2⟩ := Hs_finr hM h
  have e1 : ρ ^ (2 * α) = κ * κ := by rw [hκ, ← Real.rpow_add hρ, two_mul]
  have h2 : ∫ ξ in Sh d ρ, ‖fourierL2 u ξ‖ ≤ ∫ ξ in Sh d ρ,
      (κ⁻¹ / 2 * bw p ξ + κ / 2 * ((1 + ‖ξ‖ ^ 2) ^ p * ‖fourierL2 u ξ‖ ^ 2)) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun ξ => norm_nonneg _)
      (((bw_intOn hp ρ).const_mul _).add (i1.integrableOn.const_mul _)) (Eventually.of_forall fun ξ => ?_)
    simp only [Pi.add_apply]
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (1 + ‖ξ‖ ^ 2) ^ p := ⟨_, rfl⟩
    have hw0 : 0 < w := by rw [hw]; positivity
    rw [bw, ← hw]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ‖fourierL2 u ξ‖ := ⟨_, rfl⟩
    rw [← hy]
    have h3 : 0 ≤ κ⁻¹ * w⁻¹ / 2 * (1 - κ * w * y) ^ 2 := by positivity
    have h4 : κ⁻¹ * w⁻¹ / 2 * (1 - κ * w * y) ^ 2 = κ⁻¹ / 2 * w⁻¹ + κ / 2 * (w * y ^ 2) - y := by
      field_simp; ring
    linarith
  rw [integral_add ((bw_intOn hp ρ).const_mul _) (i1.integrableOn.const_mul _), integral_const_mul,
    integral_const_mul] at h2
  have h5 : ∫ ξ in Sh d ρ, (1 + ‖ξ‖ ^ 2) ^ p * ‖fourierL2 u ξ‖ ^ 2 ≤ M :=
    (setIntegral_le_integral i1 (Eventually.of_forall fun ξ => by simp only [Pi.zero_apply]; positivity)).trans i2
  have h6 := hC ρ h1.le
  rw [e1] at h6
  have h7 : κ⁻¹ / 2 * (C * (κ * κ)) = C * κ / 2 := by field_simp
  have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ κ⁻¹ / 2 by positivity)
  have h9 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ κ / 2 by positivity)
  rw [← hκ]
  linarith

/-- **Sobolev embedding** `H^p ⊂ L^{s+1}` for real `p > 0` and `(d - 2p)(s - 1) ≤ 4p`, with the endpoint. -/
theorem sobolev_real {p : ℝ} (hp0 : 0 < p) {s : ℝ} (hs : 1 < s) (h : ((d : ℝ) - 2 * p) * (s - 1) ≤ 4 * p)
    {M : ℝ} (hM : 0 ≤ M) : ∃ G : ℝ, 0 ≤ G ∧ ∀ u : L2 d, Hs p u ≤ ENNReal.ofReal M →
      Integrable (fun x => ‖u x‖ ^ (s + 1)) ∧ Pw (s + 1) u ≤ G := by
  have hs1 : 0 < s - 1 := by linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 2 * p / (s - 1) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hαs : α * (s - 1) = 2 * p := by rw [hα]; field_simp
  have hd : (d : ℝ) ≤ 2 * p + 2 * α := by
    have h1 : ((d : ℝ) - 2 * p) * (s - 1) ≤ 2 * α * (s - 1) := by nlinarith
    have := le_of_mul_le_mul_right h1 hs1
    linarith
  obtain ⟨C, hC0, hC⟩ := bw_bound hp0.le hα0 hd
  obtain ⟨K, hK⟩ : ∃ K, K = C + M + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = K ^ (s - 1) * 2 ^ p / (s - 1) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  refine ⟨(s + 1) * (4 * (c * M)), by positivity, fun u hu => ?_⟩
  have hsh : ∀ t > 0, {ξ : Rd | K * (1 + ‖ξ‖) ^ α < t} = Sh d ((t / K) ^ (1 / α)) := by
    intro t ht
    ext ξ
    have h0 : 0 ≤ 1 + ‖ξ‖ := by positivity
    have h1 : 0 < t / K := by positivity
    simp only [Sh, mem_setOf_eq]
    rw [← Real.rpow_lt_rpow_iff h0 (by positivity) hα0, ← Real.rpow_mul h1.le, one_div_mul_cancel hα0.ne',
      Real.rpow_one, lt_div_iff₀ hK0, mul_comm]
  have hm : Measurable fun ξ : Rd => K * (1 + ‖ξ‖) ^ α := by
    exact (continuous_const.mul ((by fun_prop : Continuous fun ξ : Rd => 1 + ‖ξ‖).rpow_const
      fun ξ => Or.inr hα0.le)).measurable
  have hsq : ∀ t : ℝ, 0 ≤ t → t ^ 2 * t ^ (s - 2) = t ^ s := by
    intro t ht
    rcases ht.eq_or_lt with h1 | h1
    · rw [← h1, Real.zero_rpow (by linarith : s ≠ 0)]; norm_num
    · rw [← Real.rpow_two, ← Real.rpow_add h1]; congr 1; ring
  have hii : ∀ t : ℝ, 0 ≤ t → ∫ x in (0 : ℝ)..t, x ^ 2 * x ^ (s - 2) = t ^ (s + 1) / (s + 1) := by
    intro t ht
    have h1 : ∫ x in (0 : ℝ)..t, x ^ 2 * x ^ (s - 2) = ∫ x in (0 : ℝ)..t, x ^ s := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le ht] at hx
      exact hsq x hx.1
    rw [h1, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
  have hL := layer u hm (fun ξ => by positivity) (h := fun t => t ^ (s - 2))
    (fun t ht => by positivity) (fun t _ => intervalIntegral.intervalIntegrable_rpow' (by linarith))
    (fun t ht => by
      refine (intervalIntegral.intervalIntegrable_rpow' (r := s) (by linarith)).congr ?_
      rw [uIoc_of_le (le_of_lt ht)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using (hsq x hx.1.le).symm)
    (fun t ht _ => by
      rw [hsh t ht]
      refine ⟨integrableOn_L2 _ (Sh_fin _), (low_sum hp0.le hC hM hu (by positivity) hC0).trans ?_⟩
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
      have h1 : (C + M) * (t / K) ≤ K * (t / K) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hK]; linarith
      rw [mul_div_cancel₀ _ hK0.ne'] at h1
      linarith)
  have e1 : ∀ x : Rd, ∫ t in (0 : ℝ)..‖u x‖, t ^ 2 * t ^ (s - 2) = ‖u x‖ ^ (s + 1) / (s + 1) :=
    fun x => hii _ (norm_nonneg _)
  have e2 : ∀ ξ : Rd, ENNReal.ofReal (∫ t in (0 : ℝ)..K * (1 + ‖ξ‖) ^ α, t ^ (s - 2)) *
      ENNReal.ofReal (‖fourierL2 u ξ‖ ^ 2) ≤
        ENNReal.ofReal c * ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ p * ‖fourierL2 u ξ‖ ^ 2) := by
    intro ξ
    have h0 : 0 ≤ 1 + ‖ξ‖ := by positivity
    rw [integral_rpow (Or.inl (by linarith)), show s - 2 + 1 = s - 1 by ring,
      Real.zero_rpow (by linarith), sub_zero, Real.mul_rpow hK0.le (by positivity),
      ← Real.rpow_mul h0, hαs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 + ‖ξ‖) ^ (2 * p) ≤ 2 ^ p * (1 + ‖ξ‖ ^ 2) ^ p := by
      rw [Real.rpow_mul h0, Real.rpow_two, ← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.rpow_le_rpow (sq_nonneg _) ?_ hp0.le
      nlinarith [sq_nonneg (1 - ‖ξ‖)]
    rw [hc]
    calc K ^ (s - 1) * (1 + ‖ξ‖) ^ (2 * p) / (s - 1) * ‖fourierL2 u ξ‖ ^ 2 ≤
          K ^ (s - 1) * (2 ^ p * (1 + ‖ξ‖ ^ 2) ^ p) / (s - 1) * ‖fourierL2 u ξ‖ ^ 2 := by gcongr
      _ = _ := by ring
  simp only [e1] at hL
  have h2 : ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ (s + 1) / (s + 1)) ≤ ENNReal.ofReal (4 * (c * M)) := by
    refine hL.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_mul hc0]
    gcongr
    refine (lintegral_mono e2).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact hu
  have h3 : ∀ x, 0 ≤ ‖u x‖ ^ (s + 1) / (s + 1) := fun x => by positivity
  have i1 : Integrable fun x => ‖u x‖ ^ (s + 1) / (s + 1) := by
    refine ⟨(((Lp.aestronglyMeasurable u).norm.aemeasurable.pow_const _).div_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h3)]
    exact h2.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall h3),
    ENNReal.ofReal_le_ofReal_iff (by positivity), integral_div, div_le_iff₀ (by linarith)] at h2
  refine ⟨(i1.mul_const (s + 1)).congr (Eventually.of_forall fun x => ?_), ?_⟩
  · simp only; rw [div_mul_cancel₀ _ (by linarith)]
  · rw [Pw]; linarith

/-- The embedding for integer orders. -/
theorem sobolev {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 1 < s) (h : ((d : ℝ) - 2 * p) * (s - 1) ≤ 4 * p)
    {M : ℝ} (hM : 0 ≤ M) : ∃ G : ℝ, 0 ≤ G ∧ ∀ u : L2 d, Hs p u ≤ ENNReal.ofReal M →
      Integrable (fun x => ‖u x‖ ^ (s + 1)) ∧ Pw (s + 1) u ≤ G :=
  sobolev_real (by exact_mod_cast hp) hs h hM

end ReyesMath.GC03
