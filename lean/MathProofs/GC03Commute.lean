import MathProofs.GC03Uniform
import MathProofs.GC03LocalPower

/-!
# The nonlinearity commutes with mollification, uniformly on bounded sets
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

theorem diff_int (f : L2 d) (z : Rd) : Integrable fun x => ‖f (x + z) - f x‖ ^ 2 := by
  refine (integrable_norm_sq_L2 (transL2 z f - f)).congr ?_
  filter_upwards [Lp.coeFn_sub (transL2 z f) f, coeFn_transL2 z f] with x a1 a2
  rw [a1, Pi.sub_apply, a2]

theorem aesm_shift (f : L2 d) (z : Rd) : AEStronglyMeasurable (fun x => f (x + z)) volume :=
  (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
    (measurePreserving_add_right volume z).quasiMeasurePreserving

/-- `L¹` difference quotients on balls. -/
theorem hom_L1_diff [NeZero d] {σ M : ℝ} (h1 : 1 ≤ σ) (hσ : 2 * σ < d) (R : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ f : L2 d, Hom σ M f → ∀ (t : ℝ) (z : Rd), 0 < t → ‖z‖ ≤ t →
      IntegrableOn (fun x => ‖f (x + z) - f x‖) (Metric.ball (0 : Rd) R) ∧
        ∫ x in Metric.ball (0 : Rd) R, ‖f (x + z) - f x‖ ≤ Λ * t := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨V, hV⟩ : ∃ V, V = volume.real (Metric.ball (0 : Rd) R) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ ENNReal.toReal_nonneg
  refine ⟨(V + |2 * V * ((lowc d 1 σ + M) / 2) ^ 2 + 2 * M|) / 2, by positivity, fun f hf t z ht hz => ?_⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 2 * V * ((lowc d 1 σ + M) / 2) ^ 2 + 2 * M := ⟨_, rfl⟩
  have h2 := diff_hom h1 hσ hf z (B := Metric.ball (0 : Rd) R) measure_ball_lt_top.ne
  rw [← hV, ← hΛ] at h2
  rw [← hΛ]
  have i2 := (diff_int f z).integrableOn (s := Metric.ball (0 : Rd) R)
  have hpt : ∀ x, ‖f (x + z) - f x‖ ≤ (t + ‖f (x + z) - f x‖ ^ 2 / t) / 2 := fun x => by
    have h3 : 0 ≤ (‖f (x + z) - f x‖ - t) ^ 2 / t := by positivity
    have h4 : (‖f (x + z) - f x‖ - t) ^ 2 / t = ‖f (x + z) - f x‖ ^ 2 / t - 2 * ‖f (x + z) - f x‖ + t := by
      field_simp; ring
    linarith
  have i3 : IntegrableOn (fun x => (t + ‖f (x + z) - f x‖ ^ 2 / t) / 2) (Metric.ball (0 : Rd) R) :=
    ((integrable_const t).add (i2.div_const t)).div_const 2
  have i1 : IntegrableOn (fun x => ‖f (x + z) - f x‖) (Metric.ball (0 : Rd) R) := by
    refine i3.mono' (((aesm_shift f z).sub (Lp.aestronglyMeasurable f)).norm.restrict)
      (Eventually.of_forall fun x => ?_)
    rw [norm_norm]; exact hpt x
  refine ⟨i1, (integral_mono i1 i3 hpt).trans ?_⟩
  have e1 : ∫ x in Metric.ball (0 : Rd) R, (t + ‖f (x + z) - f x‖ ^ 2 / t) =
      (∫ x in Metric.ball (0 : Rd) R, t) + ∫ x in Metric.ball (0 : Rd) R, ‖f (x + z) - f x‖ ^ 2 / t :=
    integral_add (integrable_const t) (i2.div_const t)
  rw [integral_div, e1, setIntegral_const, smul_eq_mul, integral_div, ← hV]
  have h5 : (∫ x in Metric.ball (0 : Rd) R, ‖f (x + z) - f x‖ ^ 2) / t ≤ |Λ| * t := by
    rw [div_le_iff₀ ht]
    have h6 : ‖z‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    calc _ ≤ ‖z‖ ^ 2 * Λ := h2
      _ ≤ ‖z‖ ^ 2 * |Λ| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ ≤ t ^ 2 * |Λ| := mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
      _ = _ := by ring
  linarith

/-- Integrals over translated balls. -/
theorem shift_ball {k : Rd → ℝ} (hk0 : ∀ x, 0 ≤ k x) {R : ℝ}
    (hk : IntegrableOn k (Metric.ball (0 : Rd) (R + 1))) {z : Rd} (hz : ‖z‖ ≤ 1) :
    IntegrableOn (fun x => k (x + z)) (Metric.ball (0 : Rd) R) ∧
      ∫ x in Metric.ball (0 : Rd) R, k (x + z) ≤ ∫ x in Metric.ball (0 : Rd) (R + 1), k x := by
  have hi := (locInt_indicator hk).comp_add_right z
  have e : ∀ x ∈ Metric.ball (0 : Rd) R, k (x + z) = (Metric.ball (0 : Rd) (R + 1)).indicator k (x + z) := by
    intro x hx
    rw [indicator_of_mem]
    rw [mem_ball_zero_iff] at hx ⊢
    exact (norm_add_le _ _).trans_lt (by linarith)
  refine ⟨hi.integrableOn.congr_fun (fun x hx => (e x hx).symm) measurableSet_ball, ?_⟩
  rw [setIntegral_congr_fun measurableSet_ball e]
  refine (setIntegral_le_integral hi (Eventually.of_forall fun x =>
    indicator_nonneg (fun x _ => hk0 x) _)).trans (le_of_eq ?_)
  have := integral_add_right_eq_self (μ := (volume : Measure Rd)) ((Metric.ball (0 : Rd) (R + 1)).indicator k) z
  rw [this, integral_indicator measurableSet_ball]

/-- The weighted modulus of continuity, integrated. -/
theorem Fnl_L1 [NeZero d] {γ r s q : ℝ} (hr : 1 < r) (hs : 1 < s) (hsq : s < q) {K R : ℝ} (hK : 0 ≤ K)
    {η : ℝ} (hη : 0 < η) : ∃ e : ℝ, 0 < e ∧ ∀ a b : Rd → ℂ,
      AEStronglyMeasurable a (volume.restrict (Metric.ball (0 : Rd) R)) →
      AEStronglyMeasurable b (volume.restrict (Metric.ball (0 : Rd) R)) →
      IntegrableOn (fun x => ‖a x‖ ^ q) (Metric.ball (0 : Rd) R) →
      IntegrableOn (fun x => ‖b x‖ ^ q) (Metric.ball (0 : Rd) R) →
      IntegrableOn (fun x => ‖a x - b x‖) (Metric.ball (0 : Rd) R) →
      ∫ x in Metric.ball (0 : Rd) R, ‖a x‖ ^ q ≤ K → ∫ x in Metric.ball (0 : Rd) R, ‖b x‖ ^ q ≤ K →
      ∫ x in Metric.ball (0 : Rd) R, ‖a x - b x‖ ≤ e →
      IntegrableOn (fun x => ‖Fnl 0 γ r s (a x) - Fnl 0 γ r s (b x)‖) (Metric.ball (0 : Rd) R) ∧
        ∫ x in Metric.ball (0 : Rd) R, ‖Fnl 0 γ r s (a x) - Fnl 0 γ r s (b x)‖ ≤ η := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨V, hV⟩ : ∃ V, V = volume.real (Metric.ball (0 : Rd) R) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ ENNReal.toReal_nonneg
  obtain ⟨C, hC0, hC⟩ := Fnl_mod γ hr hs hsq (show 0 < η / (2 * (V + 2 * K + 1)) by positivity)
  obtain ⟨η', hη'⟩ : ∃ η', η' = η / (2 * (V + 2 * K + 1)) := ⟨_, rfl⟩
  rw [← hη'] at hC
  have hη0 : 0 < η' := by rw [hη']; positivity
  refine ⟨η / (2 * (C + 1)), by positivity, fun a b ha hb ia ib iab hKa hKb hab => ?_⟩
  have i0 : IntegrableOn (fun x => 1 + ‖a x‖ ^ q + ‖b x‖ ^ q) (Metric.ball (0 : Rd) R) :=
    ((integrable_const 1).add ia).add ib
  have i1 : IntegrableOn (fun x => η' * (1 + ‖a x‖ ^ q + ‖b x‖ ^ q) + C * ‖a x - b x‖) (Metric.ball (0 : Rd) R) :=
    (i0.const_mul η').add (iab.const_mul C)
  have hF := continuous_Fnl (β := 0) (γ := γ) hr hs
  have i2 : IntegrableOn (fun x => ‖Fnl 0 γ r s (a x) - Fnl 0 γ r s (b x)‖) (Metric.ball (0 : Rd) R) := by
    refine i1.mono' ((hF.comp_aestronglyMeasurable ha).sub (hF.comp_aestronglyMeasurable hb)).norm
      (Eventually.of_forall fun x => ?_)
    rw [norm_norm]; exact hC _ _
  refine ⟨i2, (integral_mono i2 i1 fun x => hC _ _).trans ?_⟩
  have e1 : ∫ x in Metric.ball (0 : Rd) R, (η' * (1 + ‖a x‖ ^ q + ‖b x‖ ^ q) + C * ‖a x - b x‖) =
      η' * (V + (∫ x in Metric.ball (0 : Rd) R, ‖a x‖ ^ q) + ∫ x in Metric.ball (0 : Rd) R, ‖b x‖ ^ q) +
        C * ∫ x in Metric.ball (0 : Rd) R, ‖a x - b x‖ := by
    have k1 : IntegrableOn (fun x => 1 + ‖a x‖ ^ q) (Metric.ball (0 : Rd) R) := (integrable_const 1).add ia
    have k2 : IntegrableOn (fun _ => (1 : ℝ)) (Metric.ball (0 : Rd) R) := integrable_const 1
    rw [integral_add (i0.const_mul η') (iab.const_mul C), integral_const_mul, integral_const_mul,
      integral_add k1 ib, integral_add k2 ia, setIntegral_const, smul_eq_mul, mul_one, hV]
  rw [e1]
  have h1 : η' * (V + (∫ x in Metric.ball (0 : Rd) R, ‖a x‖ ^ q) +
      ∫ x in Metric.ball (0 : Rd) R, ‖b x‖ ^ q) ≤ η' * (V + 2 * K + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hη0.le
  have h2 : η' * (V + 2 * K + 1) = η / 2 := by rw [hη']; field_simp
  have h3 : C * ∫ x in Metric.ball (0 : Rd) R, ‖a x - b x‖ ≤ (C + 1) * (η / (2 * (C + 1))) :=
    mul_le_mul (by linarith) hab (integral_nonneg fun x => norm_nonneg _) (by linarith)
  have h4 : (C + 1) * (η / (2 * (C + 1))) = η / 2 := by field_simp
  linarith

set_option maxHeartbeats 800000 in
/-- **The commutator is uniformly small.** -/
theorem commutator_small [NeZero d] {k : ℕ} (hk : 1 ≤ k) (hkd : 2 * (k : ℝ) < d) {γ r s q : ℝ}
    (hr : 1 < r) (hs : 1 < s) (hsq : s < q) (hq2 : 2 < q) (hq : ((d : ℝ) - 2 * k) * (q - 2) ≤ 4 * k)
    {M : ℝ} (hM : 0 ≤ M) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f : L2 d, Hom (k : ℝ) M f →
      (IntegrableOn (fun x => ‖mo n f x - f x‖) (Metric.ball (0 : Rd) R) ∧
        ∫ x in Metric.ball (0 : Rd) R, ‖mo n f x - f x‖ ≤ η) ∧
      (IntegrableOn (fun x => ‖mo n (fun y => Fnl 0 γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖)
          (Metric.ball (0 : Rd) R) ∧
        ∫ x in Metric.ball (0 : Rd) R, ‖mo n (fun y => Fnl 0 γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖ ≤ η) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : 1 ≤ q := by linarith
  obtain ⟨K, hK0, hK⟩ := hom_local_power hk hkd hq2 hq hM (R + 1)
  obtain ⟨Λ, hΛ0, hΛ⟩ := hom_L1_diff (d := d) (M := M) hk1 hkd R
  obtain ⟨e, he0, he⟩ := Fnl_L1 (d := d) (γ := γ) (R := R) hr hs hsq hK0 (half_pos hη)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < min η e / (Λ + 1) by positivity)
  refine ⟨N, fun n hn f hf => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have htm : Λ * t ≤ min η e := by
    have h1 : t ≤ 1 / ((N : ℝ) + 1) := by
      rw [ht]; exact one_div_le_one_div_of_le (by positivity) (by have : (N : ℝ) ≤ n := by exact_mod_cast hn
                                                                  linarith)
    have h2 := (h1.trans hN.le)
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  obtain ⟨p1, p2⟩ := hK f hf
  have hsub : Metric.ball (0 : Rd) R ⊆ Metric.ball (0 : Rd) (R + 1) := Metric.ball_subset_ball (by linarith)
  have hpow0 : ∀ x, 0 ≤ ‖f x‖ ^ q := fun x => by positivity
  have hfm := Lp.aestronglyMeasurable f
  -- the mollification error of `f`
  obtain ⟨m1, m2⟩ := mo_err n (g := f) (R := R) (E := Λ * t)
    ((locInt_L2 f).integrableOn_isCompact (isCompact_closedBall 0 (R + 1)) |>.mono_set Metric.ball_subset_closedBall)
    (fun z hz => (hΛ f hf t z ht0 (ht ▸ hz)).2)
  -- the mollification error of the nonlinearity
  have hloc : IntegrableOn (fun x => ‖f x‖ ^ s) (Metric.ball (0 : Rd) (R + 1)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) (R + 1))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    refine ((integrable_const (1 : ℝ)).add p1).mono' ((Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable
      hfm.norm).restrict (Eventually.of_forall fun x => ?_)
    have hx := norm_nonneg (f x)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
    rcases le_total ‖f x‖ 1 with h | h
    · have := Real.rpow_le_one hx h (by linarith : 0 ≤ s)
      linarith [hpow0 x]
    · have := Real.rpow_le_rpow_of_exponent_le h hsq.le
      linarith
  obtain ⟨n1, n2⟩ := mo_err n (g := fun y => Fnl 0 γ r s (f y)) (R := R) (E := η / 2)
    (by
      have hF := continuous_Fnl (β := 0) (γ := γ) hr hs
      refine (hloc.const_mul |γ|).mono' (hF.comp_aestronglyMeasurable hfm.restrict) (Eventually.of_forall fun x => ?_)
      rw [Fnl, zero_mul, sub_zero, norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (by positivity), mul_assoc, pow_pred_mul hs (norm_nonneg _)])
    (fun z hz => by
      rw [← ht] at hz
      obtain ⟨a1, a2⟩ := shift_ball hpow0 p1 (hz.trans ht1)
      obtain ⟨b1, b2⟩ := hΛ f hf t z ht0 hz
      exact (he (fun x => f (x + z)) f (aesm_shift f z).restrict hfm.restrict a1 (p1.mono_set hsub) b1
        (a2.trans p2) ((setIntegral_mono_set p1 (Eventually.of_forall hpow0) hsub.eventuallyLE).trans p2)
        (b2.trans (htm.trans (min_le_right _ _)))).2)
  -- the nonlinearity of the mollification
  obtain ⟨c1, c2⟩ := mo_rpow_int n hq1 p1
  have hvm : AEStronglyMeasurable (mo n f) (volume.restrict (Metric.ball (0 : Rd) R)) :=
    (mo_smooth n (locInt_L2 f)).continuous.aestronglyMeasurable
  have m1' : IntegrableOn (fun x => ‖f x - mo n f x‖) (Metric.ball (0 : Rd) R) :=
    m1.norm.congr (Eventually.of_forall fun x => norm_sub_rev _ _)
  have m2' : ∫ x in Metric.ball (0 : Rd) R, ‖f x - mo n f x‖ ≤ Λ * t := by
    refine le_trans (le_of_eq ?_) m2
    exact integral_congr_ae (Eventually.of_forall fun x => norm_sub_rev _ _)
  obtain ⟨g1, g2⟩ := he f (mo n f) hfm.restrict hvm (p1.mono_set hsub) c1 m1'
    ((setIntegral_mono_set p1 (Eventually.of_forall hpow0) hsub.eventuallyLE).trans p2)
    (c2.trans p2) (m2'.trans (htm.trans (min_le_right _ _)))
  refine ⟨⟨m1.norm, m2.trans (htm.trans (min_le_left _ _))⟩, ?_⟩
  have hpt : ∀ x, ‖mo n (fun y => Fnl 0 γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖ ≤
      ‖mo n (fun y => Fnl 0 γ r s (f y)) x - Fnl 0 γ r s (f x)‖ + ‖Fnl 0 γ r s (f x) - Fnl 0 γ r s (mo n f x)‖ :=
    fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hFloc : LocallyIntegrable (fun y => Fnl 0 γ r s (f y)) volume := by
    refine locInt_of_balls fun R' => ?_
    obtain ⟨K', -, hK'⟩ := hom_local_power hk hkd hq2 hq hM R'
    obtain ⟨p1', -⟩ := hK' f hf
    have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) R')) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hF := continuous_Fnl (β := 0) (γ := γ) hr hs
    refine (((integrable_const (1 : ℝ)).add p1').const_mul |γ|).mono' (hF.comp_aestronglyMeasurable hfm.restrict)
      (Eventually.of_forall fun x => ?_)
    rw [Fnl, zero_mul, sub_zero, norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity), mul_assoc, pow_pred_mul hs (norm_nonneg _), Pi.add_apply]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
    rcases le_total ‖f x‖ 1 with h | h
    · have := Real.rpow_le_one (norm_nonneg (f x)) h (by linarith : 0 ≤ s)
      linarith [hpow0 x]
    · have := Real.rpow_le_rpow_of_exponent_le h hsq.le
      linarith
  have i3 := n1.norm.add g1
  have i4 : IntegrableOn (fun x => ‖mo n (fun y => Fnl 0 γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖)
      (Metric.ball (0 : Rd) R) := by
    refine i3.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((mo_smooth n hFloc).continuous.sub ((continuous_Fnl hr hs).comp
        (mo_smooth n (locInt_L2 f)).continuous)).norm.aestronglyMeasurable
    · rw [norm_norm]; exact hpt x
  refine ⟨i4, (integral_mono i4 i3 hpt).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add n1.norm g1]
  linarith

end ReyesMath.GC03
