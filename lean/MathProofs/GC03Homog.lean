import MathProofs.GC03Sharp

/-!
# Local consequences of a homogeneous Sobolev bound

For `1 ≤ σ` and `2σ < d`, a bound on `∫ |ξ|^{2σ} |f̂|²` controls the difference quotients of `f` in
`L²` of sets of finite measure, and the pairing of `(-Δ)^p f` with a test function when
`2p - 1 ≤ σ`.  Nothing is assumed on the size of `f` in `L²`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The homogeneous seminorm of `f` is at most `M`. -/
structure Hom (σ M : ℝ) (f : L2 d) : Prop where
  int : Integrable fun ξ => freq ξ ^ (2 * σ) * ‖fourierL2 f ξ‖ ^ 2
  le : ∫ ξ, freq ξ ^ (2 * σ) * ‖fourierL2 f ξ‖ ^ 2 ≤ M

theorem Hom.nonneg {σ M : ℝ} {f : L2 d} (h : Hom σ M f) : 0 ≤ M :=
  (integral_nonneg fun ξ => mul_nonneg (Real.rpow_nonneg (freq_nonneg ξ) _) (sq_nonneg _)).trans h.le

/-- Powers of the frequency are integrable near zero. -/
theorem low_int_rpow [NeZero d] {b : ℝ} (hb : -(d : ℝ) < b) :
    Integrable fun ξ : Rd => if freq ξ ≤ 1 then freq ξ ^ b else 0 := by
  have hpi := Real.pi_pos
  have hdim : Module.finrank ℝ Rd = d := finrank_euclideanSpace_fin
  have hd1 : 1 ≤ d := NeZero.one_le
  have : Nontrivial Rd := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ); rw [hdim]; omega
  have h := integral_fun_norm_addHaar (E := Rd) volume
    (fun y : ℝ => if 2 * Real.pi * y ≤ 1 then (2 * Real.pi * y) ^ b else 0)
  rw [hdim] at h
  refine Integrable.of_integral_ne_zero (f := fun ξ : Rd => if freq ξ ≤ 1 then freq ξ ^ b else 0) ?_
  have e : ∫ ξ : Rd, (if freq ξ ≤ 1 then freq ξ ^ b else 0) =
    ∫ ξ : Rd, (if 2 * Real.pi * ‖ξ‖ ≤ 1 then (2 * Real.pi * ‖ξ‖) ^ b else 0) := rfl
  rw [e, h]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • (if 2 * Real.pi * y ≤ 1 then (2 * Real.pi * y) ^ b else 0) =
      ∫ y in (0 : ℝ)..(2 * Real.pi)⁻¹, (2 * Real.pi) ^ b * y ^ ((d : ℝ) - 1 + b) := by
    rw [intervalIntegral.integral_of_le (by positivity), ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [indicator]
    by_cases hy : 0 < y
    · by_cases hy2 : 2 * Real.pi * y ≤ 1
      · have h3 : y ≤ (2 * Real.pi)⁻¹ := by
          rw [← one_div, le_div_iff₀ (by positivity)]; linarith
        rw [if_pos (mem_Ioi.2 hy), if_pos (mem_Ioc.2 ⟨hy, h3⟩), if_pos hy2, smul_eq_mul,
          Real.mul_rpow (by positivity) hy.le, Real.rpow_add hy, ← Real.rpow_natCast y (d - 1),
          Nat.cast_sub hd1, Nat.cast_one]
        ring
      · have h3 : ¬ y ≤ (2 * Real.pi)⁻¹ := by
          rw [← one_div, le_div_iff₀ (by positivity)]; linarith
        rw [if_pos (mem_Ioi.2 hy), if_neg (fun h => h3 (mem_Ioc.1 h).2), if_neg hy2, smul_zero]
    · rw [if_neg (fun h => hy (mem_Ioi.1 h)), if_neg (fun h => hy (mem_Ioc.1 h).1)]
  have h4 : (-1 : ℝ) < (d : ℝ) - 1 + b := by linarith
  rw [h2, intervalIntegral.integral_const_mul, integral_rpow (Or.inl h4),
    Real.zero_rpow (by linarith), sub_zero]
  have h5 : 0 < (d : ℝ) - 1 + b + 1 := by linarith
  have h6 : 0 < volume.real (Metric.ball (0 : Rd) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have h7 : 0 < (d : ℝ) := by exact_mod_cast hd1
  rw [nsmul_eq_mul, smul_eq_mul]
  positivity

/-- The constant `½ ∫_{|ξ|≤1} |ξ|^{2k-2σ}`. -/
def lowc (d : ℕ) (k σ : ℝ) : ℝ :=
  ∫ ξ : EuclideanSpace ℝ (Fin d), if freq ξ ≤ 1 then freq ξ ^ (2 * k - 2 * σ) else 0

theorem lowc_nonneg (k σ : ℝ) : 0 ≤ lowc d k σ := integral_nonneg fun ξ => by
  simp only [Pi.zero_apply]
  split_ifs
  · exact Real.rpow_nonneg (freq_nonneg ξ) _
  · exact le_rfl

theorem ae_freq_pos [NeZero d] : ∀ᵐ ξ : Rd, 0 < freq ξ := by
  have hdim : Module.finrank ℝ Rd = d := finrank_euclideanSpace_fin
  have : Nontrivial Rd := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ); rw [hdim]; exact NeZero.pos d
  have h : ∀ᵐ ξ : Rd, ξ ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [h] with ξ hξ
  have := norm_pos_iff.2 hξ
  unfold freq; positivity

/-- Low frequencies: `∫_{|ξ|≤1} |ξ|^k |f̂|` is controlled. -/
theorem low_part [NeZero d] {σ M k : ℝ} (hk : 2 * σ - 2 * k < d) {f : L2 d} (hf : Hom σ M f) :
    Integrable (fun ξ => if freq ξ ≤ 1 then freq ξ ^ k * ‖fourierL2 f ξ‖ else 0) ∧
      ∫ ξ, (if freq ξ ≤ 1 then freq ξ ^ k * ‖fourierL2 f ξ‖ else 0) ≤ (lowc d k σ + M) / 2 := by
  have i1 := low_int_rpow (d := d) (b := 2 * k - 2 * σ) (by linarith)
  have hb : ∀ᵐ ξ : Rd, (if freq ξ ≤ 1 then freq ξ ^ k * ‖fourierL2 f ξ‖ else 0) ≤
      ((if freq ξ ≤ 1 then freq ξ ^ (2 * k - 2 * σ) else 0) +
        freq ξ ^ (2 * σ) * ‖fourierL2 f ξ‖ ^ 2) / 2 := by
    filter_upwards [ae_freq_pos] with ξ hξ
    have h1 := Real.rpow_pos_of_pos hξ
    split_ifs
    · have e1 : freq ξ ^ (2 * k - 2 * σ) = (freq ξ ^ (k - σ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hξ.le]; congr 1; push_cast; ring
      have e2 : freq ξ ^ (2 * σ) = (freq ξ ^ σ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hξ.le]; congr 1; push_cast; ring
      have e3 : freq ξ ^ k = freq ξ ^ (k - σ) * freq ξ ^ σ := by
        rw [← Real.rpow_add hξ, sub_add_cancel]
      rw [e1, e2, e3]
      nlinarith [sq_nonneg (freq ξ ^ (k - σ) - freq ξ ^ σ * ‖fourierL2 f ξ‖)]
    · have := h1 (2 * σ); positivity
  have hm : AEStronglyMeasurable (fun ξ => if freq ξ ≤ 1 then freq ξ ^ k * ‖fourierL2 f ξ‖ else 0)
      volume := by
    have hs : MeasurableSet {ξ : Rd | freq ξ ≤ 1} := (isClosed_le continuous_freq continuous_const).measurableSet
    have := ((continuous_freq.measurable.pow_const k).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (fourierL2 f)).norm).indicator (μ := (volume : Measure Rd)) hs
    refine this.congr (Eventually.of_forall fun ξ => ?_)
    simp only [indicator, mem_setOf_eq, Pi.mul_apply]
  have hi := (i1.add hf.int).div_const 2
  have hint : Integrable (fun ξ => if freq ξ ≤ 1 then freq ξ ^ k * ‖fourierL2 f ξ‖ else 0) := by
    refine hi.mono' hm ?_
    filter_upwards [hb] with ξ hξ
    rw [Real.norm_of_nonneg]
    · exact hξ
    · split_ifs
      · exact mul_nonneg (Real.rpow_nonneg (freq_nonneg ξ) _) (norm_nonneg _)
      · exact le_rfl
  refine ⟨hint, (integral_mono_ae hint hi hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_div, integral_add i1 hf.int]
  have := hf.le
  unfold lowc; linarith

/-- The pairing of `(-Δ)^p f` with a test function, for `2p-1 ≤ σ`. -/
theorem form_hom [NeZero d] {p : ℕ} {σ M : ℝ} (h1 : 2 * (p : ℝ) - 1 ≤ σ) (hσ : 2 * σ < d) {f : L2 d}
    (hf : Hom σ M f) (G : SchwartzMap Rd ℂ) :
    Integrable (fun ξ => freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS G ξ‖)) ∧
      ∫ ξ, freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS G ξ‖) ≤
        (∫ x, ‖G x‖) * ((lowc d (2 * p) σ + M) / 2) +
          (M + ∫ ξ, freq ξ ^ 2 * ‖fS G ξ‖ ^ 2) / 2 := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  obtain ⟨i1, b1⟩ := low_part (d := d) (k := 2 * p) (by linarith) hf
  have hG : ∀ ξ, ‖fS G ξ‖ ≤ ∫ x, ‖G x‖ := fun ξ => by
    rw [coe_fS]; exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have i2 : Integrable fun ξ : Rd => freq ξ ^ 2 * ‖fS G ξ‖ ^ 2 := by
    have := (Hs_int 1 G)
    refine ((this.const_mul ((2 * Real.pi) ^ 2))).mono' ?_ ?_
    · exact (continuous_freq.pow 2).aestronglyMeasurable.mul ((fS G).continuous.norm.pow 2).aestronglyMeasurable
    · rw [fourierL2_toL2]
      filter_upwards [coeFn_toL2 (fS G)] with ξ hξ
      rw [hξ, Real.norm_of_nonneg (by positivity), Real.rpow_one, freq]
      nlinarith [sq_nonneg (2 * Real.pi * ‖fS G ξ‖)]
  have i3 : Integrable fun ξ : Rd => (freq ξ ^ (2 * σ) * ‖fourierL2 f ξ‖ ^ 2 +
      freq ξ ^ 2 * ‖fS G ξ‖ ^ 2) / 2 := (hf.int.add i2).div_const 2
  have hi := (i1.const_mul (∫ x, ‖G x‖)).add i3
  have hb : ∀ ξ : Rd, freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS G ξ‖) ≤
      (∫ x, ‖G x‖) * (if freq ξ ≤ 1 then freq ξ ^ (2 * (p : ℝ)) * ‖fourierL2 f ξ‖ else 0) +
        (freq ξ ^ (2 * σ) * ‖fourierL2 f ξ‖ ^ 2 + freq ξ ^ 2 * ‖fS G ξ‖ ^ 2) / 2 := by
    intro ξ
    have h0 := freq_nonneg ξ
    have e0 : freq ξ ^ (2 * p) = freq ξ ^ (2 * (p : ℝ)) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    have h3 := Real.rpow_nonneg h0 (2 * σ)
    split_ifs with h
    · rw [e0]
      have h2 := Real.rpow_nonneg h0 (2 * (p : ℝ))
      have h4 := mul_le_mul_of_nonneg_left (hG ξ) (mul_nonneg h2 (norm_nonneg (fourierL2 f ξ)))
      have h5 : 0 ≤ (freq ξ ^ (2 * σ) * ‖fourierL2 f ξ‖ ^ 2 + freq ξ ^ 2 * ‖fS G ξ‖ ^ 2) / 2 := by
        positivity
      nlinarith
    · rw [mul_zero, zero_add]
      have h5 : 1 ≤ freq ξ := (not_le.1 h).le
      have h6 : freq ξ ^ (2 * p) ≤ freq ξ ^ σ * freq ξ := by
        rw [e0]
        calc freq ξ ^ (2 * (p : ℝ)) ≤ freq ξ ^ (σ + 1) :=
              Real.rpow_le_rpow_of_exponent_le h5 (by linarith)
          _ = _ := by rw [Real.rpow_add (by linarith), Real.rpow_one]
      have e2 : freq ξ ^ (2 * σ) = (freq ξ ^ σ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; congr 1; push_cast; ring
      rw [e2]
      have h7 := mul_le_mul_of_nonneg_right h6 (mul_nonneg (norm_nonneg (fourierL2 f ξ)) (norm_nonneg (fS G ξ)))
      nlinarith [sq_nonneg (freq ξ ^ σ * ‖fourierL2 f ξ‖ - freq ξ * ‖fS G ξ‖)]
  have hint : Integrable fun ξ => freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS G ξ‖) := by
    refine hi.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (continuous_freq.pow _).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).norm.mul (fS G).continuous.norm.aestronglyMeasurable)
    · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (freq_nonneg ξ) _) (by positivity))]
      exact hb ξ
  refine ⟨hint, (integral_mono hint hi hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (i1.const_mul _) i3, integral_const_mul, integral_div, integral_add hf.int i2]
  have h9 : 0 ≤ ∫ x, ‖G x‖ := integral_nonneg fun x => norm_nonneg (G x)
  have h8 := mul_le_mul_of_nonneg_left b1 h9
  have := hf.le
  linarith

/-- The pairing of `(-Δ)^p f` with a test function, for every `σ ≥ 0`. -/
theorem form_hom0 [NeZero d] {p : ℕ} {σ M : ℝ} (h1 : 0 ≤ σ) (hσ : 2 * σ < d) {f : L2 d}
    (hf : Hom σ M f) (G : SchwartzMap Rd ℂ) :
    Integrable (fun ξ => freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS G ξ‖)) ∧
      ∫ ξ, freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS G ξ‖) ≤
        (∫ x, ‖G x‖) * ((lowc d (2 * p) σ + M) / 2) +
          (M + ∫ ξ, (freq ξ ^ (2 * p)) ^ 2 * ‖fS G ξ‖ ^ 2) / 2 := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  obtain ⟨i1, b1⟩ := low_part (d := d) (k := 2 * p) (by linarith) hf
  have hG : ∀ ξ, ‖fS G ξ‖ ≤ ∫ x, ‖G x‖ := fun ξ => by
    rw [coe_fS]; exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have i2 : Integrable fun ξ : Rd => (freq ξ ^ (2 * p)) ^ 2 * ‖fS G ξ‖ ^ 2 := by
    have := (Hs_int ((2 * p : ℕ) : ℝ) G)
    refine ((this.const_mul (((2 * Real.pi) ^ (2 * p)) ^ 2))).mono' ?_ ?_
    · exact ((continuous_freq.pow _).pow 2).aestronglyMeasurable.mul
        ((fS G).continuous.norm.pow 2).aestronglyMeasurable
    · rw [fourierL2_toL2]
      filter_upwards [coeFn_toL2 (fS G)] with ξ hξ
      rw [hξ, Real.norm_of_nonneg (by positivity), Real.rpow_natCast, freq, mul_pow, mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
      rw [← pow_mul, mul_comm (2 * p) 2, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) _
  have i3 : Integrable fun ξ : Rd => (freq ξ ^ (2 * σ) * ‖fourierL2 f ξ‖ ^ 2 +
      (freq ξ ^ (2 * p)) ^ 2 * ‖fS G ξ‖ ^ 2) / 2 := (hf.int.add i2).div_const 2
  have hi := (i1.const_mul (∫ x, ‖G x‖)).add i3
  have hb : ∀ ξ : Rd, freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS G ξ‖) ≤
      (∫ x, ‖G x‖) * (if freq ξ ≤ 1 then freq ξ ^ (2 * (p : ℝ)) * ‖fourierL2 f ξ‖ else 0) +
        (freq ξ ^ (2 * σ) * ‖fourierL2 f ξ‖ ^ 2 + (freq ξ ^ (2 * p)) ^ 2 * ‖fS G ξ‖ ^ 2) / 2 := by
    intro ξ
    have h0 := freq_nonneg ξ
    have e0 : freq ξ ^ (2 * p) = freq ξ ^ (2 * (p : ℝ)) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    have h3 := Real.rpow_nonneg h0 (2 * σ)
    have h2 : 0 ≤ freq ξ ^ (2 * p) := pow_nonneg h0 _
    split_ifs with h
    · rw [← e0]
      have h4 := mul_le_mul_of_nonneg_left (hG ξ) (mul_nonneg h2 (norm_nonneg (fourierL2 f ξ)))
      have h5 : 0 ≤ (freq ξ ^ (2 * σ) * ‖fourierL2 f ξ‖ ^ 2 + (freq ξ ^ (2 * p)) ^ 2 * ‖fS G ξ‖ ^ 2) / 2 := by
        positivity
      nlinarith
    · rw [mul_zero, zero_add]
      have h5 : 1 ≤ freq ξ := (not_le.1 h).le
      have h6 : 1 ≤ freq ξ ^ σ := Real.one_le_rpow h5 h1
      have e2 : freq ξ ^ (2 * σ) = (freq ξ ^ σ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; congr 1; push_cast; ring
      rw [e2]
      have h7 : freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS G ξ‖) ≤
          (freq ξ ^ σ * ‖fourierL2 f ξ‖) * (freq ξ ^ (2 * p) * ‖fS G ξ‖) := by
        have := mul_le_mul_of_nonneg_right h6 (mul_nonneg h2 (mul_nonneg (norm_nonneg (fourierL2 f ξ))
          (norm_nonneg (fS G ξ))))
        nlinarith
      nlinarith [sq_nonneg (freq ξ ^ σ * ‖fourierL2 f ξ‖ - freq ξ ^ (2 * p) * ‖fS G ξ‖)]
  have hint : Integrable fun ξ => freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS G ξ‖) := by
    refine hi.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (continuous_freq.pow _).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).norm.mul (fS G).continuous.norm.aestronglyMeasurable)
    · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (freq_nonneg ξ) _) (by positivity))]
      exact hb ξ
  refine ⟨hint, (integral_mono hint hi hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (i1.const_mul _) i3, integral_const_mul, integral_div, integral_add hf.int i2]
  have h9 : 0 ≤ ∫ x, ‖G x‖ := integral_nonneg fun x => norm_nonneg (G x)
  have h8 := mul_le_mul_of_nonneg_left b1 h9
  have := hf.le
  linarith

/-! ### Difference quotients -/

theorem norm_cexp_sub_one_le (x : ℝ) : ‖Complex.exp ((x : ℂ) * I) - 1‖ ≤ |x| := by
  have h : ‖Complex.exp ((x : ℂ) * I) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    nlinarith [Real.sin_sq_add_cos_sq x, Real.one_sub_sq_div_two_le_cos (x := x)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h

theorem norm_phase_sub_one (y ξ : Rd) : ‖phase y ξ - 1‖ ≤ ‖y‖ * freq ξ := by
  rw [phase, Real.fourierChar_apply]
  refine (norm_cexp_sub_one_le _).trans ?_
  have h1 := abs_real_inner_le_norm y ξ
  have hpi := Real.pi_pos
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), freq]
  nlinarith

theorem fourier_diff (y : Rd) (f : L2 d) : (fourierL2 (transL2 y f - f) : Rd → ℂ) =ᵐ[volume]
    fun ξ => (phase y ξ - 1) * fourierL2 f ξ := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (fourierL2 (transL2 y f)) (fourierL2 f), fourier_trans y f] with ξ h1 h2
  rw [h1, Pi.sub_apply, h2]; ring

/-- Difference quotients on sets of finite measure. -/
theorem diff_hom [NeZero d] {σ M : ℝ} (h1 : 1 ≤ σ) (hσ : 2 * σ < d) {f : L2 d} (hf : Hom σ M f)
    (y : Rd) {B : Set Rd} (hB : volume B ≠ ⊤) :
    ∫ x in B, ‖f (x + y) - f x‖ ^ 2 ≤
      ‖y‖ ^ 2 * (2 * volume.real B * ((lowc d 1 σ + M) / 2) ^ 2 + 2 * M) := by
  obtain ⟨D, hD⟩ : ∃ D, D = transL2 y f - f := ⟨_, rfl⟩
  have hS : MeasurableSet {ξ : Rd | freq ξ ≤ 1} :=
    (isClosed_le continuous_freq continuous_const).measurableSet
  have hDh := fourier_diff y f
  rw [← hD] at hDh
  obtain ⟨i1, b1⟩ := low_part (d := d) (k := 1) (by linarith) hf
  have hmaj : ∀ᵐ ξ : Rd, {ξ : Rd | freq ξ ≤ 1}.indicator (fun ξ => ‖fourierL2 D ξ‖) ξ ≤
      ‖y‖ * (if freq ξ ≤ 1 then freq ξ ^ (1 : ℝ) * ‖fourierL2 f ξ‖ else 0) := by
    filter_upwards [hDh] with ξ hξ
    simp only [indicator, mem_setOf_eq]
    split_ifs
    · rw [hξ, norm_mul, Real.rpow_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_phase_sub_one y ξ) (norm_nonneg _)
    · rw [mul_zero]
  have hm : AEStronglyMeasurable ({ξ : Rd | freq ξ ≤ 1}.indicator fun ξ => ‖fourierL2 D ξ‖) volume :=
    (Lp.aestronglyMeasurable (fourierL2 D)).norm.indicator hS
  have hint : Integrable ({ξ : Rd | freq ξ ≤ 1}.indicator fun ξ => ‖fourierL2 D ξ‖) := by
    refine (i1.const_mul ‖y‖).mono' hm ?_
    filter_upwards [hmaj] with ξ hξ
    rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _)]
    exact hξ
  have hon : IntegrableOn (fourierL2 D : Rd → ℂ) {ξ : Rd | freq ξ ≤ 1} := by
    have := (integrable_indicator_iff hS).1 hint
    exact (integrable_norm_iff (Lp.aestronglyMeasurable _).restrict).1 this
  have hlow : ∀ᵐ x : Rd, ‖cutF hS D x‖ ≤ ‖y‖ * ((lowc d 1 σ + M) / 2) := by
    filter_upwards [ae_cutF_le hS D hon] with x hx
    refine hx.trans ?_
    rw [← integral_indicator hS]
    refine (integral_mono_ae hint (i1.const_mul ‖y‖) hmaj).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left b1 (norm_nonneg _)
  have hhigh : ‖D - cutF hS D‖ ^ 2 ≤ ‖y‖ ^ 2 * M := by
    rw [norm_sub_cutF_sq, ← integral_indicator hS.compl]
    refine (integral_mono_ae ((integrable_norm_sq_L2 (fourierL2 D)).indicator hS.compl)
      (hf.int.const_mul (‖y‖ ^ 2)) ?_).trans ?_
    · filter_upwards [hDh] with ξ hξ
      simp only [indicator, mem_compl_iff, mem_setOf_eq, not_le]
      have h0 := freq_nonneg ξ
      have h3 := Real.rpow_nonneg h0 (2 * σ)
      split_ifs with h
      · rw [hξ, norm_mul, mul_pow, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_phase_sub_one y ξ) 2).trans ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
      · positivity
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hf.le (sq_nonneg _)
  have hae : ∀ᵐ x : Rd, ‖f (x + y) - f x‖ ^ 2 ≤
      2 * (‖y‖ * ((lowc d 1 σ + M) / 2)) ^ 2 + 2 * ‖(D - cutF hS D) x‖ ^ 2 := by
    have e1 : (D : Rd → ℂ) =ᵐ[volume] fun x => f (x + y) - f x := by
      rw [hD]
      filter_upwards [Lp.coeFn_sub (transL2 y f) f, coeFn_transL2 y f] with x a1 a2
      rw [a1, Pi.sub_apply, a2]
    filter_upwards [e1, hlow, Lp.coeFn_sub D (cutF hS D)] with x a1 a2 a3
    rw [← a1, a3, Pi.sub_apply]
    have h4 : ‖D x‖ ≤ ‖cutF hS D x‖ + ‖D x - cutF hS D x‖ := by
      simpa using norm_add_le (cutF hS D x) (D x - cutF hS D x)
    have h5 := pow_le_pow_left₀ (norm_nonneg _) a2 2
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    nlinarith [sq_nonneg (‖cutF hS D x‖ - ‖D x - cutF hS D x‖)]
  have hfi : Integrable fun x => ‖f (x + y) - f x‖ ^ 2 := by
    have : Integrable fun x => ‖D x‖ ^ 2 := integrable_norm_sq_L2 D
    refine this.congr ?_
    rw [hD]
    filter_upwards [Lp.coeFn_sub (transL2 y f) f, coeFn_transL2 y f] with x a1 a2
    rw [a1, Pi.sub_apply, a2]
  have hfin : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have i5 := integrable_norm_sq_L2 (D - cutF hS D)
  have i6 : Integrable (fun _ : Rd => 2 * (‖y‖ * ((lowc d 1 σ + M) / 2)) ^ 2) (volume.restrict B) :=
    integrable_const _
  refine (integral_mono_ae hfi.integrableOn (i6.add (i5.const_mul 2).integrableOn)
    (ae_restrict_of_ae hae)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i6 (i5.const_mul 2).integrableOn, setIntegral_const, smul_eq_mul, integral_const_mul]
  have h7 : ∫ x in B, ‖(D - cutF hS D) x‖ ^ 2 ≤ ‖y‖ ^ 2 * M := by
    refine (setIntegral_le_integral i5 (Eventually.of_forall fun x => sq_nonneg _)).trans ?_
    rw [← SpectralConc.norm_sq_L2]; exact hhigh
  nlinarith

/-- Bounded difference quotients control one derivative. -/
theorem freq_sq_of_diff {G : SchwartzMap Rd ℂ} {K : ℝ}
    (h : ∀ y : Rd, ‖y‖ ≤ 1 → ‖transL2 y (toL2 G) - toL2 G‖ ^ 2 ≤ K * ‖y‖ ^ 2) :
    ∫ ξ, freq ξ ^ 2 * ‖fS G ξ‖ ^ 2 ≤ d * K := by
  have hG : (fourierL2 (toL2 G) : Rd → ℂ) =ᵐ[volume] fS G := by
    rw [fourierL2_toL2]; exact coeFn_toL2 _
  have hcoord : ∀ i : Fin d, Integrable (fun ξ : Rd => (2 * Real.pi * ξ i) ^ 2 * ‖fS G ξ‖ ^ 2) ∧
      ∫ ξ : Rd, (2 * Real.pi * ξ i) ^ 2 * ‖fS G ξ‖ ^ 2 ≤ K := by
    intro i
    obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, τ = fun n : ℕ => 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have hτ0 : ∀ n, 0 < τ n := fun n => by rw [hτ]; positivity
    have hτ1 : ∀ n, τ n ≤ 1 := fun n => by
      rw [hτ]; simp only
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hτl : Tendsto τ atTop (𝓝 0) := hτ ▸ tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨y, hy⟩ : ∃ y : ℕ → Rd, y = fun n => EuclideanSpace.single i (τ n) := ⟨_, rfl⟩
    have hyn : ∀ n, ‖y n‖ = τ n := fun n => by
      rw [hy, EuclideanSpace.norm_single, Real.norm_of_nonneg (hτ0 n).le]
    have hyi : ∀ n (ξ : Rd), inner ℝ (y n) ξ = τ n * ξ i := fun n ξ => by
      rw [hy, EuclideanSpace.inner_single_left]; simp
    have key : ∀ n, ∫ ξ, ‖phase (y n) ξ - 1‖ ^ 2 * ‖fS G ξ‖ ^ 2 / τ n ^ 2 ≤ K := by
      intro n
      have h1 := h (y n) (by rw [hyn]; exact hτ1 n)
      rw [← fourierL2.norm_map, SpectralConc.norm_sq_L2, hyn] at h1
      have e : (fun ξ => ‖fourierL2 (transL2 (y n) (toL2 G) - toL2 G) ξ‖ ^ 2) =ᵐ[volume]
          fun ξ => ‖phase (y n) ξ - 1‖ ^ 2 * ‖fS G ξ‖ ^ 2 := by
        filter_upwards [fourier_diff (y n) (toL2 G), hG] with ξ a1 a2
        rw [a1, a2, norm_mul, mul_pow]
      rw [integral_congr_ae e] at h1
      rw [integral_div, div_le_iff₀ (by have := hτ0 n; positivity)]
      exact h1
    have hint : ∀ n, Integrable fun ξ => ‖phase (y n) ξ - 1‖ ^ 2 * ‖fS G ξ‖ ^ 2 / τ n ^ 2 := by
      intro n
      refine ((integrable_norm_sq_L2 (fourierL2 (transL2 (y n) (toL2 G) - toL2 G))).congr ?_).div_const _
      filter_upwards [fourier_diff (y n) (toL2 G), hG] with ξ a1 a2
      rw [a1, a2, norm_mul, mul_pow]
    refine fatou_real hint (fun n ξ => by positivity) (Eventually.of_forall fun ξ => ?_)
      (Eventually.of_forall key) tendsto_const_nhds
    have h2 : Tendsto (fun n => ‖phase (y n) ξ - 1‖ / τ n) atTop (𝓝 |2 * Real.pi * ξ i|) := by
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp (((2 * Real.pi * ξ i : ℝ) : ℂ) * I * (t : ℂ)))
          (((2 * Real.pi * ξ i : ℝ) : ℂ) * I) 0 := by
        have h4 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * ξ i : ℝ) : ℂ) * I * (t : ℂ))
            (((2 * Real.pi * ξ i : ℝ) : ℂ) * I) 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
            (((2 * Real.pi * ξ i : ℝ) : ℂ) * I)
        have h5 := h4.cexp
        simpa using h5
      have h4 := h3.tendsto_slope_zero
      have h5 : Tendsto τ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
        ⟨hτl, Eventually.of_forall fun n => (hτ0 n).ne'⟩
      have h6 := (h4.comp h5).norm
      have h7 : ‖(((2 * Real.pi * ξ i : ℝ) : ℂ) * I)‖ = |2 * Real.pi * ξ i| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [h7] at h6
      refine h6.congr fun n => ?_
      simp only [Function.comp_apply, zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hτ0 n).le, phase, Real.fourierChar_apply, hyi,
        div_eq_inv_mul]
      congr 3
      push_cast; ring_nf
    have h3 := (h2.pow 2).mul_const (‖fS G ξ‖ ^ 2)
    rw [sq_abs] at h3
    refine h3.congr fun n => ?_
    rw [div_pow]; ring
  have e : (fun ξ : Rd => freq ξ ^ 2 * ‖fS G ξ‖ ^ 2) =
      fun ξ : Rd => ∑ i, (2 * Real.pi * ξ i) ^ 2 * ‖fS G ξ‖ ^ 2 := by
    funext ξ
    rw [← Finset.sum_mul]
    congr 1
    simp only [mul_pow]
    rw [← Finset.mul_sum, freq, mul_pow, mul_pow, EuclideanSpace.norm_sq_eq]
    simp
  rw [e, integral_finset_sum _ fun i _ => (hcoord i).1]
  refine (Finset.sum_le_sum fun i _ => (hcoord i).2).trans (le_of_eq ?_)
  simp

end ReyesMath.GC03
