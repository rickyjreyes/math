import MathProofs.GC03Limit

/-!
# Limits of the truncated quantities along weakly convergent sequences
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal NNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

theorem qN_expand (p N : ℕ) (f g : L2 d) :
    qN p N f = qN p N g + 2 * (inner ℂ (f - g) (AN p N g)).re + qN p N (f - g) := by
  have h1 : ∀ u : L2 d, qN p N u = (inner ℂ u (AN p N u)).re := fun u => by
    rw [inner_AN_self, Complex.ofReal_re]
  have h2 : (inner ℂ g (AN p N (f - g))).re = (inner ℂ (f - g) (AN p N g)).re := by
    rw [inner_AN_symm, Complex.conj_re]
  have e : f = g + (f - g) := by abel
  rw [h1 f, h1 g, h1 (f - g)]
  conv_lhs => rw [e]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re,
    Complex.add_re, h2]
  ring

theorem qN_mono (p : ℕ) {M N : ℕ} (h : M ≤ N) (u : L2 d) : qN p M u ≤ qN p N u :=
  integral_mono (qN_int p M u) (qN_int p N u) fun ξ =>
    mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.2 h)) (sq_nonneg _)

theorem qN_le_Kin {p : ℕ} {u : L2 d}
    (hu : Integrable fun ξ => freq ξ ^ (2 * p) * ‖fourierL2 u ξ‖ ^ 2) (N : ℕ) : qN p N u ≤ Kin p u :=
  integral_mono (qN_int p N u) hu fun ξ => mul_le_mul_of_nonneg_right (msy_le _ _ _) (sq_nonneg _)

theorem msy_tendsto (p : ℕ) (ξ : Rd) : Tendsto (fun M : ℕ => msy p M ξ) atTop (𝓝 (freq ξ ^ (2 * p))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (freq ξ ^ (2 * p))]
    with M hM
  rw [msy, min_eq_left hM]

/-- Weak lower semicontinuity of the kinetic energy. -/
theorem kin_lim {p : ℕ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {V : ℕ → L2 d} {v : L2 d}
    (hw : ∀ z, Tendsto (fun n => inner ℂ z (V n)) atTop (𝓝 (inner ℂ z v))) {c : ℕ → ℝ} {c₀ : ℝ}
    (hc : ∀ᶠ n in atTop, qN p (k n) (V n) ≤ c n) (hc' : Tendsto c atTop (𝓝 c₀)) :
    Integrable (fun ξ => freq ξ ^ (2 * p) * ‖fourierL2 v ξ‖ ^ 2) ∧ Kin p v ≤ c₀ := by
  have h1 : ∀ M : ℕ, qN p M v ≤ c₀ := by
    intro M
    have h2 : Tendsto (fun n => qN p M v + 2 * (inner ℂ (V n - v) (AN p M v)).re) atTop
        (𝓝 (qN p M v + 2 * 0)) := by
      have h3 := hw (AN p M v)
      have h4 : Tendsto (fun n => (inner ℂ (V n - v) (AN p M v)).re) atTop (𝓝 0) := by
        have h5 := (Complex.continuous_re.tendsto _).comp (h3.sub_const (inner ℂ (AN p M v) v))
        rw [sub_self, Complex.zero_re] at h5
        refine h5.congr fun n => ?_
        rw [Function.comp_apply, ← inner_sub_right]
        exact inner_re_symm (𝕜 := ℂ) _ _
      exact (h4.const_mul 2).const_add _
    rw [mul_zero, add_zero] at h2
    refine le_of_tendsto_of_tendsto h2 hc' ?_
    filter_upwards [hc, hk.eventually_ge_atTop M] with n h3 h4
    have h5 := qN_expand p M (V n) v
    have h6 := qN_nonneg p M (V n - v)
    have h7 := qN_mono p h4 (V n)
    linarith
  exact fatou_real (F := fun (M : ℕ) ξ => msy p M ξ * ‖fourierL2 v ξ‖ ^ 2) (fun M => qN_int p M v)
    (fun M ξ => mul_nonneg (msy_nonneg _ _ _) (sq_nonneg _))
    (Eventually.of_forall fun ξ => (msy_tendsto p ξ).mul_const _)
    (Eventually.of_forall h1) tendsto_const_nhds

/-- Extraction of an almost everywhere convergent subsequence. -/
theorem extract_ae {p : ℕ} (hp : 1 ≤ p) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {V : ℕ → L2 d} {v : L2 d}
    (hw : ∀ z, Tendsto (fun n => inner ℂ z (V n)) atTop (𝓝 (inner ℂ z v))) {B : ℝ}
    (hM : ∀ n, ‖V n‖ ^ 2 ≤ B) (hq : ∀ n, qN p (k n) (V n) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂(volume : Measure Rd), Tendsto (fun n => V (φ n) x) atTop (𝓝 (v x)) := by
  obtain ⟨h1, h2⟩ := kin_lim hk hw (c := fun _ => B) (Eventually.of_forall hq) tendsto_const_nhds
  have hB : 0 ≤ B := (sq_nonneg _).trans (hM 0)
  have h3 : ∀ n, ‖V n - v‖ ^ 2 ≤ 2 * B + 2 * ‖v‖ ^ 2 := fun n => by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (V n) v) 2
    nlinarith [sq_nonneg (‖V n‖ - ‖v‖), hM n]
  have h4 : ∀ n, qN p (k n) (V n - v) ≤ 2 * B + 2 * B := fun n =>
    (qN_sub_le p (k n) (V n) v).trans (by linarith [hq n, (qN_le_Kin h1 (k n)).trans h2])
  obtain ⟨φ, hφ, h5⟩ := ae_subseq' hp hk (V := fun n => V n - v)
    (B := max (2 * B + 2 * ‖v‖ ^ 2) (2 * B + 2 * B)) (fun n => (h3 n).trans (le_max_left _ _))
    (fun n => (h4 n).trans (le_max_right _ _)) fun z => by
      have := (hw z).sub_const (inner ℂ z v)
      rw [sub_self] at this
      exact this.congr fun n => (inner_sub_right _ _ _).symm
  refine ⟨φ, hφ, ?_⟩
  have h6 : ∀ᵐ x ∂(volume : Measure Rd), ∀ n, (V (φ n) - v : L2 d) x = V (φ n) x - v x := by
    rw [ae_all_iff]; exact fun n => Lp.coeFn_sub _ _
  filter_upwards [h5, h6] with x h7 h8
  have h9 := h7.add_const (v x)
  rw [zero_add] at h9
  refine h9.congr fun n => ?_
  rw [h8, sub_add_cancel]

/-- Fatou for the top power. -/
theorem pow_lim {a : ℝ} (ha : 0 < a) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {V : ℕ → L2 d} {v : L2 d}
    (hae : ∀ᵐ x ∂(volume : Measure Rd), Tendsto (fun n => V n x) atTop (𝓝 (v x))) {B : ℝ}
    (hP : ∀ n, Ph a (k n) (V n) ≤ B) :
    Integrable (fun x => ‖v x‖ ^ (2 * a + 2)) ∧ Pw (2 * a + 2) v ≤ 2 * (a + 1) * B := by
  obtain ⟨h1, h2⟩ := fatou_real (F := fun n x => th a (k n) (‖V n x‖ ^ 2))
    (f := fun x => ‖v x‖ ^ (2 * a + 2) / (2 * (a + 1))) (fun n => Ph_int ha (k n) (V n))
    (fun n x => th_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (by filter_upwards [hae] with x hx using tendsto_th ha hk hx) (c := fun _ => B)
    (Eventually.of_forall hP) tendsto_const_nhds
  have h3 : 0 < 2 * (a + 1) := by linarith
  refine ⟨(h1.mul_const (2 * (a + 1))).congr (Eventually.of_forall fun x => ?_), ?_⟩
  · simp only; rw [div_mul_cancel₀ _ h3.ne']
  · rw [integral_div, div_le_iff₀ h3] at h2
    rw [Pw]; linarith

/-! ### The linear term -/

set_option maxHeartbeats 800000 in
theorem form_lim_aux {p : ℕ} {η : L2 d} (hη : Integrable fun ξ => freq ξ ^ (2 * p) * ‖fourierL2 η ξ‖ ^ 2)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) : ∃ ζ : L2 d, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u : L2 d, qN p N u ≤ B →
      ‖inner ℂ η (AN p N u) - inner ℂ ζ u‖ ≤ ε := by
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ⁻¹ * B ≤ ε / 2 := by
    refine ⟨2 * (B + 1) / ε, by positivity, ?_⟩
    rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨n, hn1, hni, hn⟩ := tail_small hη (fun ξ => mul_nonneg
    (pow_nonneg (freq_nonneg ξ) _) (sq_nonneg _)) continuous_freq.aestronglyMeasurable
    (show 0 < ε / (2 * κ) by positivity)
  obtain ⟨m, hm⟩ : ∃ m : Rd → ℂ, m = fun ξ =>
    if (n : ℝ) < freq ξ then 0 else ((freq ξ ^ (2 * p) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hmm : AEStronglyMeasurable m volume := by
    rw [hm]
    exact (Measurable.ite (measurableSet_lt measurable_const continuous_freq.measurable)
      measurable_const (Complex.continuous_ofReal.comp
        (continuous_freq.pow _)).measurable).aestronglyMeasurable
  have hmb : ∀ ξ, ‖m ξ‖ ≤ (n : ℝ) ^ (2 * p) := by
    intro ξ
    rw [hm]; simp only
    split_ifs with h
    · rw [norm_zero]; positivity
    · rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (freq_nonneg _) _)]
      exact pow_le_pow_left₀ (freq_nonneg _) (not_lt.1 h) _
  have hmr : ∀ ξ, conj (m ξ) = m ξ := by
    intro ξ; rw [hm]; simp only
    split_ifs
    · simp
    · exact Complex.conj_ofReal _
  refine ⟨fourierL2.symm (mulL2 m hmm hmb (fourierL2 η)), n ^ (2 * p), fun N hN u hu => ?_⟩
  have hN' : (n : ℝ) ^ (2 * p) ≤ N := by exact_mod_cast hN
  have e0 : inner ℂ (fourierL2.symm (mulL2 m hmm hmb (fourierL2 η))) u =
      inner ℂ (mulL2 m hmm hmb (fourierL2 η)) (fourierL2 u) := by
    rw [← fourierL2.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  have h1 : inner ℂ (fourierL2.symm (mulL2 m hmm hmb (fourierL2 η))) u =
      ∫ ξ, m ξ * (fourierL2 u ξ * conj (fourierL2 η ξ)) := by
    rw [e0, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulL2 hmm hmb (fourierL2 η)] with ξ hξ
    rw [hξ, RCLike.inner_apply, map_mul, hmr]; ring
  have hmi : Integrable fun ξ => m ξ * (fourierL2 u ξ * conj (fourierL2 η ξ)) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (mulL2 m hmm hmb (fourierL2 η)) (fourierL2 u)).congr ?_
    filter_upwards [coeFn_mulL2 hmm hmb (fourierL2 η)] with ξ hξ
    rw [hξ, RCLike.inner_apply, map_mul, hmr]; ring
  have hai : Integrable fun ξ => ((msy p N ξ : ℝ) : ℂ) * (fourierL2 u ξ * conj (fourierL2 η ξ)) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (fourierL2 η) (fourierL2 (AN p N u))).congr ?_
    filter_upwards [fourier_AN p N u] with ξ hξ
    rw [hξ, RCLike.inner_apply]; ring
  have hb : ∀ ξ, ‖((msy p N ξ : ℝ) : ℂ) * (fourierL2 u ξ * conj (fourierL2 η ξ)) -
      m ξ * (fourierL2 u ξ * conj (fourierL2 η ξ))‖ ≤
      κ⁻¹ * (msy p N ξ * ‖fourierL2 u ξ‖ ^ 2) +
        κ * (if (n : ℝ) < freq ξ then freq ξ ^ (2 * p) * ‖fourierL2 η ξ‖ ^ 2 else 0) := by
    intro ξ
    have h0 := msy_nonneg p N ξ
    have h00 := msy_le p N ξ
    rw [hm]; simp only
    split_ifs with h
    · rw [zero_mul, sub_zero, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg h0]
      have h2 : ‖fourierL2 u ξ‖ * ‖fourierL2 η ξ‖ ≤
          κ⁻¹ * ‖fourierL2 u ξ‖ ^ 2 + κ * ‖fourierL2 η ξ‖ ^ 2 := by
        have h3 : 0 ≤ κ⁻¹ * (κ * ‖fourierL2 η ξ‖ - ‖fourierL2 u ξ‖) ^ 2 := by positivity
        have h4 : κ⁻¹ * (κ * ‖fourierL2 η ξ‖ - ‖fourierL2 u ξ‖) ^ 2 =
            κ * ‖fourierL2 η ξ‖ ^ 2 + κ⁻¹ * ‖fourierL2 u ξ‖ ^ 2 -
              2 * (‖fourierL2 u ξ‖ * ‖fourierL2 η ξ‖) := by field_simp; ring
        nlinarith [mul_nonneg (norm_nonneg (fourierL2 u ξ)) (norm_nonneg (fourierL2 η ξ))]
      calc _ ≤ msy p N ξ * (κ⁻¹ * ‖fourierL2 u ξ‖ ^ 2 + κ * ‖fourierL2 η ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 h0
        _ = κ⁻¹ * (msy p N ξ * ‖fourierL2 u ξ‖ ^ 2) + κ * (msy p N ξ * ‖fourierL2 η ξ‖ ^ 2) := by ring
        _ ≤ _ := by gcongr
    · have h1 : msy p N ξ = freq ξ ^ (2 * p) :=
        min_eq_left ((pow_le_pow_left₀ (freq_nonneg _) (not_lt.1 h) _).trans hN')
      rw [h1, sub_self, norm_zero, mul_zero, add_zero]
      have := freq_nonneg ξ
      positivity
  rw [h1, inner_AN, ← integral_sub hai hmi]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hai.sub hmi).norm
    (((qN_int p N u).const_mul κ⁻¹).add (hni.const_mul κ)) hb).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add ((qN_int p N u).const_mul κ⁻¹) (hni.const_mul κ), integral_const_mul,
    integral_const_mul]
  have h5 : κ * (ε / (2 * κ)) = ε / 2 := by field_simp
  have h6 := mul_le_mul_of_nonneg_left hn hκ0.le
  have h7 := mul_le_mul_of_nonneg_left hu (inv_nonneg.2 hκ0.le)
  rw [qN] at h7
  linarith

theorem form_trunc {p : ℕ} {s : ℝ} {v η : L2 d} (hv : InX p s v) (hη : InX p s η) :
    Tendsto (fun M : ℕ => inner ℂ η (AN p M v)) atTop (𝓝 (form p v η)) := by
  simp only [inner_AN]
  refine tendsto_integral_of_dominated_convergence
    (fun ξ => freq ξ ^ (2 * p) * ‖fourierL2 v ξ‖ ^ 2 + freq ξ ^ (2 * p) * ‖fourierL2 η ξ‖ ^ 2)
    (fun M => (meas_msy p M).mul ((Lp.aestronglyMeasurable _).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))))
    (hv.kin.add hη.kin) (fun M => Eventually.of_forall fun ξ => ?_) (Eventually.of_forall fun ξ => ?_)
  · rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg
      (msy_nonneg _ _ _)]
    show _ ≤ freq ξ ^ (2 * p) * ‖fourierL2 v ξ‖ ^ 2 + freq ξ ^ (2 * p) * ‖fourierL2 η ξ‖ ^ 2
    rw [← mul_add]
    have h1 : ‖fourierL2 v ξ‖ * ‖fourierL2 η ξ‖ ≤ ‖fourierL2 v ξ‖ ^ 2 + ‖fourierL2 η ξ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖fourierL2 v ξ‖ - ‖fourierL2 η ξ‖), sq_nonneg ‖fourierL2 v ξ‖,
        sq_nonneg ‖fourierL2 η ξ‖]
    exact mul_le_mul (msy_le _ _ _) h1 (by positivity) (pow_nonneg (freq_nonneg _) _)
  · exact (((Complex.continuous_ofReal.tendsto _).comp (msy_tendsto p ξ))).mul_const _

theorem form_lim {p : ℕ} {s : ℝ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {V : ℕ → L2 d} {v η : L2 d}
    (hw : ∀ z, Tendsto (fun n => inner ℂ z (V n)) atTop (𝓝 (inner ℂ z v))) {B : ℝ}
    (hq : ∀ n, qN p (k n) (V n) ≤ B) (hv : InX p s v) (hη : InX p s η) :
    Tendsto (fun n => inner ℂ η (AN p (k n) (V n))) atTop (𝓝 (form p v η)) := by
  have hB : 0 ≤ B := (qN_nonneg _ _ _).trans (hq 0)
  have hKB : Kin p v ≤ B := (kin_lim hk hw (c := fun _ => B) (Eventually.of_forall hq)
    tendsto_const_nhds).2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ζ, N₀, h1⟩ := form_lim_aux hη.kin hB (show 0 < ε / 4 by positivity)
  have h2 : ‖form p v η - inner ℂ ζ v‖ ≤ ε / 4 := by
    refine le_of_tendsto ((form_trunc hv hη).sub_const (inner ℂ ζ v)).norm ?_
    filter_upwards [eventually_ge_atTop N₀] with M hM
    exact h1 M hM v ((qN_le_Kin hv.kin M).trans hKB)
  filter_upwards [hk.eventually_ge_atTop N₀, Metric.tendsto_nhds.1 (hw ζ) (ε / 4) (by positivity)]
    with n h3 h4
  have h5 := h1 (k n) h3 (V n) (hq n)
  rw [dist_eq_norm] at h4 ⊢
  rw [norm_sub_rev] at h2
  calc ‖inner ℂ η (AN p (k n) (V n)) - form p v η‖ =
        ‖(inner ℂ η (AN p (k n) (V n)) - inner ℂ ζ (V n)) + (inner ℂ ζ (V n) - inner ℂ ζ v) +
          (inner ℂ ζ v - form p v η)‖ := by congr 1; ring
    _ ≤ _ := norm_add₃_le
    _ < ε := by linarith

end ReyesMath.GC03
