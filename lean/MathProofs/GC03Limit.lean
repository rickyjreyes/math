import MathProofs.GC03Trunc2
import MathProofs.GC10Compactness

/-!
# Passage to the limit in the truncated equations at a fixed time
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal NNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-! ### Two integration lemmas -/

/-- Fatou's lemma for Bochner integrals with a convergent bound. -/
theorem fatou_real {F : ℕ → Rd → ℝ} {f : Rd → ℝ} {c : ℕ → ℝ} {c₀ : ℝ} (hF : ∀ j, Integrable (F j))
    (h0 : ∀ j x, 0 ≤ F j x) (hlim : ∀ᵐ x ∂(volume : Measure Rd), Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hc : ∀ᶠ j in atTop, ∫ x, F j x ≤ c j) (hc' : Tendsto c atTop (𝓝 c₀)) :
    Integrable f ∧ ∫ x, f x ≤ c₀ := by
  have hm : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hF j).aestronglyMeasurable) hlim
  have hf0 : ∀ᵐ x ∂(volume : Measure Rd), 0 ≤ f x := by
    filter_upwards [hlim] with x hx using ge_of_tendsto' hx fun j => h0 j x
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal c₀ := by
    have h2 : ∫⁻ x, ENNReal.ofReal (f x) ≤ liminf (fun j => ∫⁻ x, ENNReal.ofReal (F j x)) atTop := by
      have h3 := lintegral_liminf_le' (μ := (volume : Measure Rd)) (f := fun j x => ENNReal.ofReal (F j x))
        fun j => (hF j).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      refine (lintegral_congr_ae ?_).le.trans h3
      filter_upwards [hlim] with x hx
      exact (((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq).symm
    refine h2.trans ?_
    have h3 : Tendsto (fun j => ENNReal.ofReal (c j)) atTop (𝓝 (ENNReal.ofReal c₀)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hc'
    rw [← h3.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hc] with j hj
    rw [← ofReal_integral_eq_lintegral_ofReal (hF j) (Eventually.of_forall (h0 j))]
    exact ENNReal.ofReal_le_ofReal hj
  have hi : Integrable f := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hf0]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hf0] at h1
  have hc0 : 0 ≤ c₀ := by
    refine ge_of_tendsto hc' ?_
    filter_upwards [hc] with j hj using (integral_nonneg (h0 j)).trans hj
  exact (ENNReal.ofReal_le_ofReal_iff hc0).1 h1

/-- Dominated convergence up to a small multiple of an `L¹`-bounded sequence. -/
theorem vitali_young {D : ℕ → Rd → ℝ} {A : ℕ → Rd → ℝ} {C : ℝ} (hD : ∀ j, AEStronglyMeasurable (D j) volume)
    (hD0 : ∀ j x, 0 ≤ D j x) (hA : ∀ j, Integrable (A j)) (hA0 : ∀ j x, 0 ≤ A j x)
    (hAC : ∀ j, ∫ x, A j x ≤ C)
    (hb : ∀ κ > 0, ∃ h : Rd → ℝ, Integrable h ∧ ∀ j, ∀ᵐ x ∂(volume : Measure Rd), D j x ≤ κ * A j x + h x)
    (hlim : ∀ᵐ x ∂(volume : Measure Rd), Tendsto (fun j => D j x) atTop (𝓝 0)) :
    (∀ j, Integrable (D j)) ∧ Tendsto (fun j => ∫ x, D j x) atTop (𝓝 0) := by
  have hDi : ∀ j, Integrable (D j) := by
    obtain ⟨h, h1, h2⟩ := hb 1 one_pos
    refine fun j => (((hA j).const_mul 1).add h1).mono' (hD j) ?_
    filter_upwards [h2 j] with x hx
    rw [Real.norm_of_nonneg (hD0 j x)]; exact hx
  refine ⟨hDi, ?_⟩
  have hC : 0 ≤ C := (integral_nonneg (hA0 0)).trans (hAC 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨κ, hκ, hκC⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * C ≤ ε / 4 := by
    refine ⟨ε / (4 * (C + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨h, h1, h2⟩ := hb κ hκ
  have h3 : Tendsto (fun j => ∫ x, max (D j x - κ * A j x) 0) atTop (𝓝 0) := by
    have h4 := tendsto_integral_of_dominated_convergence (μ := (volume : Measure Rd))
      (F := fun j x => max (D j x - κ * A j x) 0) (f := fun _ => (0 : ℝ)) (fun x => |h x|)
      (fun j => ((hD j).sub ((hA j).aestronglyMeasurable.const_mul κ)).sup aestronglyMeasurable_const)
      h1.abs (fun j => by
        filter_upwards [h2 j] with x hx
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self (h x)]) (abs_nonneg _)) (by
        filter_upwards [hlim] with x hx
        refine squeeze_zero (fun j => le_max_right _ _) (fun j => ?_) hx
        exact max_le (by have := mul_nonneg hκ.le (hA0 j x); linarith) (hD0 j x))
    simpa using h4
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 h3 (ε / 2) (by positivity)
  refine ⟨n, fun j hj => ?_⟩
  have h4 := hn j hj
  have h40 : 0 ≤ ∫ x, max (D j x - κ * A j x) 0 := integral_nonneg fun x => le_max_right _ _
  rw [dist_zero_right, Real.norm_of_nonneg h40] at h4
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg (hD0 j))]
  have i1 : Integrable fun x => max (D j x - κ * A j x) 0 :=
    ((hDi j).sub ((hA j).const_mul κ)).pos_part
  have h5 : ∫ x, D j x ≤ ∫ x, (max (D j x - κ * A j x) 0 + κ * A j x) :=
    integral_mono (hDi j) (i1.add ((hA j).const_mul κ)) fun x => by
      have := le_max_left (D j x - κ * A j x) 0
      simp only; linarith
  rw [integral_add i1 ((hA j).const_mul κ), integral_const_mul] at h5
  have h6 := mul_le_mul_of_nonneg_left (hAC j) hκ.le
  linarith

/-! ### Local compactness -/

theorem qN_sub_le (p N : ℕ) (f g : L2 d) : qN p N (f - g) ≤ 2 * qN p N f + 2 * qN p N g := by
  rw [qN, qN, qN, ← integral_const_mul, ← integral_const_mul, ← integral_add
    ((qN_int p N f).const_mul 2) ((qN_int p N g).const_mul 2)]
  refine integral_mono_ae (qN_int p N _) (((qN_int p N f).const_mul 2).add ((qN_int p N g).const_mul 2)) ?_
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (fourierL2 f) (fourierL2 g)] with ξ hξ
  rw [hξ, Pi.sub_apply]
  have h1 := msy_nonneg p N ξ
  have h2 : ‖fourierL2 f ξ - fourierL2 g ξ‖ ^ 2 ≤ 2 * ‖fourierL2 f ξ‖ ^ 2 + 2 * ‖fourierL2 g ξ‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (fourierL2 f ξ) (fourierL2 g ξ)) 2
    nlinarith [sq_nonneg (‖fourierL2 f ξ‖ - ‖fourierL2 g ξ‖)]
  nlinarith [mul_le_mul_of_nonneg_left h2 h1]

theorem tail_bound {p : ℕ} (hp : 1 ≤ p) {N : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ) (hN : ρ ^ (2 * p) ≤ N) (u : L2 d) :
    ‖u - cutF (measurableSet_ball (x := (0 : Rd)) (ε := ρ)) u‖ ^ 2 ≤ qN p N u / ρ := by
  have hρ0 : 0 < ρ := by linarith
  rw [norm_sub_cutF_sq, le_div_iff₀ hρ0, ← integral_mul_const]
  refine (setIntegral_mono_on ((integrable_norm_sq_L2 _).integrableOn.mul_const _)
    (qN_int p N u).integrableOn measurableSet_ball.compl fun ξ hξ => ?_).trans
      (setIntegral_le_integral (qN_int p N u) (Eventually.of_forall fun ξ =>
        mul_nonneg (msy_nonneg _ _ _) (sq_nonneg _)))
  have h1 : ρ ≤ ‖ξ‖ := by simpa using hξ
  have h2 : ρ ≤ freq ξ := by
    rw [freq]; nlinarith [Real.pi_gt_three, norm_nonneg ξ]
  have h3 : ρ ≤ ρ ^ (2 * p) := le_self_pow₀ hρ (by omega)
  have h4 : ρ ≤ msy p N ξ :=
    le_min (h3.trans (pow_le_pow_left₀ hρ0.le h2 _)) (h3.trans hN)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)

theorem weighted_tendsto' {p : ℕ} (hp : 1 ≤ p) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {V : ℕ → L2 d}
    {B : ℝ} (hM : ∀ n, ‖V n‖ ^ 2 ≤ B) (hD : ∀ n, qN p (k n) (V n) ≤ B)
    (hw : ∀ z, Tendsto (fun n => inner ℂ z (V n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : Rd, (1 + ‖x‖) ^ (-((d : ℝ) + 1)) * ‖V n x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨g, hg⟩ : ∃ g : Rd → ℝ, g = fun x => (1 + ‖x‖) ^ (-((d : ℝ) + 1)) := ⟨_, rfl⟩
  have hgi : Integrable g := by rw [hg]; exact weight_int
  have hg0 : ∀ x, 0 ≤ g x := fun x => by rw [hg]; exact (weight_pos x).le
  have hg1 : ∀ x, g x ≤ 1 := fun x => by rw [hg]; exact weight_le x
  have hgm : ∀ f : L2 d, Integrable fun x => g x * ‖f x‖ ^ 2 := fun f => by
    refine (integrable_norm_sq_L2 f).mono' (hgi.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).norm.pow 2)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg0 x) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (hg1 x)
  show Tendsto (fun n => ∫ x : Rd, (fun x => (1 + ‖x‖) ^ (-((d : ℝ) + 1))) x * ‖V n x‖ ^ 2) _ _
  rw [← hg]
  have hB : 0 ≤ B := (sq_nonneg _).trans (hM 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ρ, hρ, hρ2⟩ : ∃ ρ : ℝ, 1 ≤ ρ ∧ 2 * (B / ρ) < ε / 2 := by
    refine ⟨1 + 4 * B / ε, by have : 0 ≤ 4 * B / ε := by positivity
                              linarith, ?_⟩
    have h4 : B / (1 + 4 * B / ε) < ε / 4 := by
      rw [div_lt_iff₀ (by positivity)]
      have : ε / 4 * (1 + 4 * B / ε) = ε / 4 + B := by field_simp
      linarith
    linarith
  have hlow : Tendsto (fun n => ∫ x, g x * ‖low ρ (V n) x‖ ^ 2) atTop (𝓝 0) := by
    have h0 : ∫ _x : Rd, (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun x => g x * (‖ker d ρ‖ ^ 2 * B))
      (fun n => hgi.aestronglyMeasurable.mul ((((Lp.aestronglyMeasurable _).congr
        (low_ae ρ (V n))).norm).pow 2)) (hgi.mul_const _) (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (hg0 x) (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (hg0 x)
      calc _ ≤ (‖ker d ρ‖ * ‖V n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_low_le _ _ _) 2
        _ = ‖ker d ρ‖ ^ 2 * ‖V n‖ ^ 2 := by rw [mul_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hM n) (sq_nonneg _)
    · have h1 := ((low_tendsto hw ρ x).norm.pow 2).const_mul (g x)
      simpa using h1
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 (hlow.const_mul 2) (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ : ∃ N₂, ∀ n ≥ N₂, ρ ^ (2 * p) ≤ k n := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
    exact eventually_atTop.1 (this.eventually_ge_atTop (ρ ^ (2 * p)))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n ((le_max_left _ _).trans hn)
  rw [mul_zero, dist_zero_right, Real.norm_eq_abs] at h1
  have h2 := (le_abs_self _).trans_lt h1
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun x => mul_nonneg (hg0 x) (sq_nonneg _))]
  obtain ⟨v, hv⟩ : ∃ v : L2 d, v = cutF (measurableSet_ball (x := (0 : Rd)) (ε := ρ)) (V n) := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w : L2 d, w = V n - v := ⟨_, rfl⟩
  have h3 : ∫ x, g x * ‖V n x‖ ^ 2 ≤ ∫ x, (2 * (g x * ‖v x‖ ^ 2) + 2 * ‖w x‖ ^ 2) := by
    refine integral_mono_ae (hgm _) (((hgm v).const_mul 2).add ((integrable_norm_sq_L2 w).const_mul 2)) ?_
    have e := Lp.coeFn_sub (V n) v
    rw [← hw'] at e
    filter_upwards [e] with x e1
    have h4 : V n x = v x + w x := by rw [e1, Pi.sub_apply]; ring
    have h5 : ‖V n x‖ ^ 2 ≤ 2 * ‖v x‖ ^ 2 + 2 * ‖w x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v x) (w x)) 2
      rw [← h4] at this
      nlinarith [sq_nonneg (‖v x‖ - ‖w x‖)]
    have h6 := mul_le_mul_of_nonneg_left h5 (hg0 x)
    have h7 : g x * ‖w x‖ ^ 2 ≤ ‖w x‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (hg1 x)
    nlinarith
  rw [integral_add ((hgm v).const_mul 2) ((integrable_norm_sq_L2 w).const_mul 2), integral_const_mul,
    integral_const_mul, ← SpectralConc.norm_sq_L2] at h3
  have h8 : ‖w‖ ^ 2 ≤ B / ρ := by
    rw [hw', hv]
    exact (tail_bound hp hρ (hN₂ n ((le_max_right _ _).trans hn)) (V n)).trans (by gcongr; exact hD n)
  have h9 : ∫ x, g x * ‖v x‖ ^ 2 = ∫ x, g x * ‖low ρ (V n) x‖ ^ 2 := by
    refine integral_congr_ae ?_
    have e := low_ae ρ (V n)
    rw [← hv] at e
    filter_upwards [e] with x e1
    rw [e1]
  rw [h9] at h3
  linarith

/-- **Local compactness.** -/
theorem ae_subseq' {p : ℕ} (hp : 1 ≤ p) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {V : ℕ → L2 d}
    {B : ℝ} (hM : ∀ n, ‖V n‖ ^ 2 ≤ B) (hD : ∀ n, qN p (k n) (V n) ≤ B)
    (hw : ∀ z, Tendsto (fun n => inner ℂ z (V n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂(volume : Measure Rd), Tendsto (fun n => V (φ n) x) atTop (𝓝 0) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Rd → ℝ,
      f = fun n x => (1 + ‖x‖) ^ (-((d : ℝ) + 1)) * ‖V n x‖ ^ 2 := ⟨_, rfl⟩
  have hf0 : ∀ n x, 0 ≤ f n x := fun n x => by rw [hf]; exact mul_nonneg (weight_pos x).le (sq_nonneg _)
  have hfi : ∀ n, Integrable (f n) := fun n => by
    rw [hf]
    refine (integrable_norm_sq_L2 (V n)).mono' (weight_int.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (V n)).norm.pow 2)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (weight_pos x).le (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (weight_le x)
  have h1 : Tendsto (fun n => ∫ x, f n x) atTop (𝓝 0) := by
    rw [hf]; exact weighted_tendsto' hp hk hM hD hw
  have h2 : Tendsto (fun n => eLpNorm (f n - 0) 1 volume) atTop (𝓝 0) := by
    have h3 : ∀ n, eLpNorm (f n - 0) 1 volume = ENNReal.ofReal (∫ x, f n x) := fun n => by
      rw [sub_zero, eLpNorm_one_eq_lintegral_enorm, ofReal_integral_eq_lintegral_ofReal (hfi n)
        (Eventually.of_forall (hf0 n))]
      refine lintegral_congr fun x => ?_
      rw [Real.enorm_eq_ofReal (hf0 n x)]
    simp_rw [h3]
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rwa [ENNReal.ofReal_zero] at this
  obtain ⟨φ, hφ, h4⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (fun n => (hfi n).aestronglyMeasurable) aestronglyMeasurable_zero h2).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [h4] with x hx
  have h5 := hx.const_mul ((1 + ‖x‖) ^ (-((d : ℝ) + 1)))⁻¹
  rw [Pi.zero_apply, mul_zero] at h5
  have h6 : Tendsto (fun n => ‖V (φ n) x‖ ^ 2) atTop (𝓝 0) := by
    refine h5.congr fun n => ?_
    rw [hf]; simp only
    rw [inv_mul_cancel_left₀ (weight_pos x).ne']
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h7 := (Real.continuous_sqrt.tendsto 0).comp h6
  rw [Real.sqrt_zero] at h7
  refine h7.congr fun n => ?_
  rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]

/-! ### Pointwise limits of the truncated functions -/

theorem ev_small_trunc {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {z : ℕ → ℂ} {z₀ : ℂ}
    (hz : Tendsto z atTop (𝓝 z₀)) : ∀ᶠ j in atTop, ‖z j‖ ^ 2 ≤ k j := by
  have h1 : ∀ᶠ j in atTop, ‖z j‖ ^ 2 < ‖z₀‖ ^ 2 + 1 :=
    (hz.norm.pow 2).eventually (gt_mem_nhds (lt_add_one _))
  have h2 := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hk).eventually_ge_atTop (‖z₀‖ ^ 2 + 1)
  filter_upwards [h1, h2] with j h3 h4
  exact h3.le.trans h4

theorem sq_rpow' {x : ℝ} (hx : 0 ≤ x) (q : ℝ) : (x ^ 2) ^ q = x ^ (2 * q) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx]

theorem tendsto_tp {a : ℝ} (ha : 0 < a) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {z : ℕ → ℂ} {z₀ : ℂ}
    (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun j => tp a (k j) (z j)) atTop (𝓝 (((‖z₀‖ ^ (2 * a) : ℝ) : ℂ) * z₀)) := by
  have h1 : Continuous fun z : ℂ => ((‖z‖ ^ (2 * a) : ℝ) : ℂ) * z :=
    (Complex.continuous_ofReal.comp (continuous_norm.rpow_const fun _ => Or.inr (by linarith))).mul
      continuous_id
  refine ((h1.tendsto z₀).comp hz).congr' ?_
  filter_upwards [ev_small_trunc hk hz] with j hj
  rw [Function.comp_apply, tp, mp_eq (sq_nonneg _) hj, sq_rpow' (norm_nonneg _)]

theorem tendsto_th {a : ℝ} (ha : 0 < a) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {z : ℕ → ℂ} {z₀ : ℂ}
    (hz : Tendsto z atTop (𝓝 z₀)) : Tendsto (fun j => th a (k j) (‖z j‖ ^ 2)) atTop
      (𝓝 (‖z₀‖ ^ (2 * a + 2) / (2 * (a + 1)))) := by
  have h1 : Continuous fun z : ℂ => ‖z‖ ^ (2 * a + 2) / (2 * (a + 1)) :=
    (continuous_norm.rpow_const fun _ => Or.inr (by linarith)).div_const _
  refine ((h1.tendsto z₀).comp hz).congr' ?_
  filter_upwards [ev_small_trunc hk hz] with j hj
  rw [Function.comp_apply, th_eq ha (sq_nonneg _) hj, sq_rpow' (norm_nonneg _)]
  ring_nf

end ReyesMath.GC03
