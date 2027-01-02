import MathProofs.GC18RadialBound

/-!
# Lower bound for the energy of radial fields

For a radial `U ∈ H²` of mass `m ≥ 3π` and `k ≥ 40`:
`T_k(U) + ∫ |U|²(|U|² - 3/4)²/3 ≥ 10⁻⁵ min(k√m, m)` (`radial_lower`).
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set Real
open scoped ContDiff ENNReal
namespace ReyesMath.GC18
open Sobolev Sobolev.H2 GC17Radial StrictBinding GC16Tube GC17Rot

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- Polar integration of a radial function. -/
theorem integral_radial (F : ℝ → ℝ) : ∫ x : R2, F ‖x‖ = 2 * π * ∫ r in Ioi (0 : ℝ), r * F r := by
  rw [integral_fun_norm_addHaar volume F, finrank_euclideanSpace_fin]
  have h1 : (volume : Measure R2).real (Metric.ball 0 1) = π := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]; simp [Real.pi_pos.le]
  rw [h1]
  simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul]
  push_cast; ring_nf

/-- An annulus carries at most the whole integral. -/
theorem annulus_le {F : ℝ → ℝ} (hF : ∀ r, 0 ≤ F r) (hc : Continuous F) (hi : Integrable fun x : R2 => F ‖x‖) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : 2 * π * ∫ r in a..b, r * F r ≤ ∫ x : R2, F ‖x‖ := by
  have h1 := integral_radial ((Ioc a b).indicator F)
  have h2 : ∫ r in Ioi (0 : ℝ), r * (Ioc a b).indicator F r = ∫ r in a..b, r * F r := by
    have h3 : (fun r => r * (Ioc a b).indicator F r) = (Ioc a b).indicator fun r => r * F r := by
      funext r; by_cases hr : r ∈ Ioc a b <;> simp [hr]
    have h4 : Ioi (0 : ℝ) ∩ Ioc a b = Ioc a b := inter_eq_right.2 fun r hr => ha.trans hr.1
    rw [h3, setIntegral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab, h4]
  rw [h2] at h1
  rw [← h1]
  have h4 : ∀ r, (Ioc a b).indicator F r ≤ F r := indicator_le_self' fun r _ => hF r
  refine integral_mono (hi.mono' ((hc.measurable.indicator measurableSet_Ioc).comp measurable_norm).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)) hi fun x => h4 _
  rw [Real.norm_of_nonneg (indicator_nonneg (fun r _ => hF r) _)]
  exact h4 _

/-! ### Decay of averages -/

theorem ring_decay {w : ℝ → ℂ} (hw : ∀ θ, ‖w θ‖ ≤ 1) (ψ : SchwartzMap R2 ℂ) : Tendsto (GC18.ring w ψ) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := ψ.decay 1 0
  have h1 : Tendsto (fun r : ℝ => C / r * |π - -π|) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := C)).div_atTop tendsto_id (l := atTop (α := ℝ))
    simpa using this.mul_const |π - -π|
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_gt_atTop 0] with r hr
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
  have h2 := hC.2 (pt r θ)
  rw [norm_iteratedFDeriv_zero, norm_pt, abs_of_pos hr, pow_one] at h2
  rw [norm_mul, le_div_iff₀ hr]
  calc ‖w θ‖ * ‖ψ (pt r θ)‖ * r ≤ 1 * ‖ψ (pt r θ)‖ * r := by gcongr; exact hw θ
    _ = r * ‖ψ (pt r θ)‖ := by ring_nf
    _ ≤ C := h2

theorem act_decay (k : ℝ) (ψ : SchwartzMap R2 ℂ) : Tendsto (act k (av ψ) (av' ψ)) atTop (𝓝 0) := by
  have h1 : Tendsto (av ψ) atTop (𝓝 0) := by
    have := (ring_decay (w := fun _ => 1) (fun _ => by simp) ψ).const_mul (((2 * π : ℝ) : ℂ)⁻¹)
    rwa [mul_zero] at this
  have h2 : Tendsto (av' ψ) atTop (𝓝 0) := by
    have h3 : ∀ θ : ℝ, ‖(Real.cos θ : ℂ)‖ ≤ 1 := fun θ => by rw [Complex.norm_real]; exact Real.abs_cos_le_one θ
    have h4 : ∀ θ : ℝ, ‖(Real.sin θ : ℂ)‖ ≤ 1 := fun θ => by rw [Complex.norm_real]; exact Real.abs_sin_le_one θ
    have := ((ring_decay h3 (dS 0 ψ)).add (ring_decay h4 (dS 1 ψ))).const_mul (((2 * π : ℝ) : ℂ)⁻¹)
    rwa [add_zero, mul_zero] at this
  have h5 := (((h1.norm.pow 2).add ((h2.norm.pow 2).div_const (k ^ 2))).div_const 2)
  simpa [act] using h5

/-! ### Integrability -/

theorem memLp_Av (ψ : SchwartzMap R2 ℂ) : MemLp (Av ψ) 2 := by
  refine ⟨(continuous_Av ψ).aestronglyMeasurable, ?_⟩
  have h1 := contraction (G := ψ) (c := Av ψ) ψ.continuous.measurable (Eventually.of_forall fun x => av_eq ψ x)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
  have h2 : ∀ f : R2 → ℂ, ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal = ∫⁻ x, ‖f x‖ₑ ^ 2 := fun f => by
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [h2]
  have h3 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top).1 (ψ.memLp 2 volume).2
  rw [h2] at h3
  exact h1.trans_lt h3

theorem integrable_Av_sq (ψ : SchwartzMap R2 ℂ) : Integrable fun x => ‖Av ψ x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (continuous_Av ψ).aestronglyMeasurable).1 (memLp_Av ψ)

theorem integral_sq_eq_toReal {f : R2 → ℂ} (hf : AEStronglyMeasurable f volume) :
    ∫ x, ‖f x‖ ^ 2 = (∫⁻ x, ‖f x‖ₑ ^ 2).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) (hf.norm.pow 2)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem Av_sq_le (ψ : SchwartzMap R2 ℂ) : ∫ x, ‖Av ψ x‖ ^ 2 ≤ ∫ x, ‖ψ x‖ ^ 2 := by
  rw [integral_sq_eq_toReal (continuous_Av ψ).aestronglyMeasurable,
    integral_sq_eq_toReal ψ.continuous.aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ (contraction (G := ψ) (c := Av ψ) ψ.continuous.measurable
    (Eventually.of_forall fun x => av_eq ψ x))
  have h3 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top).1 (ψ.memLp 2 volume).2
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h3
  exact h3.ne

theorem norm_av_le {ψ : SchwartzMap R2 ℂ} {K : ℝ} (hK : ∀ x, ‖ψ x‖ ≤ K) (r : ℝ) : ‖av ψ r‖ ≤ K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have h1 : ‖GC18.ring (fun _ => 1) ψ r‖ ≤ K * |π - -π| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [one_mul]; exact hK _
  have hπ := Real.pi_pos
  rw [show π - -π = 2 * π by ring, abs_of_pos (by positivity)] at h1
  rw [av, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

theorem continuous_pot : Continuous (pot : ℂ → ℝ) := by unfold pot; fun_prop

theorem pot_le {z : ℂ} {K : ℝ} (hz : ‖z‖ ≤ K) : pot z ≤ (K ^ 4 + 1) * ‖z‖ ^ 2 := by
  have h1 : ‖z‖ ^ 2 ≤ K ^ 2 := by gcongr
  have h2 : (‖z‖ ^ 2 - 3 / 4) ^ 2 ≤ K ^ 4 + 1 := by nlinarith [sq_nonneg ‖z‖, sq_nonneg K]
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖z‖)
  have h4 : 0 ≤ ‖z‖ ^ 2 * (‖z‖ ^ 2 - 3 / 4) ^ 2 := by positivity
  unfold pot; linarith

theorem integrable_pot {f : R2 → ℂ} (hf : AEStronglyMeasurable f volume) {K : ℝ}
    (hK : ∀ᵐ x ∂(volume : Measure R2), ‖f x‖ ≤ K) (h2 : Integrable fun x => ‖f x‖ ^ 2) :
    Integrable fun x => pot (f x) := by
  refine (h2.const_mul (K ^ 4 + 1)).mono' (continuous_pot.comp_aestronglyMeasurable hf) ?_
  filter_upwards [hK] with x hx
  rw [Real.norm_of_nonneg (pot_nonneg _)]; exact pot_le hx

/-! ### The dichotomy for averages -/

theorem av_dichotomy {k : ℝ} (hk : 40 ≤ k) {r₀ : ℝ} (hr₀ : 1 ≤ r₀) (ψ : SchwartzMap R2 ℂ) :
    2 * π * (1 / 10000 * (r₀ * min k r₀)) ≤
        (∫ x, ‖(lapS ψ + ((k ^ 2 : ℝ) : ℂ) • ψ) x‖ ^ 2) + ∫ x, pot (Av ψ x) ∨
      ∫ x, ‖Av ψ x‖ ^ 2 ≤ 3 / 2 * (π * r₀ ^ 2) + 272 / 3 * ∫ x, pot (Av ψ x) := by
  obtain ⟨g, hg⟩ : ∃ g, g = lapS ψ + ((k ^ 2 : ℝ) : ℂ) • ψ := ⟨_, rfl⟩
  have H := radialODE_av k ψ
  rw [← hg] at H ⊢
  obtain ⟨K, -, hK⟩ := exists_bound ψ
  have hpi : Integrable fun x => pot (Av ψ x) :=
    integrable_pot (continuous_Av ψ).aestronglyMeasurable (Eventually.of_forall fun x => norm_av_le hK ‖x‖)
      (integrable_Av_sq ψ)
  by_cases hcase : ∃ a, r₀ ≤ a ∧ 9 / 32 ≤ act k (av ψ) (av' ψ) a
  · left
    obtain ⟨a, ha, hact⟩ := hcase
    obtain ⟨b, hb, hab⟩ := (((act_decay k ψ).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 32))).and
      (eventually_ge_atTop a)).exists
    have h1 := transition_cost H hk hr₀ ha hab hact hb.le
    have hc : Continuous fun r => ‖av g r‖ ^ 2 + pot (av ψ r) :=
      ((continuous_av g).norm.pow 2).add (continuous_pot.comp (continuous_av ψ))
    have hi : Integrable fun x : R2 => ‖av g ‖x‖‖ ^ 2 + pot (av ψ ‖x‖) := (integrable_Av_sq g).add hpi
    have h2 := annulus_le (F := fun r => ‖av g r‖ ^ 2 + pot (av ψ r))
      (fun r => add_nonneg (sq_nonneg _) (pot_nonneg _)) hc hi (by linarith : 0 < a) hab
    have h3 : ∫ x : R2, (‖av g ‖x‖‖ ^ 2 + pot (av ψ ‖x‖)) = (∫ x, ‖Av g x‖ ^ 2) + ∫ x, pot (Av ψ x) :=
      integral_add (integrable_Av_sq g) hpi
    have h4 := Av_sq_le g
    have h5 : 2 * π * (1 / 10000 * (r₀ * min k r₀)) ≤ 2 * π * ∫ r in a..b, rdens (av ψ) (av g) r :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    unfold rdens at h5
    linarith
  · right
    push_neg at hcase
    have hb : Integrable fun x : R2 => (Metric.closedBall (0 : R2) r₀).indicator (fun _ => (3 / 2 : ℝ)) x :=
      (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
    have hpt : ∀ x : R2, ‖Av ψ x‖ ^ 2 ≤ (Metric.closedBall (0 : R2) r₀).indicator (fun _ => (3 / 2 : ℝ)) x +
        272 / 3 * pot (Av ψ x) := by
      intro x
      have hp := pot_nonneg (Av ψ x)
      by_cases hx : x ∈ Metric.closedBall (0 : R2) r₀
      · rw [indicator_of_mem hx]
        have h1 : ‖Av ψ x‖ ^ 2 ≤ 3 / 2 + 16 / 3 * pot (Av ψ x) := by
          unfold pot
          obtain ⟨s, hs⟩ : ∃ s, s = ‖Av ψ x‖ ^ 2 := ⟨_, rfl⟩
          have hs0 : 0 ≤ s := by rw [hs]; positivity
          rw [← hs]
          by_cases h2 : s ≤ 3 / 2
          · have : 0 ≤ s * (s - 3 / 4) ^ 2 := by positivity
            linarith
          · push_neg at h2
            have h3 : 9 / 16 ≤ (s - 3 / 4) ^ 2 := by nlinarith
            have h4 := mul_le_mul_of_nonneg_left h3 hs0
            linarith
        linarith
      · rw [indicator_of_notMem hx, zero_add]
        have hx' : r₀ ≤ ‖x‖ := by
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
        have h1 := hcase ‖x‖ hx'
        have h2 := norm_sq_le_act (k := k) (f := av ψ) (f' := av' ψ) ‖x‖
        have h3 : ‖Av ψ x‖ ^ 2 ≤ 9 / 16 := by unfold Av; linarith
        have h4 : 9 / 256 ≤ (‖Av ψ x‖ ^ 2 - 3 / 4) ^ 2 := by nlinarith
        have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg ‖Av ψ x‖)
        have h6 : 3 / 256 * ‖Av ψ x‖ ^ 2 ≤ pot (Av ψ x) := by unfold pot; linarith
        linarith
    have h1 := integral_mono (integrable_Av_sq ψ) (hb.add (hpi.const_mul (272 / 3))) hpt
    simp only [Pi.add_apply] at h1
    rw [integral_add hb (hpi.const_mul _), integral_const_mul, integral_indicator_const _ measurableSet_closedBall] at h1
    have h2 : (volume : Measure R2).real (Metric.closedBall 0 r₀) = π * r₀ ^ 2 := by
      rw [Measure.real, EuclideanSpace.volume_closedBall_fin_two]
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
      simp [mul_comm, Real.pi_pos.le]
    rw [h2, smul_eq_mul] at h1
    linarith

/-! ### Passage to the limit -/

/-- The potential energy above the optimal plateau. -/
noncomputable def P (U : H2 2) : ℝ := ∫ x, pot (U.val x)

theorem P_eq (U : H2 2) : P U = 1 / 3 * S U - 1 / 2 * Q U + 3 / 16 * M U := by
  have h1 : (fun x => pot (U.val x)) = fun x => 1 / 3 * ‖U.val x‖ ^ 6 - 1 / 2 * ‖U.val x‖ ^ 4 + 3 / 16 * ‖U.val x‖ ^ 2 := by
    funext x; unfold pot; ring_nf
  have i6 : Integrable fun x => 1 / 3 * ‖U.val x‖ ^ 6 := (integrable_S U).const_mul _
  have i4 : Integrable fun x => 1 / 2 * ‖U.val x‖ ^ 4 := (integrable_Q U).const_mul _
  have i2 : Integrable fun x => 3 / 16 * ‖U.val x‖ ^ 2 := (integrable_sq_val U).const_mul _
  have i64 : Integrable fun x => 1 / 3 * ‖U.val x‖ ^ 6 - 1 / 2 * ‖U.val x‖ ^ 4 := i6.sub i4
  rw [P, h1, integral_add i64 i2, integral_sub i6 i4, integral_const_mul, integral_const_mul, integral_const_mul]
  have h2 : M U = ∫ x, ‖U.val x‖ ^ 2 := by rw [M, normSq_eq_integral]
  rw [h2]; rfl

/-- The energy with `β = γ = 1` above the plateau energy. -/
theorem energy_excess (k : ℝ) (U : H2 2) : energy 1 1 k U + 3 / 16 * M U = T k U + P U := by
  rw [energy_eq, P_eq]; ring

theorem P_nonneg (U : H2 2) : 0 ≤ P U := integral_nonneg fun _ => pot_nonneg _

theorem pot_sub_le {z w : ℂ} {K : ℝ} (hz : ‖z‖ ≤ K) (hw : ‖w‖ ≤ K) :
    |pot z - pot w| ≤ (3 * K ^ 4 + 3 * K ^ 2 + 1) * |‖z‖ ^ 2 - ‖w‖ ^ 2| := by
  obtain ⟨s, hs⟩ : ∃ s, s = ‖z‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ‖w‖ ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hs1 : s ≤ K ^ 2 := by rw [hs]; gcongr
  have ht1 : t ≤ K ^ 2 := by rw [ht]; gcongr
  unfold pot
  rw [← hs, ← ht, show s * (s - 3 / 4) ^ 2 / 3 - t * (t - 3 / 4) ^ 2 / 3 =
    (s ^ 2 + s * t + t ^ 2 - 3 / 2 * (s + t) + 9 / 16) / 3 * (s - t) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 : s ^ 2 ≤ K ^ 4 := by calc s ^ 2 ≤ (K ^ 2) ^ 2 := by gcongr
      _ = K ^ 4 := by ring
  have h2 : t ^ 2 ≤ K ^ 4 := by calc t ^ 2 ≤ (K ^ 2) ^ 2 := by gcongr
      _ = K ^ 4 := by ring
  have h3 : s * t ≤ K ^ 4 := by calc s * t ≤ K ^ 2 * K ^ 2 := by gcongr
      _ = K ^ 4 := by ring
  have h4 : 0 ≤ s * t := by positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg K]

/-- `L²` convergence gives convergence of masses in `L¹`. -/
theorem tendsto_sq_diff {f : ℕ → R2 → ℂ} {g : R2 → ℂ} (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume)
    (h : Tendsto (fun n => ∫ x, ‖f n x - g x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |‖f n x‖ ^ 2 - ‖g x‖ ^ 2|) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ x, ‖g x‖ ^ 2 := ⟨_, rfl⟩
  have ig : Integrable fun x => ‖g x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hg.1).1 hg
  have hB0 : 0 ≤ B := by rw [hB]; exact integral_nonneg fun _ => sq_nonneg _
  have id : ∀ n, Integrable fun x => ‖f n x - g x‖ ^ 2 := fun n =>
    (memLp_two_iff_integrable_sq_norm ((hf n).1.sub hg.1)).1 ((hf n).sub hg)
  -- `||f|² - |g|²| ≤ (1 + 1/η)|f - g|² + η |g|²`
  have hpt : ∀ η : ℝ, 0 < η → ∀ n x, |‖f n x‖ ^ 2 - ‖g x‖ ^ 2| ≤ (1 + 1 / η) * ‖f n x - g x‖ ^ 2 + η * ‖g x‖ ^ 2 := by
    intro η hη n x
    have h1 : |‖f n x‖ - ‖g x‖| ≤ ‖f n x - g x‖ := abs_norm_sub_norm_le _ _
    obtain ⟨d, hd⟩ : ∃ d, d = ‖f n x - g x‖ := ⟨_, rfl⟩
    rw [← hd] at h1 ⊢
    have hg0 := norm_nonneg (g x)
    have hd0 : 0 ≤ d := by rw [hd]; exact norm_nonneg _
    have h2 : 2 * d * ‖g x‖ ≤ 1 / η * d ^ 2 + η * ‖g x‖ ^ 2 := by
      have h3 : 0 ≤ (d - η * ‖g x‖) ^ 2 / η := by positivity
      have h4 : (d - η * ‖g x‖) ^ 2 / η = 1 / η * d ^ 2 + η * ‖g x‖ ^ 2 - 2 * d * ‖g x‖ := by field_simp; ring
      linarith
    have h5 := abs_le.1 h1
    have h6 : |‖f n x‖ ^ 2 - ‖g x‖ ^ 2| = |‖f n x‖ - ‖g x‖| * (‖f n x‖ + ‖g x‖) := by
      rw [show ‖f n x‖ ^ 2 - ‖g x‖ ^ 2 = (‖f n x‖ - ‖g x‖) * (‖f n x‖ + ‖g x‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) hg0)]
    rw [h6]
    calc |‖f n x‖ - ‖g x‖| * (‖f n x‖ + ‖g x‖) ≤ d * (d + 2 * ‖g x‖) :=
          mul_le_mul h1 (by linarith [h5.2]) (add_nonneg (norm_nonneg _) hg0) hd0
      _ ≤ _ := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (2 * (B + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have h1 : Tendsto (fun n => (1 + 1 / η) * ∫ x, ‖f n x - g x‖ ^ 2) atTop (𝓝 0) := by
    simpa using h.const_mul (1 + 1 / η)
  obtain ⟨N, hN⟩ := (h1.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have h2 : ∫ x, |‖f n x‖ ^ 2 - ‖g x‖ ^ 2| ≤ (1 + 1 / η) * (∫ x, ‖f n x - g x‖ ^ 2) + η * B := by
    rw [hB, ← integral_const_mul, ← integral_const_mul, ← integral_add ((id n).const_mul _) (ig.const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (((id n).const_mul _).add (ig.const_mul _)) (Eventually.of_forall fun x => hpt η hη0 n x)
  have h3 : η * B ≤ ε / 2 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  linarith [hN n hn]

theorem toL2_eq (ψ : SchwartzMap R2 ℂ) : ∫ x, ‖ψ x‖ ^ 2 = ‖toL2 ψ‖ ^ 2 := (norm_toL2_sq ψ).symm

/-- The averages of the approximants converge. -/
theorem exists_averages {U : H2 2} (hU : ∀ a, rotU a U = U) (k : ℝ) : ∃ φ : ℕ → SchwartzMap R2 ℂ,
    Tendsto (fun n => ∫ x, ‖(lapS (φ n) + ((k ^ 2 : ℝ) : ℂ) • φ n) x‖ ^ 2) atTop (𝓝 (T k U)) ∧
    Tendsto (fun n => ∫ x, ‖Av (φ n) x‖ ^ 2) atTop (𝓝 (M U)) ∧
    Tendsto (fun n => ∫ x, pot (Av (φ n) x)) atTop (𝓝 (P U)) := by
  obtain ⟨φ, h0, -, h2⟩ := U.approx
  have hMu : M U = ∫ x, ‖U.val x‖ ^ 2 := by rw [M, normSq_eq_integral]
  have hm : MemLp (U.val : R2 → ℂ) 2 volume := Lp.memLp U.val
  -- `L²` convergence of the averages
  have hL2 : Tendsto (fun n => ∫ x, ‖Av (φ n) x - U.val x‖ ^ 2) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => ‖toL2 (φ n) - U.val‖ ^ 2) atTop (𝓝 0) := by
      have := ((h0.sub_const U.val).norm.pow 2)
      simpa using this
    refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) h3
    have h4 : ‖toL2 (φ n) - U.val‖ ^ 2 = ∫ x, ‖φ n x - U.val x‖ ^ 2 := by
      rw [normSq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (toL2 (φ n)) U.val, coeFn_toL2 (φ n)] with x hx hx'
      rw [hx, Pi.sub_apply, hx']
    have hd : MemLp (fun x => φ n x - U.val x) 2 volume := ((φ n).memLp 2).sub hm
    have hd' : AEStronglyMeasurable (fun x => Av (φ n) x - U.val x) volume :=
      (continuous_Av _).aestronglyMeasurable.sub hm.1
    rw [h4, integral_sq_eq_toReal hd', integral_sq_eq_toReal hd.1]
    refine ENNReal.toReal_mono ?_ (contraction_radial hU (φ n))
    have h5 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top).1 hd.2
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h5
    exact h5.ne
  have hdiff := tendsto_sq_diff (fun n => memLp_Av (φ n)) hm hL2
  -- a uniform bound
  have hbd : Tendsto (fun n => (‖toL2 (lapS (φ n))‖ ^ 2 + 1 * ‖toL2 (φ n)‖ ^ 2) / (8 * Real.sqrt 1)) atTop
      (𝓝 ((D U + 1 * M U) / (8 * Real.sqrt 1))) :=
    (((h2.norm.pow 2).add ((h0.norm.pow 2).const_mul 1)).div_const _)
  obtain ⟨B, hB⟩ : ∃ B, B = (D U + 1 * M U) / (8 * Real.sqrt 1) + 1 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    have h1 := D_nonneg U
    have h3 := M_nonneg U
    rw [hB]; positivity
  have hKn : ∀ᶠ n in atTop, ∀ x, ‖φ n x‖ ≤ √B := by
    filter_upwards [hbd.eventually (gt_mem_nhds (by rw [hB]; linarith : _ < B))] with n hn x
    exact Real.le_sqrt_of_sq_le ((sup_bound_schwartz (φ n) one_pos x).trans hn.le)
  have hKu : ∀ᵐ x ∂(volume : Measure R2), ‖U.val x‖ ≤ √B := by
    filter_upwards [ae_sup_bound U one_pos] with x hx
    exact Real.le_sqrt_of_sq_le (hx.trans (by rw [hB]; linarith))
  refine ⟨φ, ?_, ?_, ?_⟩
  · have h3 : (fun n => ∫ x, ‖(lapS (φ n) + ((k ^ 2 : ℝ) : ℂ) • φ n) x‖ ^ 2) =
        fun n => ‖toL2 (lapS (φ n)) + ((k ^ 2 : ℝ) : ℂ) • toL2 (φ n)‖ ^ 2 := by
      funext n; rw [toL2_eq, map_add, map_smul]
    rw [h3]
    exact (h2.add (h0.const_smul _)).norm.pow 2
  · rw [hMu, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hdiff
    rw [← integral_sub (integrable_Av_sq _) (integrable_sq_val U)]
    exact norm_integral_le_integral_norm _
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun n => (3 * √B ^ 4 + 3 * √B ^ 2 + 1) * ∫ x, |‖Av (φ n) x‖ ^ 2 - ‖U.val x‖ ^ 2|) atTop (𝓝 0) := by
      simpa using hdiff.const_mul (3 * √B ^ 4 + 3 * √B ^ 2 + 1)
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h3
    filter_upwards [hKn] with n hn
    have i1 := integrable_pot (continuous_Av (φ n)).aestronglyMeasurable
      (Eventually.of_forall fun x => norm_av_le hn ‖x‖) (integrable_Av_sq (φ n))
    have i2 := integrable_pot hm.1 hKu (integrable_sq_val U)
    rw [P, ← integral_sub i1 i2, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (i1.sub i2).norm
      (((integrable_Av_sq (φ n)).sub (integrable_sq_val U)).abs.const_mul _) ?_)
    filter_upwards [hKu] with x hx
    exact pot_sub_le (norm_av_le hn ‖x‖) hx

/-- **Lower bound for radial fields** in the strong-shell regime. -/
theorem radial_lower {k : ℝ} (hk : 40 ≤ k) {U : H2 2} (hU : ∀ a, rotU a U = U) (hm : 3 * π ≤ M U) :
    1 / 100000 * min (k * √(M U)) (M U) ≤ T k U + P U := by
  obtain ⟨φ, hT, hM, hP⟩ := exists_averages hU k
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  obtain ⟨m, hm'⟩ : ∃ m, m = M U := ⟨_, rfl⟩
  rw [← hm'] at hm hM ⊢
  have hm0 : 0 < m := by linarith
  obtain ⟨r₀, hr⟩ : ∃ r₀, r₀ = √(m / (3 * π)) := ⟨_, rfl⟩
  have hr2 : r₀ ^ 2 = m / (3 * π) := by rw [hr]; exact Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r₀ := by
    rw [hr]; refine Real.le_sqrt_of_sq_le ?_
    rw [one_pow, le_div_iff₀ (by positivity)]; linarith
  have hr0 : 0 < r₀ := by linarith
  have hsm : √m ≤ 4 * r₀ := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    rw [mul_pow, hr2, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have key : 1 / 100000 * min (k * √m) m ≤ 2 * π * (1 / 10000 * (r₀ * min k r₀)) := by
    have hk0 : 0 < k := by linarith
    rcases le_total k r₀ with h | h
    · rw [min_eq_left h]
      have h1 : min (k * √m) m ≤ k * (4 * r₀) := (min_le_left _ _).trans (by gcongr)
      have h2 : 0 < k * r₀ := by positivity
      nlinarith
    · rw [min_eq_right h]
      have h1 : m = 3 * π * r₀ ^ 2 := by rw [hr2]; field_simp
      have h2 : min (k * √m) m ≤ 3 * π * r₀ ^ 2 := (min_le_right _ _).trans h1.le
      have h3 : 0 < π * r₀ ^ 2 := by positivity
      nlinarith
  by_contra hcon
  push_neg at hcon
  have hPn := P_nonneg U
  have hTn := T_nonneg k U
  have hlim := hT.add hP
  have hPm : P U < 1 / 100000 * m := by
    have := mul_le_mul_of_nonneg_left (min_le_right (k * √m) m) (by norm_num : (0 : ℝ) ≤ 1 / 100000)
    linarith
  have hlim2 : Tendsto (fun n => (∫ x, ‖Av (φ n) x‖ ^ 2) - 272 / 3 * ∫ x, pot (Av (φ n) x)) atTop
      (𝓝 (m - 272 / 3 * P U)) := hM.sub (hP.const_mul _)
  have hlt : 3 / 2 * (π * r₀ ^ 2) < m - 272 / 3 * P U := by
    have : 3 / 2 * (π * r₀ ^ 2) = m / 2 := by rw [hr2]; field_simp
    rw [this]; linarith
  obtain ⟨n, h1, h2⟩ := ((hlim.eventually (gt_mem_nhds (hcon.trans_le key))).and
    (hlim2.eventually (lt_mem_nhds hlt))).exists
  rcases av_dichotomy hk hr1 (φ n) with h | h
  · linarith
  · linarith

end ReyesMath.GC18
