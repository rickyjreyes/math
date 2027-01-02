import MathProofs.FourierShellL2

/-!
# GC14: exponential localization is incompatible with compact Fourier support

If `u ∈ L²(ℝ^d)` (`d ≥ 1`) has `e^{a|x|} u ∈ L²` for some `a > 0` and its Fourier transform vanishes
outside a bounded set (in particular outside a compact annulus), then `u = 0`.
-/

open Filter Topology Set MeasureTheory Complex
open scoped FourierTransform RealInnerProductSpace
namespace ReyesMath.GC14
open Sobolev

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- `u` is exponentially localized in `L²`. -/
def ExpLocalized (u : Rd → ℂ) : Prop :=
  ∃ a > 0, MemLp (fun x => ((Real.exp (a * ‖x‖) : ℝ) : ℂ) * u x) 2 volume

theorem memLp_exp_neg {b : ℝ} (hb : 0 < b) :
    MemLp (fun x : Rd => ((Real.exp (-(b * ‖x‖)) : ℝ) : ℂ)) 2 volume := by
  have hc : Continuous fun x : Rd => ((Real.exp (-(b * ‖x‖)) : ℝ) : ℂ) := by fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ((d + 1).factorial : ℝ) * Real.exp (2 * b) / (2 * b) ^ (d + 1) :=
    ⟨_, rfl⟩
  have h1 : Integrable fun x : Rd => C * (1 + ‖x‖) ^ (-(d + 1 : ℝ)) :=
    (integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul C
  refine h1.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  have hy : 0 < 1 + ‖x‖ := by positivity
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (by positivity), ← Real.exp_nat_mul]
  have h2 := Real.pow_div_factorial_le_exp (x := 2 * b * (1 + ‖x‖)) (by positivity) (d + 1)
  have h3 : (1 + ‖x‖) ^ (-(d + 1 : ℝ)) = ((1 + ‖x‖) ^ (d + 1))⁻¹ := by
    rw [Real.rpow_neg hy.le]
    norm_cast
  rw [h3, hC]
  have h4 : Real.exp ((2 : ℕ) * -(b * ‖x‖)) = Real.exp (2 * b) * (Real.exp (2 * b * (1 + ‖x‖)))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [h4, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity), mul_pow] at h2
  have hE := Real.exp_pos (2 * b * (1 + ‖x‖))
  have hE2 := Real.exp_pos (2 * b)
  have hP : 0 < (1 + ‖x‖) ^ (d + 1) := by positivity
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (2 * b * (1 + ‖x‖)) := ⟨_, rfl⟩
  rw [← he] at h2 hE ⊢
  have h5 : e⁻¹ * (2 * b) ^ (d + 1) ≤ ((d + 1).factorial : ℝ) * ((1 + ‖x‖) ^ (d + 1))⁻¹ := by
    rw [inv_mul_le_iff₀ hE, ← mul_assoc, le_mul_inv_iff₀ hP]
    exact h2
  calc Real.exp (2 * b) * e⁻¹ * (2 * b) ^ (d + 1)
      = Real.exp (2 * b) * (e⁻¹ * (2 * b) ^ (d + 1)) := by ring
    _ ≤ Real.exp (2 * b) * (((d + 1).factorial : ℝ) * ((1 + ‖x‖) ^ (d + 1))⁻¹) := by gcongr
    _ = _ := by ring

/-- Exponential weights below the localization rate are integrable. -/
theorem integrable_weight {u : Rd → ℂ} {a : ℝ}
    (h : MemLp (fun x => ((Real.exp (a * ‖x‖) : ℝ) : ℂ) * u x) 2 volume) {b : ℝ} (hb : b < a) :
    Integrable fun x => Real.exp (b * ‖x‖) * ‖u x‖ := by
  have h1 := (memLp_exp_neg (d := d) (sub_pos.2 hb)).integrable_mul h
  refine h1.norm.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **No exponentially localized function has bounded Fourier support (`L¹` form).** -/
theorem fourier_eq_zero {u : Rd → ℂ} (hm : AEStronglyMeasurable u volume) {b : ℝ} (hb : 0 < b)
    (hi : Integrable fun x => Real.exp (b * ‖x‖) * ‖u x‖) {R : ℝ}
    (hR : ∀ ξ : Rd, R < ‖ξ‖ → 𝓕 u ξ = 0) {ω : Rd} (hω : ‖ω‖ = 1) (s : ℝ) : 𝓕 u (s • ω) = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = b / (4 * Real.pi) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨F, hF⟩ : ∃ F : ℂ → Rd → ℂ, F = fun z x =>
    Complex.exp (((-2 * Real.pi * inner ℝ x ω : ℝ) : ℂ) * z * Complex.I) * u x := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℂ → Rd → ℂ, F' = fun z x =>
    (((-2 * Real.pi * inner ℝ x ω : ℝ) : ℂ) * Complex.I) * F z x := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun z => ∫ x, F z x := ⟨_, rfl⟩
  have hin : ∀ x : Rd, |inner ℝ x ω| ≤ ‖x‖ := fun x => by
    have := abs_real_inner_le_norm x ω
    rwa [hω, mul_one] at this
  have hnorm : ∀ z x, |z.im| ≤ c → ‖F z x‖ ≤ Real.exp (b / 2 * ‖x‖) * ‖u x‖ := by
    intro z x hz
    rw [hF]
    simp only [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have e1 : (((-2 * Real.pi * inner ℝ x ω : ℝ) : ℂ) * z * Complex.I).re =
        2 * Real.pi * inner ℝ x ω * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [e1]
    calc 2 * Real.pi * inner ℝ x ω * z.im ≤ |2 * Real.pi * inner ℝ x ω * z.im| := le_abs_self _
      _ = 2 * Real.pi * (|inner ℝ x ω| * |z.im|) := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; ring
      _ ≤ 2 * Real.pi * (‖x‖ * c) := by
          gcongr
          exact hin x
      _ = b / 2 * ‖x‖ := by rw [hc]; field_simp; ring
  have hmeasF : ∀ z, AEStronglyMeasurable (F z) volume := fun z => by
    rw [hF]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hm
  have hle : ∀ x : Rd, Real.exp (b / 2 * ‖x‖) * ‖u x‖ ≤ Real.exp (b * ‖x‖) * ‖u x‖ := fun x => by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    nlinarith [norm_nonneg x]
  have hintF : ∀ z : ℂ, |z.im| ≤ c → Integrable (F z) := fun z hz =>
    hi.mono' (hmeasF z) (Eventually.of_forall fun x => (hnorm z x hz).trans (hle x))
  have hbound : ∀ z x, |z.im| ≤ c → ‖F' z x‖ ≤ 4 * Real.pi / b * (Real.exp (b * ‖x‖) * ‖u x‖) := by
    intro z x hz
    rw [hF']
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have h1 : |(-2 : ℝ)| * |Real.pi| * |inner ℝ x ω| ≤ 2 * Real.pi * ‖x‖ := by
      rw [abs_of_pos Real.pi_pos]
      norm_num
      gcongr
      exact hin x
    have h2 : b / 2 * ‖x‖ ≤ Real.exp (b / 2 * ‖x‖) := by
      linarith [Real.add_one_le_exp (b / 2 * ‖x‖)]
    have h3 : Real.exp (b * ‖x‖) = Real.exp (b / 2 * ‖x‖) * Real.exp (b / 2 * ‖x‖) := by
      rw [← Real.exp_add]; congr 1; ring
    try rw [abs_mul, abs_mul]
    calc |(-2 : ℝ)| * |Real.pi| * |inner ℝ x ω| * ‖F z x‖
        ≤ 2 * Real.pi * ‖x‖ * (Real.exp (b / 2 * ‖x‖) * ‖u x‖) := by
          gcongr
          exact hnorm z x hz
      _ = 4 * Real.pi / b * ((b / 2 * ‖x‖) * (Real.exp (b / 2 * ‖x‖) * ‖u x‖)) := by
          field_simp; ring
      _ ≤ 4 * Real.pi / b * (Real.exp (b / 2 * ‖x‖) * (Real.exp (b / 2 * ‖x‖) * ‖u x‖)) := by
          gcongr
      _ = _ := by rw [h3]; ring
  have hderiv : ∀ z : ℂ, |z.im| < c → DifferentiableAt ℂ G z := by
    intro z hz
    have hball : ∀ w ∈ Metric.ball z (c - |z.im|), |w.im| ≤ c := fun w hw => by
      rw [Metric.mem_ball, Complex.dist_eq] at hw
      have h1 := Complex.abs_im_le_norm (w - z)
      rw [Complex.sub_im] at h1
      have h2 := abs_sub_abs_le_abs_sub w.im z.im
      linarith
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Rd))
      (F := F) (F' := F') (x₀ := z) (sub_pos.2 hz)
      (Eventually.of_forall hmeasF) (hintF z hz.le)
      (by
        rw [hF']
        exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (hmeasF z))
      (Eventually.of_forall fun x w hw => hbound w x (hball w hw)) (hi.const_mul _)
      (Eventually.of_forall fun x w _ => by
        rw [hF', hF]
        have h1 : HasDerivAt (fun w : ℂ => ((-2 * Real.pi * inner ℝ x ω : ℝ) : ℂ) * w * Complex.I)
            (((-2 * Real.pi * inner ℝ x ω : ℝ) : ℂ) * Complex.I) w := by
          simpa using ((hasDerivAt_id w).const_mul ((-2 * Real.pi * inner ℝ x ω : ℝ) : ℂ)).mul_const
            Complex.I
        convert (h1.cexp).mul_const (u x) using 1
        ring)
    rw [hG]
    exact h.2.differentiableAt
  have hval : ∀ t : ℝ, G (t : ℂ) = 𝓕 u (t • ω) := by
    intro t
    rw [hG, hF, Real.fourierIntegral_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_smul_right, smul_eq_mul]
    congr 2
    push_cast
    ring
  have hopen : IsOpen {z : ℂ | |z.im| < c} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hconv : IsPreconnected {z : ℂ | |z.im| < c} := by
    have : {z : ℂ | |z.im| < c} = Complex.imCLM ⁻¹' (Ioo (-c) c) := by
      ext z; simp [abs_lt]
    rw [this]
    exact ((convex_Ioo (-c) c).is_linear_preimage Complex.imCLM.isLinear).isPreconnected
  have han : AnalyticOnNhd ℂ G {z : ℂ | |z.im| < c} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hderiv z hz).differentiableWithinAt) hopen
  have hz0 : ((|R| + 1 : ℝ) : ℂ) ∈ {z : ℂ | |z.im| < c} := by
    simp only [mem_setOf_eq, Complex.ofReal_im, abs_zero]; exact hc0
  have hfreq : ∃ᶠ z in 𝓝[≠] ((|R| + 1 : ℝ) : ℂ), G z = 0 := by
    have hlim : Tendsto (fun n : ℕ => ((|R| + 1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] ((|R| + 1 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · refine (Complex.continuous_ofReal.tendsto _).comp ?_
        have := (tendsto_const_nhds (x := |R| + 1)).add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using this
      · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine hlim.frequently (Eventually.of_forall fun n => ?_).frequently
    rw [hval]
    refine hR _ ?_
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self R]
  have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero hconv hz0 hfreq
  rw [← hval]
  exact hzero (by simp only [mem_setOf_eq, Complex.ofReal_im, abs_zero]; exact hc0)

/-- **GC14.** For `d ≥ 1`, the only `u ∈ L²(ℝ^d)` that is exponentially localized and whose Fourier
transform is supported in a bounded set is `u = 0`. -/
theorem eq_zero_of_bounded_spectrum [NeZero d] {u : L2 d} (hu : ExpLocalized (u : Rd → ℂ)) {R : ℝ}
    (hR : ∀ᵐ ξ ∂(volume : Measure Rd), R < ‖ξ‖ → (fourierL2 u : Rd → ℂ) ξ = 0) : u = 0 := by
  obtain ⟨a, ha, h⟩ := hu
  have hi := integrable_weight h (b := a / 2) (by linarith)
  have hi0 : Integrable (u : Rd → ℂ) := by
    have := integrable_weight h (b := 0) ha
    simp only [zero_mul, Real.exp_zero, one_mul] at this
    exact (integrable_norm_iff (Lp.aestronglyMeasurable u)).1 this
  have hae := fourierL2_ae_eq_fourier u hi0
  have hcont : Continuous (𝓕 (u : Rd → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hi0
  have hout : ∀ ξ : Rd, R < ‖ξ‖ → 𝓕 (u : Rd → ℂ) ξ = 0 := by
    have hopen : IsOpen {ξ : Rd | R < ‖ξ‖ ∧ 𝓕 (u : Rd → ℂ) ξ ≠ 0} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_ne.preimage hcont)
    have hnull : volume {ξ : Rd | R < ‖ξ‖ ∧ 𝓕 (u : Rd → ℂ) ξ ≠ 0} = 0 := by
      have : ∀ᵐ ξ ∂(volume : Measure Rd), ¬ (R < ‖ξ‖ ∧ 𝓕 (u : Rd → ℂ) ξ ≠ 0) := by
        filter_upwards [hR, hae] with ξ h1 h2 h3
        exact h3.2 (by rw [← h2]; exact h1 h3.1)
      simpa [ae_iff] using this
    intro ξ hξ
    by_contra hne
    have := (hopen.measure_eq_zero_iff (volume : Measure Rd)).1 hnull
    exact (this ▸ (show ξ ∈ {ξ : Rd | R < ‖ξ‖ ∧ 𝓕 (u : Rd → ℂ) ξ ≠ 0} from ⟨hξ, hne⟩) :
      ξ ∈ (∅ : Set Rd))
  have hall : ∀ ξ : Rd, 𝓕 (u : Rd → ℂ) ξ = 0 := by
    intro ξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · have := fourier_eq_zero (Lp.aestronglyMeasurable u) (half_pos ha) hi hout
        (ω := EuclideanSpace.single 0 1) (by simp) 0
      rwa [zero_smul] at this
    · have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
      have := fourier_eq_zero (Lp.aestronglyMeasurable u) (half_pos ha) hi hout
        (ω := ‖ξ‖⁻¹ • ξ) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]) ‖ξ‖
      rwa [smul_smul, mul_inv_cancel₀ hn, one_smul] at this
  have hz : fourierL2 u = 0 := by
    apply Lp.ext
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure Rd)] with ξ h1 h2
    rw [h1, hall, h2]; rfl
  exact (map_eq_zero_iff fourierL2 fourierL2.injective).1 hz

/-- **GC14 for annuli.** No nonzero `u ∈ L²(ℝ^d)` is exponentially localized with Fourier transform
supported in the compact annulus `r ≤ |ξ| ≤ R`; conversely `u = 0` trivially has both properties. -/
theorem annulus_classification [NeZero d] (r R : ℝ) (u : L2 d) :
    (ExpLocalized (u : Rd → ℂ) ∧ ∀ᵐ ξ ∂(volume : Measure Rd),
      ¬ (r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R) → (fourierL2 u : Rd → ℂ) ξ = 0) ↔ u = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact eq_zero_of_bounded_spectrum h1 (R := R) (h2.mono fun ξ h h3 => h fun h4 => by linarith [h4.2])
  · rintro rfl
    have h0 := Lp.coeFn_zero ℂ 2 (volume : Measure Rd)
    refine ⟨⟨1, one_pos, ?_⟩, ?_⟩
    · refine (MemLp.zero (p := 2) (ε := ℂ)).ae_eq ?_
      filter_upwards [h0] with x hx
      rw [hx]; simp
    · rw [map_zero]
      filter_upwards [h0] with ξ hξ _
      rw [hξ]; rfl

end ReyesMath.GC14
