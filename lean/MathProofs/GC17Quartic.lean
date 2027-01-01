import MathProofs.GC16MinimizerProfile

/-!
# GC17: replacing a Fourier transform by its modulus does not decrease the quartic norm

`∫ |𝓕⁻ f|⁴ ≤ ∫ |𝓕⁻ |f||⁴` for integrable `f` on `ℝ²` with both quartic norms finite.
-/

open Filter Topology Set MeasureTheory
open scoped FourierTransform RealInnerProductSpace Real
namespace ReyesMath.GC17Quartic
open Sobolev GC16Tube GC16EulerLagrange

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- The character `e(x·ξ)`. -/
noncomputable def ch (x ξ : R2) : ℂ := Complex.exp (((2 * π * inner ℝ ξ x : ℝ) : ℂ) * Complex.I)

theorem norm_ch (x ξ : R2) : ‖ch x ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ch_add (x ξ η : R2) : ch x (ξ + η) = ch x ξ * ch x η := by
  rw [ch, ch, ch, ← Complex.exp_add, inner_add_left]
  congr 1
  push_cast; ring

theorem ch_neg (x ξ : R2) : ch x (-ξ) = (starRingEnd ℂ) (ch x ξ) := by
  rw [ch, ch, ← Complex.exp_conj, inner_neg_left]
  congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

theorem continuous_ch : Continuous fun p : R2 × R2 => ch p.1 p.2 := by unfold ch; fun_prop

theorem fourierInv_eq_ch (f : R2 → ℂ) (x : R2) : 𝓕⁻ f x = ∫ ξ, ch x ξ * f ξ := by
  rw [Real.fourierIntegralInv_eq']
  exact integral_congr_ae (Eventually.of_forall fun ξ => by simp only [smul_eq_mul, ch])

/-- The four-fold density. -/
noncomputable def f4 (f : R2 → ℂ) (p : (R2 × R2) × (R2 × R2)) : ℂ :=
  f p.1.1 * f p.1.2 * (starRingEnd ℂ) (f p.2.1 * f p.2.2)

/-- The total frequency. -/
noncomputable def fr (p : (R2 × R2) × (R2 × R2)) : R2 := p.1.1 + p.1.2 - (p.2.1 + p.2.2)

theorem integrable_f4 {f : R2 → ℂ} (hf : Integrable f) : Integrable (f4 f) := by
  have h1 : Integrable fun p : R2 × R2 => f p.1 * f p.2 := hf.mul_prod hf
  have h2 : Integrable fun p : R2 × R2 => (starRingEnd ℂ) (f p.1 * f p.2) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h1
  exact h1.mul_prod h2

theorem norm_f4 (f : R2 → ℂ) (p : (R2 × R2) × (R2 × R2)) :
    ‖f4 f p‖ = ‖f p.1.1‖ * ‖f p.1.2‖ * (‖f p.2.1‖ * ‖f p.2.2‖) := by
  simp only [f4, norm_mul, RCLike.norm_conj]

/-- The quartic modulus as a four-fold Fourier integral. -/
theorem quartic_eq (f : R2 → ℂ) (x : R2) :
    ((‖𝓕⁻ f x‖ ^ 4 : ℝ) : ℂ) = ∫ p, ch x (fr p) * f4 f p := by
  have h1 : ∫ p : R2 × R2, (ch x p.1 * f p.1) * (ch x p.2 * f p.2) = 𝓕⁻ f x * 𝓕⁻ f x := by
    rw [fourierInv_eq_ch]
    exact integral_prod_mul (fun ξ => ch x ξ * f ξ) (fun ξ => ch x ξ * f ξ)
  have h2 : ∫ p : R2 × R2, (starRingEnd ℂ) ((ch x p.1 * f p.1) * (ch x p.2 * f p.2)) =
      (starRingEnd ℂ) (𝓕⁻ f x * 𝓕⁻ f x) := by rw [integral_conj, h1]
  have h3 := integral_prod_mul (μ := (volume : Measure (R2 × R2))) (ν := (volume : Measure (R2 × R2)))
    (fun p : R2 × R2 => (ch x p.1 * f p.1) * (ch x p.2 * f p.2))
    (fun p : R2 × R2 => (starRingEnd ℂ) ((ch x p.1 * f p.1) * (ch x p.2 * f p.2)))
  rw [h1, h2] at h3
  have h4 : ((‖𝓕⁻ f x‖ ^ 4 : ℝ) : ℂ) = 𝓕⁻ f x * 𝓕⁻ f x * (starRingEnd ℂ) (𝓕⁻ f x * 𝓕⁻ f x) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul]
    push_cast; ring
  rw [h4, ← h3]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [f4, fr, map_mul]
  rw [sub_eq_add_neg, ch_add, ch_add, ch_neg, ch_add, map_mul]
  ring

/-- The Gaussian weight and its Fourier integral. -/
noncomputable def gw (ε : ℝ) (x : R2) : ℂ := Complex.exp (-((ε : ℂ)) * ‖x‖ ^ 2)

theorem gw_eq (ε : ℝ) (x : R2) : gw ε x = ((Real.exp (-ε * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  rw [gw]; push_cast; rfl

theorem integrable_gw {ε : ℝ} (hε : 0 < ε) : Integrable (gw ε) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R2) (b := (ε : ℂ))
    (by simpa using hε) 0 0
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [gw]

/-- The transform of a Gaussian is a nonnegative real number. -/
theorem gauss_nonneg {ε : ℝ} (hε : 0 < ε) (ζ : R2) :
    ∃ r : ℝ, 0 ≤ r ∧ ∫ x, gw ε x * ch x ζ = r := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := R2) (b := (ε : ℂ))
    (by simpa using hε) (2 * π * Complex.I) ζ
  refine ⟨(π / ε) * Real.exp (-(π ^ 2 * ‖ζ‖ ^ 2 / ε)), by positivity, ?_⟩
  have h1 : ∫ x, gw ε x * ch x ζ =
      ∫ v : R2, Complex.exp (-(ε : ℂ) * ‖v‖ ^ 2 + 2 * π * Complex.I * inner ℝ ζ v) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [gw, ch]
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  rw [h1, h, finrank_euclideanSpace_fin]
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h2 : ((π : ℂ) / (ε : ℂ)) ^ (((2 : ℕ) : ℂ) / 2) = π / ε := by
    rw [show (((2 : ℕ) : ℂ) / 2) = 1 by norm_num, Complex.cpow_one]
  rw [h2]
  push_cast
  congr 2
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp
  linear_combination (4 * (‖ζ‖ : ℂ) ^ 2) * hI

/-- Fubini with a bounded kernel. -/
theorem swap_kernel {X P : Type*} [MeasurableSpace X] [MeasurableSpace P] {μ : Measure X}
    {ν : Measure P} [SFinite μ] [SFinite ν] {g : X → ℂ} {F : P → ℂ} {c : X → P → ℂ}
    (hg : Integrable g μ) (hF : Integrable F ν)
    (hc : AEStronglyMeasurable (fun z : X × P => c z.1 z.2) (μ.prod ν)) (hb : ∀ x p, ‖c x p‖ ≤ 1) :
    ∫ x, g x * ∫ p, c x p * F p ∂ν ∂μ = ∫ p, F p * ∫ x, g x * c x p ∂μ ∂ν := by
  have h1 : Integrable (fun z : X × P => g z.1 * F z.2) (μ.prod ν) := hg.mul_prod hF
  have h2 := h1.bdd_mul' (c := 1) hc (Eventually.of_forall fun z => hb _ _)
  have hint : Integrable (Function.uncurry fun x p => g x * (c x p * F p)) (μ.prod ν) := by
    refine h2.congr (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry]; ring
  have h3 := integral_integral_swap hint
  calc ∫ x, g x * ∫ p, c x p * F p ∂ν ∂μ = ∫ x, ∫ p, g x * (c x p * F p) ∂ν ∂μ := by
        simp_rw [integral_const_mul]
    _ = ∫ p, ∫ x, g x * (c x p * F p) ∂μ ∂ν := h3
    _ = ∫ p, F p * ∫ x, g x * c x p ∂μ ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only; ring

theorem measurable_ch_comp {P : Type*} [MeasurableSpace P] {g : P → R2} (hg : Measurable g) :
    Measurable fun z : R2 × P => ch z.1 (g z.2) := by
  have h1 : Measurable fun z : R2 × P => inner ℝ (g z.2) z.1 :=
    (hg.comp measurable_snd).inner measurable_fst
  have h2 : Measurable fun z : R2 × P => ((2 * π * inner ℝ (g z.2) z.1 : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (h1.const_mul (2 * π))
  exact Complex.measurable_exp.comp (h2.mul_const Complex.I)

theorem measurable_add_sub {P : Type*} [MeasurableSpace P] {a b c d : P → R2} (ha : Measurable a)
    (hb : Measurable b) (hc : Measurable c) (hd : Measurable d) :
    Measurable fun p => a p + b p - (c p + d p) := (ha.add hb).sub (hc.add hd)

theorem measurable_fr : Measurable fr :=
  measurable_add_sub (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

/-- The Gaussian regularization as a four-fold integral. -/
theorem regularized_eq {f : R2 → ℂ} (hf : Integrable f) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, gw ε x * ((‖𝓕⁻ f x‖ ^ 4 : ℝ) : ℂ) = ∫ p, f4 f p * ∫ x, gw ε x * ch x (fr p) := by
  have h1 : ∫ x, gw ε x * ((‖𝓕⁻ f x‖ ^ 4 : ℝ) : ℂ) =
      ∫ x, gw ε x * ∫ p, ch x (fr p) * f4 f p := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [quartic_eq f x]
  rw [h1]
  exact swap_kernel (integrable_gw hε) (integrable_f4 hf) (measurable_ch_comp measurable_fr).aestronglyMeasurable
    fun x p => (norm_ch _ _).le

theorem regularized_le {f : R2 → ℂ} (hf : Integrable f) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, Real.exp (-ε * ‖x‖ ^ 2) * ‖𝓕⁻ f x‖ ^ 4 ≤
      ∫ x, Real.exp (-ε * ‖x‖ ^ 2) * ‖𝓕⁻ (fun ξ => ((‖f ξ‖ : ℝ) : ℂ)) x‖ ^ 4 := by
  choose r hr0 hr using gauss_nonneg hε
  have key : ∀ {g : R2 → ℂ}, Integrable g →
      ((∫ x, Real.exp (-ε * ‖x‖ ^ 2) * ‖𝓕⁻ g x‖ ^ 4 : ℝ) : ℂ) = ∫ p, f4 g p * (r (fr p) : ℂ) := by
    intro g hg
    have h := regularized_eq hg hε
    simp_rw [hr] at h
    rw [← h, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; rw [gw_eq]; push_cast; ring
  have hg : Integrable fun ξ => ((‖f ξ‖ : ℝ) : ℂ) := hf.norm.ofReal
  have h1 := key hf
  have h2 := key hg
  have hpos : 0 ≤ ∫ x, Real.exp (-ε * ‖x‖ ^ 2) * ‖𝓕⁻ f x‖ ^ 4 :=
    integral_nonneg fun x => by positivity
  have h3 : ∫ p, f4 (fun ξ => ((‖f ξ‖ : ℝ) : ℂ)) p * (r (fr p) : ℂ) =
      ((∫ p, ‖f4 f p‖ * r (fr p) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only
    rw [norm_f4, f4, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast; ring
  rw [h3] at h2
  have h4 := Complex.ofReal_injective h2
  rw [h4]
  calc ∫ x, Real.exp (-ε * ‖x‖ ^ 2) * ‖𝓕⁻ f x‖ ^ 4
      = ‖((∫ x, Real.exp (-ε * ‖x‖ ^ 2) * ‖𝓕⁻ f x‖ ^ 4 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hpos]
    _ ≤ ∫ p, ‖f4 f p * (r (fr p) : ℂ)‖ := by rw [h1]; exact norm_integral_le_integral_norm _
    _ = ∫ p, ‖f4 f p‖ * r (fr p) := by
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr0 _)]

theorem tendsto_regularized {h : R2 → ℝ} (hh : Integrable h) :
    Tendsto (fun n : ℕ => ∫ x, Real.exp (-(1 / ((n : ℝ) + 1)) * ‖x‖ ^ 2) * h x) atTop
      (𝓝 (∫ x, h x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖h x‖) (fun n => ?_) hh.norm
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hh.aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ 1 / ((n : ℝ) + 1) * ‖x‖ ^ 2 := by positivity
    linarith
  · have h1 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1)) * ‖x‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).neg.mul_const (‖x‖ ^ 2)
    have h2 := ((Real.continuous_exp.tendsto 0).comp h1).mul_const (h x)
    simpa using h2

/-- **Quartic monotonicity under `f ↦ |f|` on the Fourier side.** -/
theorem quartic_le {f : R2 → ℂ} (hf : Integrable f) (h1 : Integrable fun x => ‖𝓕⁻ f x‖ ^ 4)
    (h2 : Integrable fun x => ‖𝓕⁻ (fun ξ => ((‖f ξ‖ : ℝ) : ℂ)) x‖ ^ 4) :
    ∫ x, ‖𝓕⁻ f x‖ ^ 4 ≤ ∫ x, ‖𝓕⁻ (fun ξ => ((‖f ξ‖ : ℝ) : ℂ)) x‖ ^ 4 :=
  le_of_tendsto_of_tendsto' (tendsto_regularized h1) (tendsto_regularized h2)
    fun n => regularized_le hf (by positivity)

end ReyesMath.GC17Quartic
