import MathProofs.GC16TubeProfile

/-!
# GC16: fast decay of the pair interaction forces one profile to vanish

If the two interaction integrals `∫ conj(N(u)) v(· + y)` and `∫ N(u) v(· + y)` decay faster than
the free rate `kap`, the product of the Fourier-Laplace transforms of the two sources vanishes
on the complex characteristic quadric. By the identity theorem one factor vanishes on it, and
`IsProfile.eq_zero_of_van` shows that the corresponding profile is zero.
-/

open MeasureTheory Set Filter Topology Complex InnerProductSpace
open scoped FourierTransform ComplexConjugate Convolution
namespace ReyesMath.GC16Tube

local notation "R2" => EuclideanSpace ℝ (Fin 2)

variable {β γ k ν : ℝ}

/-! ### Identity theorem on strips -/

theorem isOpen_strip (Y : ℝ) : IsOpen {z : ℂ | |z.im| < Y} :=
  isOpen_lt (by fun_prop) continuous_const

theorem isPreconnected_strip (Y : ℝ) : IsPreconnected {z : ℂ | |z.im| < Y} := by
  have h : {z : ℂ | |z.im| < Y} = Complex.imLm ⁻¹' Ioo (-Y) Y := by
    ext z; simp [abs_lt]
  rw [h]
  exact ((convex_Ioo (-Y) Y).linear_preimage Complex.imLm).isPreconnected

theorem strip_identity {F : ℂ → ℂ} {Y : ℝ} (hY : 0 < Y)
    (hF : DifferentiableOn ℂ F {z | |z.im| < Y}) {t₀ : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 t₀, F t = 0) :
    ∀ z : ℂ, |z.im| < Y → F z = 0 := by
  have hT : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto t₀).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun h => ht (by simpa using h)
  have hf : ∃ᶠ z in 𝓝[≠] (t₀ : ℂ), F z = 0 :=
    hT.frequently ((h.filter_mono nhdsWithin_le_nhds).frequently)
  exact fun z hz => (hF.analyticOnNhd (isOpen_strip Y)).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (isPreconnected_strip Y) (by simpa using hY) hf hz

/-! ### The characteristic quadric -/

theorem PP_factor (k ν : ℝ) (ζ s : ℂ) : PP (k ^ 2) ν ζ s =
    ((k : ℂ) ^ 2 + ν * I - (2 * Real.pi) ^ 2 * (ζ ^ 2 + s ^ 2)) *
      ((k : ℂ) ^ 2 - ν * I - (2 * Real.pi) ^ 2 * (ζ ^ 2 + s ^ 2)) := by
  unfold PP; push_cast; linear_combination (ν : ℂ) ^ 2 * I_sq

/-- `lam` is one of the four characteristic numbers. -/
def IsChar (k ν : ℝ) (lam : ℂ) : Prop :=
  (2 * Real.pi : ℂ) ^ 2 * lam ^ 2 = (k : ℂ) ^ 2 + ν * I ∨
    (2 * Real.pi : ℂ) ^ 2 * lam ^ 2 = (k : ℂ) ^ 2 - ν * I

theorem IsChar.root {lam : ℂ} (h : IsChar k ν lam) : PP (k ^ 2) ν lam (0 : ℝ) = 0 := by
  rw [PP_factor]
  rcases h with h | h
  · rw [show (k : ℂ) ^ 2 + ν * I - (2 * Real.pi) ^ 2 * (lam ^ 2 + ((0 : ℝ) : ℂ) ^ 2) = 0 by
      push_cast; linear_combination -h, zero_mul]
  · rw [show (k : ℂ) ^ 2 - ν * I - (2 * Real.pi) ^ 2 * (lam ^ 2 + ((0 : ℝ) : ℂ) ^ 2) = 0 by
      push_cast; linear_combination -h, mul_zero]

theorem IsChar.conj {lam : ℂ} (h : IsChar k ν lam) : IsChar k ν (conj lam) := by
  rcases h with h | h
  · right
    have := congrArg (starRingEnd ℂ) h
    simpa [map_mul, map_pow, sub_eq_add_neg, Complex.conj_ofNat] using this
  · left
    have := congrArg (starRingEnd ℂ) h
    simpa [map_mul, map_pow, sub_eq_add_neg, Complex.conj_ofNat] using this

theorem IsChar.im_eq (hν : 0 < ν) {lam : ℂ} (h : IsChar k ν lam) :
    2 * Real.pi * |lam.im| = kap k ν := by
  refine le_antisymm ?_ (root_im hν h.root)
  set X := 2 * Real.pi * lam.re with hX
  set Y := 2 * Real.pi * lam.im with hY
  have hre : X ^ 2 - Y ^ 2 = k ^ 2 := by
    have h2 : ((2 * Real.pi : ℂ) ^ 2 * lam ^ 2).re = X ^ 2 - Y ^ 2 := by
      have : (2 * Real.pi : ℂ) ^ 2 * lam ^ 2 = ((X : ℂ) + Y * I) ^ 2 := by
        rw [hX, hY]; push_cast
        conv_lhs => rw [← Complex.re_add_im lam]
        ring
      rw [this]; simp [pow_two]
    rcases h with h | h <;> rw [h] at h2 <;> rw [← h2] <;> simp [pow_two]
  have him : (2 * (X * Y)) ^ 2 = ν ^ 2 := by
    have h2 : ((2 * Real.pi : ℂ) ^ 2 * lam ^ 2).im = 2 * (X * Y) := by
      have : (2 * Real.pi : ℂ) ^ 2 * lam ^ 2 = ((X : ℂ) + Y * I) ^ 2 := by
        rw [hX, hY]; push_cast
        conv_lhs => rw [← Complex.re_add_im lam]
        ring
      rw [this]; simp [pow_two]; ring
    rcases h with h | h <;> rw [h] at h2 <;> rw [← h2] <;> simp [pow_two]
  have hab : 2 * Real.pi * |lam.im| = |Y| := by
    rw [hY, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [hab]
  have hkp := kap_pos k hν
  have hk := kap_eq k hν
  have key : Y ^ 2 ≤ kap k ν ^ 2 := by
    by_contra! hlt
    have h3 : Y ^ 2 * (Y ^ 2 + k ^ 2) = ν ^ 2 / 4 := by
      rw [show Y ^ 2 + k ^ 2 = X ^ 2 by linarith]; linear_combination him / 4
    have h4 : kap k ν ^ 2 * (kap k ν ^ 2 + k ^ 2) < Y ^ 2 * (Y ^ 2 + k ^ 2) :=
      mul_lt_mul'' hlt (by linarith) (by positivity) (by positivity)
    linarith
  exact abs_le_of_sq_le_sq key hkp.le

theorem im_sq_sum (lam z : ℂ) : (lam * Complex.cos z).im ^ 2 + (lam * Complex.sin z).im ^ 2 =
    lam.im ^ 2 * Real.cosh z.im ^ 2 + lam.re ^ 2 * (Real.cosh z.im ^ 2 - 1) := by
  have h1 : Complex.cos z = ((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ) +
      ((-(Real.sin z.re * Real.sinh z.im) : ℝ) : ℂ) * I := by
    rw [Complex.cos_eq]; push_cast; ring
  have h2 : Complex.sin z = ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
      ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    rw [Complex.sin_eq]; push_cast; ring
  rw [h1, h2]
  simp only [mul_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, I_re, I_im, mul_zero, mul_one,
    zero_mul, sub_zero, add_zero, zero_add]
  have hs := Real.cosh_sq z.im
  have hc := Real.sin_sq_add_cos_sq z.re
  linear_combination (lam.re ^ 2 * Real.sinh z.im ^ 2 + lam.im ^ 2 * Real.cosh z.im ^ 2) * hc -
    lam.re ^ 2 * hs

/-- Uniform strip in the angular variable. -/
theorem exists_strip {lam : ℂ} {κ : ℝ} (b : ℝ)
    (h : (2 * Real.pi) ^ 2 * (lam.im ^ 2 * Real.cosh b ^ 2 + lam.re ^ 2 * (Real.cosh b ^ 2 - 1)) <
      κ ^ 2) :
    ∃ Y : ℝ, |b| < Y ∧ ∀ z : ℂ, |z.im| < Y → (2 * Real.pi) ^ 2 *
      ((lam * Complex.cos z).im ^ 2 + (lam * Complex.sin z).im ^ 2) < κ ^ 2 := by
  set g : ℝ → ℝ := fun b => (2 * Real.pi) ^ 2 *
    (lam.im ^ 2 * Real.cosh b ^ 2 + lam.re ^ 2 * (Real.cosh b ^ 2 - 1)) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hg0 : g |b| < κ ^ 2 := by rw [hg]; simpa [Real.cosh_abs] using h
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hgc continuous_const) |b| hg0
  refine ⟨|b| + δ / 2, by linarith, fun z hz => ?_⟩
  have h1 : g (|b| + δ / 2) < κ ^ 2 := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  refine lt_of_le_of_lt ?_ h1
  rw [im_sq_sum, hg]
  have h2 : Real.cosh z.im ≤ Real.cosh (|b| + δ / 2) := by
    rw [Real.cosh_le_cosh]
    exact hz.le.trans (le_abs_self _)
  have h3 := pow_le_pow_left₀ (Real.cosh_pos z.im).le h2 2
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))) (by positivity)

/-! ### Angular analytic continuation -/

theorem Lap_angle (f : R2 → ℂ) (a z : ℝ) (lam : ℂ) :
    Lap f a (lam * Complex.cos z) (lam * Complex.sin z) = Lap f (a + z) lam 0 := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ker]
  congr 3
  rw [l1, l1, l2, Real.cos_add, Real.sin_add]
  push_cast; ring

/-- Vanishing of the transform on the real circle of the characteristic quadric. -/
def RV (f : R2 → ℂ) (lam : ℂ) : Prop := ∀ a : ℝ, Lap f a lam 0 = 0

theorem differentiableOn_angle {f : R2 → ℂ} {κ a Y : ℝ} {lam : ℂ} (hf : Dec f κ)
    (hm : AEStronglyMeasurable f volume) (hκ : 0 < κ)
    (hY : ∀ z : ℂ, |z.im| < Y → (2 * Real.pi) ^ 2 *
      ((lam * Complex.cos z).im ^ 2 + (lam * Complex.sin z).im ^ 2) < κ ^ 2) :
    DifferentiableOn ℂ (fun z => Lap f a (lam * Complex.cos z) (lam * Complex.sin z))
      {z | |z.im| < Y} := fun z hz =>
  (differentiableAt_Lap_comp hf hm hκ
    ((Complex.differentiable_cos z).const_mul lam) ((Complex.differentiable_sin z).const_mul lam)
    (hY z hz)).differentiableWithinAt

theorem van_of_RV {f : R2 → ℂ} {κ : ℝ} {lam : ℂ} (hf : Dec f κ)
    (hm : AEStronglyMeasurable f volume) (hν : 0 < ν) (hl : IsChar k ν lam)
    (h1 : RV f lam) (h2 : RV f (conj lam)) : Van k ν κ f := by
  intro a ζ s him hP
  have h2π : 0 < 2 * Real.pi := by positivity
  have hκ : 0 < κ := lt_of_le_of_lt (by positivity) him
  -- pick the branch
  obtain ⟨μ, hμ0, hμ, hμv⟩ : ∃ μ : ℂ, μ ≠ 0 ∧ ζ ^ 2 + (s : ℂ) ^ 2 = μ ^ 2 ∧ RV f μ := by
    have hne : ∀ μ : ℂ, IsChar k ν μ → μ ≠ 0 := by
      rintro μ hμ rfl
      have := hμ.im_eq hν
      simp at this
      exact (kap_pos k hν).ne this
    have hπ : ((2 * Real.pi : ℂ)) ^ 2 ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact pow_ne_zero 2 (mul_ne_zero two_ne_zero this)
    have hc := hl.conj
    have hboth : (∃ μ, (2 * Real.pi : ℂ) ^ 2 * μ ^ 2 = (k : ℂ) ^ 2 + ν * I ∧ IsChar k ν μ ∧ RV f μ) ∧
        (∃ μ, (2 * Real.pi : ℂ) ^ 2 * μ ^ 2 = (k : ℂ) ^ 2 - ν * I ∧ IsChar k ν μ ∧ RV f μ) := by
      rcases hl with h | h
      · refine ⟨⟨lam, h, Or.inl h, h1⟩, ⟨conj lam, ?_, hc, h2⟩⟩
        have := congrArg (starRingEnd ℂ) h
        simpa [map_mul, map_pow, sub_eq_add_neg, Complex.conj_ofNat] using this
      · refine ⟨⟨conj lam, ?_, hc, h2⟩, ⟨lam, h, Or.inr h, h1⟩⟩
        have := congrArg (starRingEnd ℂ) h
        simpa [map_mul, map_pow, sub_eq_add_neg, Complex.conj_ofNat] using this
    obtain ⟨⟨μ₁, e1, c1, v1⟩, ⟨μ₂, e2, c2, v2⟩⟩ := hboth
    rw [PP_factor] at hP
    rcases mul_eq_zero.1 hP with h0 | h0
    · refine ⟨μ₁, hne _ c1, ?_, v1⟩
      exact mul_left_cancel₀ hπ (by linear_combination -h0 - e1)
    · refine ⟨μ₂, hne _ c2, ?_, v2⟩
      exact mul_left_cancel₀ hπ (by linear_combination -h0 - e2)
  -- the complex angle
  obtain ⟨z, hz1, hz2⟩ : ∃ z : ℂ, μ * Complex.cos z = ζ ∧ μ * Complex.sin z = s := by
    set w := (ζ + s * I) / μ with hw
    have hprod : w * ((ζ - s * I) / μ) = 1 := by
      rw [hw, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hμ0 hμ0)]
      linear_combination hμ - (s : ℂ) ^ 2 * I_sq
    have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hprod
    have hwi : w⁻¹ = (ζ - s * I) / μ := inv_eq_of_mul_eq_one_right hprod
    refine ⟨-I * Complex.log w, ?_, ?_⟩
    · rw [Complex.cos, show -I * Complex.log w * I = Complex.log w by
        linear_combination -Complex.log w * I_sq,
        show -(-I * Complex.log w) * I = -Complex.log w by
        linear_combination Complex.log w * I_sq, Complex.exp_neg, Complex.exp_log hw0, hwi, hw]
      field_simp; ring
    · rw [Complex.sin, show -I * Complex.log w * I = Complex.log w by
        linear_combination -Complex.log w * I_sq,
        show -(-I * Complex.log w) * I = -Complex.log w by
        linear_combination Complex.log w * I_sq, Complex.exp_neg, Complex.exp_log hw0, hwi, hw]
      field_simp
      linear_combination -2 * (s : ℂ) * I_sq
  have hb : (2 * Real.pi) ^ 2 * (μ.im ^ 2 * Real.cosh z.im ^ 2 +
      μ.re ^ 2 * (Real.cosh z.im ^ 2 - 1)) < κ ^ 2 := by
    rw [← im_sq_sum, hz1, hz2]
    have h3 := pow_lt_pow_left₀ him (by positivity) two_ne_zero
    rw [mul_pow, sq_abs] at h3
    simpa using h3
  obtain ⟨Y, hY, hstrip⟩ := exists_strip z.im hb
  have h0 := strip_identity ((abs_nonneg _).trans_lt hY)
    (differentiableOn_angle (a := a) hf hm hκ hstrip) (t₀ := 0)
    (Eventually.of_forall fun t => by
      change Lap f a (μ * Complex.cos t) (μ * Complex.sin t) = 0
      rw [Lap_angle]; exact hμv _) z hY
  rw [← hz1, ← hz2]; exact h0

theorem RV_or {f g : R2 → ℂ} {κ : ℝ} {lam : ℂ} (hf : Dec f κ) (hg : Dec g κ)
    (hmf : AEStronglyMeasurable f volume) (hmg : AEStronglyMeasurable g volume) (hκ : 0 < κ)
    (hl : 2 * Real.pi * |lam.im| < κ) (h : ∀ a : ℝ, Lap f a lam 0 * Lap g a lam 0 = 0) :
    RV f lam ∨ RV g lam := by
  by_cases hfl : RV f lam
  · exact Or.inl hfl
  right
  unfold RV at hfl; push_neg at hfl
  obtain ⟨a₀, ha₀⟩ := hfl
  have hb : (2 * Real.pi) ^ 2 * (lam.im ^ 2 * Real.cosh 0 ^ 2 +
      lam.re ^ 2 * (Real.cosh 0 ^ 2 - 1)) < κ ^ 2 := by
    have h3 := pow_lt_pow_left₀ hl (by positivity) two_ne_zero
    rw [mul_pow, sq_abs] at h3
    simpa using h3
  obtain ⟨Y, hY, hstrip⟩ := exists_strip 0 hb
  have hY0 : 0 < Y := by simpa using hY
  have dF := differentiableOn_angle (a := 0) hf hmf hκ hstrip
  have dG := differentiableOn_angle (a := 0) hg hmg hκ hstrip
  have cF : ContinuousAt (fun t : ℝ => Lap f 0 (lam * Complex.cos t) (lam * Complex.sin t)) a₀ :=
    ContinuousAt.comp (f := fun t : ℝ => (t : ℂ))
      (g := fun z : ℂ => Lap f 0 (lam * Complex.cos z) (lam * Complex.sin z))
      ((dF.differentiableAt ((isOpen_strip Y).mem_nhds (by simpa using hY0))).continuousAt)
      Complex.continuous_ofReal.continuousAt
  have hne : ∀ᶠ t : ℝ in 𝓝 a₀, Lap f 0 (lam * Complex.cos t) (lam * Complex.sin t) ≠ 0 := by
    refine cF.eventually_ne ?_
    rw [Lap_angle, zero_add]; exact ha₀
  have hG0 := strip_identity hY0 dG (t₀ := a₀) (by
    filter_upwards [hne] with t ht
    have h1 := h t
    rw [Lap_angle, zero_add] at ht ⊢
    exact (mul_eq_zero.1 h1).resolve_left ht)
  intro a
  have h1 := hG0 (a : ℂ) (by simpa using hY0)
  change Lap g 0 (lam * Complex.cos a) (lam * Complex.sin a) = 0 at h1
  rwa [Lap_angle, zero_add] at h1

/-! ### The interaction integral -/

/-- `𝓕(f ⋆ g) = 𝓕f · 𝓕g` for integrable functions. -/
theorem fourier_conv {f g : R2 → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : R2) :
    𝓕 (fun y => ∫ x, f x * g (y - x)) ξ = 𝓕 f ξ * 𝓕 g ξ := by
  set e : R2 → ℂ := fun x => cexp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * I) with he
  have hec : Continuous e := by rw [he]; fun_prop
  have hen : ∀ x, ‖e x‖ = 1 := fun x => by rw [he]; exact Complex.norm_exp_ofReal_mul_I _
  have hmul : ∀ {h : R2 → ℂ}, Integrable h → Integrable fun x => e x * h x := fun hh =>
    hh.norm.mono' (hec.aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_mul, hen, one_mul])
  have hF : ∀ h : R2 → ℂ, 𝓕 h ξ = ∫ x, e x * h x := by
    intro h
    rw [Real.fourierIntegral_eq']
    rfl
  have hc := integral_convolution (L := ContinuousLinearMap.mul ℝ ℂ) (μ := (volume : Measure R2))
    (ν := (volume : Measure R2)) (hmul hf) (hmul hg)
  rw [hF, hF, hF]
  rw [ContinuousLinearMap.mul_apply'] at hc
  rw [← hc]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [convolution_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  have hadd : e y = e x * e (y - x) := by
    rw [he]; simp only
    rw [← Complex.exp_add]
    congr 1
    rw [inner_sub_left]; push_cast; ring
  rw [hadd]; ring

theorem conv_measurable {f g : R2 → ℂ} (hf : Integrable f) (hg : Integrable g) :
    AEStronglyMeasurable (fun y => ∫ x, f x * g (y - x)) volume := by
  have h := hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hg
  exact h.aestronglyMeasurable

theorem IsProfile.integrable (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hν : 0 < ν) {v : R2 → ℂ}
    (hv : IsProfile β γ k ν v) : Integrable v := by
  have hk := kap_pos k hν
  exact (hv.decay_below_kap hβ hγ hν (κ := kap k ν / 2) (by linarith)).integrable
    hv.cont.aestronglyMeasurable (by positivity)

/-- The transform of a profile is the transform of its source over the symbol. -/
theorem IsProfile.fourier_eq (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hν : 0 < ν) {v : R2 → ℂ}
    (hv : IsProfile β γ k ν v) (ξ : R2) :
    𝓕 v ξ = 𝓕 (fun x => nl β γ (v x)) ξ / (sym k ν ξ : ℂ) := by
  have hsrc := hv.source_integrable hβ hγ
  have hc := fourier_continuous hsrc
  set g : R2 → ℂ := fun ξ => 𝓕 (fun x => nl β γ (v x)) ξ / (sym k ν ξ : ℂ) with hg
  have hgc : Continuous g := hc.div (Complex.continuous_ofReal.comp (sym_continuous k ν))
    fun ξ => by exact_mod_cast (sym_pos k hν ξ).ne'
  have hgi : Integrable g := integrable_div_sym k hν hc (fun ξ => norm_fourier_le ξ)
  have hinv : v = 𝓕⁻ g := hv.eq
  have hFg : Integrable (𝓕 g) := by
    have h1 : 𝓕 g = fun x => v (-x) := by
      funext x
      rw [hinv, Real.fourierIntegralInv_eq_fourierIntegral_neg, neg_neg]
    rw [h1]
    exact (hv.integrable hβ hγ hν).comp_neg
  have := hgc.fourier_inversion_inv hgi hFg
  rw [← hinv] at this
  exact congrFun this ξ

/-- **Product vanishing.** -/
theorem product_zero (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hν : 0 < ν) {f v : R2 → ℂ} {κ : ℝ}
    (hκ : kap k ν < κ) (hf : Dec f κ) (hmf : AEStronglyMeasurable f volume)
    (hv : IsProfile β γ k ν v) (hs : Dec (fun x => nl β γ (v x)) κ)
    (hJ : Dec (fun y => ∫ x, f x * v (y - x)) κ) {lam : ℂ} (hl : IsChar k ν lam) (a : ℝ) :
    Lap f a lam 0 * Lap (fun x => nl β γ (v x)) a lam 0 = 0 := by
  have h2π : 0 < 2 * Real.pi := by positivity
  have hκ0 : 0 < κ := (kap_pos k hν).trans hκ
  have hfi := hf.integrable hmf hκ0
  have hvi := hv.integrable hβ hγ hν
  have hmJ := conv_measurable hfi hvi
  set J : R2 → ℂ := fun y => ∫ x, f x * v (y - x) with hJdef
  set Y := κ / (2 * Real.pi) with hY
  have hY0 : 0 < Y := by positivity
  have hdiff : ∀ {h : R2 → ℂ}, Dec h κ → AEStronglyMeasurable h volume →
      DifferentiableOn ℂ (fun z => Lap h a z 0) {z | |z.im| < Y} := by
    intro h hh hm z hz
    refine (differentiableAt_Lap_comp hh hm hκ0 (α := fun z => z) (β := fun _ => (0 : ℂ))
      differentiableAt_id (differentiableAt_const _) ?_).differentiableWithinAt
    have h1 : 2 * Real.pi * |z.im| < κ := by
      have := (lt_div_iff₀ h2π).1 (show |z.im| < κ / (2 * Real.pi) from hz); linarith
    have h2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    rw [mul_pow, sq_abs] at h2
    simpa using h2
  have hP : Differentiable ℂ fun z => PP (k ^ 2) ν z (0 : ℝ) := fun z =>
    (hasDerivAt_PP (k ^ 2) ν _ z).differentiableAt
  have hid := strip_identity hY0
    (F := fun z => PP (k ^ 2) ν z (0 : ℝ) * Lap J a z 0 -
      Lap f a z 0 * Lap (fun x => nl β γ (v x)) a z 0)
    ((hP.differentiableOn.mul (hdiff hJ hmJ)).sub
      ((hdiff hf hmf).mul (hdiff hs hv.source_measurable))) (t₀ := 0)
    (Eventually.of_forall fun t => by
      have e : ∀ h : R2 → ℂ, Lap h a t 0 = 𝓕 h (frame a (t, 0)) := fun h => by
        have := Lap_ofReal h a t 0; simpa using this
      change PP (k ^ 2) ν t (0 : ℝ) * Lap J a t 0 -
        Lap f a t 0 * Lap (fun x => nl β γ (v x)) a t 0 = 0
      have hs0 : (sym k ν (frame a (t, 0)) : ℂ) ≠ 0 := by exact_mod_cast (sym_pos k hν _).ne'
      rw [e, e, e, PP_real k ν a, hJdef, fourier_conv hfi hvi, hv.fourier_eq hβ hγ hν]
      field_simp
      ring)
  have hlY : |lam.im| < Y := by
    rw [hY, lt_div_iff₀ h2π]; have := hl.im_eq hν; linarith
  have := hid lam hlY
  simp only at this
  rw [hl.root, zero_mul, zero_sub, neg_eq_zero] at this
  exact this

/-! ### Reflection and conjugation of transforms -/

theorem l1_neg (a : ℝ) (x : R2) : l1 a (-x) = -l1 a x := by simp [l1]; ring

theorem l1_add_pi (a : ℝ) (x : R2) : l1 (a + Real.pi) x = -l1 a x := by
  simp [l1, Real.cos_add_pi, Real.sin_add_pi]; ring

theorem Lap_reflect (f : R2 → ℂ) (a : ℝ) (lam : ℂ) :
    Lap (fun x => f (-x)) a lam 0 = Lap f (a + Real.pi) lam 0 := by
  rw [Lap, Lap, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ker, neg_neg, l1_neg, l1_add_pi, zero_mul, add_zero]

theorem Lap_conj_reflect (f : R2 → ℂ) (a : ℝ) (lam : ℂ) :
    Lap (fun x => conj (f (-x))) a lam 0 = conj (Lap f a (conj lam) 0) := by
  rw [Lap, Lap, ← integral_neg_eq_self, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ker, neg_neg, l1_neg, zero_mul, add_zero, map_mul, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofNat]

theorem Dec.comp_neg {f : R2 → ℂ} {κ : ℝ} (h : Dec f κ) : Dec (fun x => f (-x)) κ := by
  obtain ⟨C, hC, hf⟩ := h
  exact ⟨C, hC, fun x => by simpa using hf (-x)⟩

theorem Dec.conj {f : R2 → ℂ} {κ : ℝ} (h : Dec f κ) : Dec (fun x => conj (f x)) κ := by
  obtain ⟨C, hC, hf⟩ := h
  exact ⟨C, hC, fun x => by simpa using hf x⟩

/-- **One profile of the pair vanishes.** -/
theorem pair_zero (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hν : 0 < ν) {u v : R2 → ℂ}
    (hu : IsProfile β γ k ν u) (hv : IsProfile β γ k ν v) {κ : ℝ} (hκ : kap k ν < κ)
    (h1 : Dec (fun y => ∫ x, conj (nl β γ (u x)) * v (x + y)) κ)
    (h2 : Dec (fun y => ∫ x, nl β γ (u x) * v (x + y)) κ) :
    (∀ x, u x = 0) ∨ (∀ x, v x = 0) := by
  have hkp := kap_pos k hν
  -- a common rate above `kap`
  set κ₁ := min κ (2 * kap k ν) with hκ₁
  have hκ₁k : kap k ν < κ₁ := lt_min hκ (by linarith)
  have hκ₁0 : 0 < κ₁ := hkp.trans hκ₁k
  have hsu : Dec (fun x => nl β γ (u x)) κ₁ :=
    (hu.source_dec hβ hγ (hu.decay_below_kap hβ hγ hν (κ := 2 / 3 * kap k ν) (by linarith))).mono
      ((min_le_right _ _).trans (by linarith))
  have hsv : Dec (fun x => nl β γ (v x)) κ₁ :=
    (hv.source_dec hβ hγ (hv.decay_below_kap hβ hγ hν (κ := 2 / 3 * kap k ν) (by linarith))).mono
      ((min_le_right _ _).trans (by linarith))
  have hmu : Continuous fun x => nl β γ (u x) := (nl_continuous β γ).comp hu.cont
  -- a characteristic number
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ, IsChar k ν lam := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((k : ℂ) ^ 2 + ν * I) (n := 2) (by norm_num)
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    refine ⟨w / (2 * Real.pi), Or.inl ?_⟩
    rw [div_pow, hw]; field_simp
  set fu : R2 → ℂ := fun x => nl β γ (u x) with hfu
  set fv : R2 → ℂ := fun x => nl β γ (v x) with hfv
  have hr1 : Dec (fun x => conj (fu (-x))) κ₁ := hsu.comp_neg.conj
  have hr2 : Dec (fun x => fu (-x)) κ₁ := hsu.comp_neg
  have hmr2 : Continuous fun x => fu (-x) := hmu.comp continuous_neg
  have hmr1 : Continuous fun x => conj (fu (-x)) := Complex.continuous_conj.comp hmr2
  have hJ1 : Dec (fun y => ∫ x, conj (fu (-x)) * v (y - x)) κ₁ := by
    have e : (fun y => ∫ x, conj (fu (-x)) * v (y - x)) =
        fun y => ∫ x, conj (nl β γ (u x)) * v (x + y) := by
      funext y
      rw [← integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [neg_neg, sub_neg_eq_add, hfu, add_comm y x]
    rw [e]; exact h1.mono (min_le_left _ _)
  have hJ2 : Dec (fun y => ∫ x, fu (-x) * v (y - x)) κ₁ := by
    have e : (fun y => ∫ x, fu (-x) * v (y - x)) = fun y => ∫ x, nl β γ (u x) * v (x + y) := by
      funext y
      rw [← integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [neg_neg, sub_neg_eq_add, hfu, add_comm y x]
    rw [e]; exact h2.mono (min_le_left _ _)
  have main : ∀ μ : ℂ, IsChar k ν μ → ¬ RV fv μ → RV fu (conj μ) ∧ RV fu μ := by
    intro μ hμ hn
    have hμκ : 2 * Real.pi * |μ.im| < κ₁ := by rw [hμ.im_eq hν]; exact hκ₁k
    have c1 := (RV_or hr1 hsv hmr1.aestronglyMeasurable hv.source_measurable hκ₁0 hμκ
      (product_zero hβ hγ hν hκ₁k hr1 hmr1.aestronglyMeasurable hv hsv hJ1 hμ)).resolve_right hn
    have c2 := (RV_or hr2 hsv hmr2.aestronglyMeasurable hv.source_measurable hκ₁0 hμκ
      (product_zero hβ hγ hν hκ₁k hr2 hmr2.aestronglyMeasurable hv hsv hJ2 hμ)).resolve_right hn
    constructor
    · intro a
      have := c1 a
      rw [Lap_conj_reflect] at this
      simpa using this
    · intro a
      have := c2 (a - Real.pi)
      rwa [Lap_reflect, sub_add_cancel] at this
  have fin : ∀ {w : R2 → ℂ}, IsProfile β γ k ν w → RV (fun x => nl β γ (w x)) lam →
      RV (fun x => nl β γ (w x)) (conj lam) → ∀ x, w x = 0 := fun hw a1 a2 =>
    hw.eq_zero_of_van hβ hγ hν fun κ' hd => van_of_RV hd hw.source_measurable hν hlam a1 a2
  by_cases c : RV fv lam
  · by_cases c' : RV fv (conj lam)
    · exact Or.inr (fin hv c c')
    · obtain ⟨a1, a2⟩ := main _ hlam.conj c'
      rw [Complex.conj_conj] at a1
      exact Or.inl (fin hu a1 a2)
  · obtain ⟨a1, a2⟩ := main _ hlam c
    exact Or.inl (fin hu a2 a1)

end ReyesMath.GC16Tube
