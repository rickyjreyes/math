import MathProofs.GC03Chain

/-!
# Mollification

Pointwise mollification of locally integrable functions, its convergence, its effect on local
difference quotients, and the pairing of `(-Δ)^p f` with mollifiers.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal Convolution
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The bump of radius `1/(n+1)`. -/
def bn (d n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply one_div_lt_one_div_of_lt <;> [positivity; (have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)]

/-- The normalized mollifier. -/
def rn (n : ℕ) (x : Rd) : ℝ := (bn d n).normed volume x

theorem rn_nonneg (n : ℕ) (x : Rd) : 0 ≤ rn n x := (bn d n).nonneg_normed x

theorem rn_neg (n : ℕ) (x : Rd) : rn n (-x) = rn n x := (bn d n).normed_neg x

theorem rn_smooth (n : ℕ) : ContDiff ℝ ∞ (rn (d := d) n) := (bn d n).contDiff_normed

theorem rn_cs (n : ℕ) : HasCompactSupport (rn (d := d) n) := (bn d n).hasCompactSupport_normed

theorem rn_int (n : ℕ) : Integrable (rn (d := d) n) := (bn d n).integrable_normed

theorem rn_integral (n : ℕ) : ∫ x : Rd, rn n x = 1 := (bn d n).integral_normed

theorem rn_zero (n : ℕ) {x : Rd} (hx : 1 ≤ ‖x‖) : rn n x = 0 := by
  by_contra h
  have h1 : x ∈ Function.support ((bn d n).normed volume) := h
  rw [(bn d n).support_normed_eq, mem_ball_zero_iff] at h1
  have h2 : (bn d n).rOut ≤ 1 := by
    show 1 / ((n : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  linarith

theorem rn_bdd (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x : Rd, rn n x ≤ C := by
  obtain ⟨C, hC⟩ := (rn_smooth (d := d) n).continuous.bounded_above_of_compact_support (rn_cs n)
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun x => (le_abs_self _).trans (hC x)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mollification of `g`. -/
def mo (n : ℕ) (g : Rd → E) (x : Rd) : E := ∫ y, rn n (y - x) • g y

theorem mo_eq (n : ℕ) (g : Rd → E) :
    mo n g = (bn d n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  funext x
  rw [mo, convolution_eq_swap]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.lsmul_apply]
  rw [← rn_neg, neg_sub]; rfl

theorem mo_smooth [CompleteSpace E] (n : ℕ) {g : Rd → E} (hg : LocallyIntegrable g volume) :
    ContDiff ℝ ∞ (mo n g) := by
  rw [mo_eq]
  exact (rn_cs n).contDiff_convolution_left _ (rn_smooth n) hg

theorem mo_tendsto [CompleteSpace E] {g : Rd → E} (hg : LocallyIntegrable g volume) :
    ∀ᵐ x : Rd, Tendsto (fun n => mo n g x) atTop (𝓝 (g x)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure Rd))
    (φ := fun n : ℕ => bn d n) (l := atTop) (K := 2) (g := g)
    (by exact tendsto_one_div_add_atTop_nhds_zero_nat) (Eventually.of_forall fun n => by
      show 1 / ((n : ℝ) + 1) ≤ 2 * (1 / (2 * ((n : ℝ) + 1)))
      refine le_of_eq ?_
      field_simp) hg
  filter_upwards [h] with x hx
  refine hx.congr fun n => ?_
  rw [mo_eq]

theorem mo_slice (n : ℕ) {g : Rd → E} (hg : LocallyIntegrable g volume) (x : Rd) :
    Integrable fun y => rn n (y - x) • g y := by
  refine hg.integrable_smul_left_of_hasCompactSupport
    ((rn_smooth n).continuous.comp (continuous_id.sub continuous_const)) ?_
  exact (rn_cs n).comp_homeomorph (Homeomorph.subRight x)

theorem mo_congr_ball (n : ℕ) {g h : Rd → E} {R : ℝ} (hgh : ∀ y ∈ Metric.ball (0 : Rd) (R + 1), g y = h y)
    {x : Rd} (hx : x ∈ Metric.ball (0 : Rd) R) : mo n g x = mo n h x := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  by_cases hy : 1 ≤ ‖y - x‖
  · rw [rn_zero n hy, zero_smul, zero_smul]
  · rw [hgh]
    rw [mem_ball_zero_iff] at hx ⊢
    have := norm_add_le (y - x) x
    rw [sub_add_cancel] at this
    linarith [not_le.1 hy]

theorem norm_mo_le (n : ℕ) (g : Rd → E) (x : Rd) : ‖mo n g x‖ ≤ mo n (fun y => ‖g y‖) x := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [norm_smul, Real.norm_of_nonneg (rn_nonneg n _), smul_eq_mul]

theorem mo_integrable (n : ℕ) {k : Rd → ℝ} (hk : Integrable k) :
    Integrable (mo n k) ∧ ∫ x, mo n k x = ∫ x, k x := by
  have h1 := Integrable.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (μ := (volume : Measure Rd))
    (rn_int n) hk
  have h2 := integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (μ := (volume : Measure Rd))
    (ν := (volume : Measure Rd)) (rn_int n) hk
  rw [mo_eq]
  refine ⟨h1, h2.trans ?_⟩
  rw [rn_integral]; simp

theorem locInt_L2 (f : L2 d) : LocallyIntegrable (f : Rd → ℂ) volume :=
  (Lp.memLp f).locallyIntegrable (by norm_num)

theorem locInt_indicator {k : Rd → E} {R : ℝ} (hk : IntegrableOn k (Metric.ball 0 R)) :
    Integrable ((Metric.ball (0 : Rd) R).indicator k) :=
  (integrable_indicator_iff measurableSet_ball).2 hk

/-- Jensen's inequality for the mollifier. -/
theorem mo_sq_le (n : ℕ) (g : L2 d) (x : Rd) :
    ‖mo n g x‖ ^ 2 ≤ mo n (fun y => ‖g y‖ ^ 2) x := by
  obtain ⟨C, hC0, hC⟩ := rn_bdd (d := d) n
  have i0 : Integrable fun y => rn n (y - x) := (rn_int n).comp_sub_right x
  have i1 := (mo_slice n (locInt_L2 g) x).norm
  have i2 : Integrable fun y => rn n (y - x) * ‖g y‖ ^ 2 := by
    refine ((integrable_norm_sq_L2 g).const_mul C).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact ((rn_smooth n).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable g).norm.pow 2)
    · rw [Real.norm_of_nonneg (mul_nonneg (rn_nonneg n _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hC _) (sq_nonneg _)
  have e : ∀ y, ‖rn n (y - x) • g y‖ = rn n (y - x) * ‖g y‖ := fun y => by
    rw [norm_smul, Real.norm_of_nonneg (rn_nonneg n _)]
  simp only [e] at i1
  have h := weight_cs (fun y => rn_nonneg n (y - x)) i0 i1 i2
  rw [integral_sub_right_eq_self (fun y => rn n y), rn_integral, one_mul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_mo_le n g x) 2).trans h

/-- Difference quotients of the mollification on a ball. -/
theorem mo_diff (n : ℕ) (f : L2 d) (y : Rd) (R : ℝ) :
    ∫ x in Metric.ball (0 : Rd) R, ‖mo n f (x + y) - mo n f x‖ ^ 2 ≤
      ∫ x in Metric.ball (0 : Rd) (R + 1), ‖f (x + y) - f x‖ ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D, D = transL2 y f - f := ⟨_, rfl⟩
  have e1 : (D : Rd → ℂ) =ᵐ[volume] fun x => f (x + y) - f x := by
    rw [hD]
    filter_upwards [Lp.coeFn_sub (transL2 y f) f, coeFn_transL2 y f] with x a1 a2
    rw [a1, Pi.sub_apply, a2]
  have e2 : ∀ x, mo n f (x + y) - mo n f x = mo n D x := by
    intro x
    have h1 : mo n f (x + y) = ∫ z, rn n (z - x) • f (z + y) := by
      rw [mo, ← integral_add_right_eq_self _ y]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [add_sub_add_right_eq_sub]
    have h2 : Integrable fun z => rn n (z - x) • f (z + y) := by
      have := (mo_slice n (locInt_L2 f) (x + y)).comp_add_right y
      simpa only [add_sub_add_right_eq_sub] using this
    rw [h1, mo, ← integral_sub h2 (mo_slice n (locInt_L2 f) x), mo]
    refine integral_congr_ae ?_
    filter_upwards [e1] with z hz
    rw [hz, smul_sub]
  simp only [e2]
  obtain ⟨k, hk⟩ : ∃ k : Rd → ℝ, k = (Metric.ball (0 : Rd) (R + 1)).indicator fun x => ‖D x‖ ^ 2 := ⟨_, rfl⟩
  have hki : Integrable k := hk ▸ (integrable_norm_sq_L2 D).indicator measurableSet_ball
  have hk0 : ∀ x, 0 ≤ k x := fun x => hk ▸ indicator_nonneg (fun _ _ => sq_nonneg _) x
  obtain ⟨j1, j2⟩ := mo_integrable n hki
  have hmk : ∀ x, 0 ≤ mo n k x := fun x =>
    integral_nonneg fun y => mul_nonneg (rn_nonneg n _) (hk0 y)
  have hle : ∀ x ∈ Metric.ball (0 : Rd) R, ‖mo n D x‖ ^ 2 ≤ mo n k x := fun x hx => by
    refine (mo_sq_le n D x).trans (le_of_eq (mo_congr_ball n (fun z hz => ?_) hx))
    rw [hk, indicator_of_mem hz]
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have i3 : IntegrableOn (fun x => ‖mo n D x‖ ^ 2) (Metric.ball (0 : Rd) R) :=
    j1.integrableOn.mono' ((mo_smooth n (locInt_L2 D)).continuous.norm.pow 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x hx))
  calc ∫ x in Metric.ball (0 : Rd) R, ‖mo n D x‖ ^ 2 ≤ ∫ x in Metric.ball (0 : Rd) R, mo n k x :=
        setIntegral_mono_on i3 j1.integrableOn measurableSet_ball hle
    _ ≤ ∫ x, mo n k x := setIntegral_le_integral j1 (Eventually.of_forall hmk)
    _ = ∫ x in Metric.ball (0 : Rd) (R + 1), ‖D x‖ ^ 2 := by
        rw [j2, hk, integral_indicator measurableSet_ball]
    _ = _ := by
        refine setIntegral_congr_ae measurableSet_ball ?_
        filter_upwards [e1] with x hx _
        rw [hx]

/-! ### Mollifiers as test functions -/

theorem ofReal_cs {h : Rd → ℝ} (hh : HasCompactSupport h) : HasCompactSupport fun x => ((h x : ℝ) : ℂ) :=
  HasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) hh Complex.ofReal_zero

theorem ofReal_smooth {h : Rd → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ fun x => ((h x : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hh

/-- The mollifier centred at `0`, as a test function. -/
def r0 (n : ℕ) : SchwartzMap Rd ℂ :=
  schwartzOfCompact (fun x => ((rn n x : ℝ) : ℂ)) (ofReal_smooth (rn_smooth n)) (ofReal_cs (rn_cs n))

/-- The mollifier centred at `x`. -/
def rx (n : ℕ) (x : Rd) : SchwartzMap Rd ℂ := transS (-x) (r0 n)

theorem rx_apply (n : ℕ) (x y : Rd) : rx n x y = ((rn n (y - x) : ℝ) : ℂ) := by
  rw [rx, transS_apply, ← sub_eq_add_neg]; rfl

theorem rx_cs (n : ℕ) (x : Rd) : HasCompactSupport (rx n x) := by
  have h : ⇑(rx n x) = fun y => ((rn n (y - x) : ℝ) : ℂ) := funext (rx_apply n x)
  rw [h]
  have h1 : HasCompactSupport fun y : Rd => rn n (y - x) :=
    (rn_cs n).comp_homeomorph (Homeomorph.subRight x)
  exact ofReal_cs h1

theorem inner_rx (n : ℕ) (x : Rd) (f : L2 d) : inner ℂ (toL2 (rx n x)) f = mo n f x := by
  rw [L2.inner_def, mo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 (rx n x)] with y hy
  rw [hy, RCLike.inner_apply, rx_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]

theorem pr_rx (n : ℕ) (x : Rd) (β γ r s : ℝ) (f : L2 d) :
    pr β γ r s f (toL2 (rx n x)) = mo n (fun y => Fnl β γ r s (f y)) x := by
  rw [pr, mo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 (rx n x)] with y hy
  rw [hy, rx_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]

theorem norm_fS_r0 (n : ℕ) (ξ : Rd) : ‖fS (r0 n) ξ‖ ≤ 1 := by
  rw [coe_fS]
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans (le_of_eq ?_)
  rw [← rn_integral (d := d) n]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ‖((rn n x : ℝ) : ℂ)‖ = rn n x
  rw [Complex.norm_real, Real.norm_of_nonneg (rn_nonneg n x)]

theorem fS_rx (n : ℕ) (x ξ : Rd) : fS (rx n x) ξ = phase (-x) ξ * fS (r0 n) ξ := by
  rw [coe_fS, coe_fS, rx]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ Rd) (⇑(r0 n)) (-x)) ξ

theorem conj_phase_neg (x ξ : Rd) : conj (phase (-x) ξ) = phase x ξ := by
  rw [phase, phase, inner_neg_left, AddChar.map_neg_eq_inv, ← Circle.coe_inv_eq_conj, inv_inv]

theorem form_rx (p n : ℕ) (x : Rd) (f : L2 d) : form p f (toL2 (rx n x)) =
    ∫ ξ, ((freq ξ ^ (2 * p) : ℝ) : ℂ) * (fourierL2 f ξ * (phase x ξ * conj (fS (r0 n) ξ))) := by
  rw [form, fourierL2_toL2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 (fS (rx n x))] with ξ hξ
  rw [hξ, fS_rx, map_mul, conj_phase_neg]

/-- The pairing against the mollifiers, smeared with a test function, is the pairing with the
test function up to a multiplier of size one. -/
theorem smear_le {p : ℕ} (n : ℕ) (f : L2 d) (G : SchwartzMap Rd ℂ)
    (h0 : Integrable fun ξ => freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS (r0 (d := d) n) ξ‖))
    (h : Integrable fun ξ => freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS G ξ‖)) :
    ‖∫ x, conj (G x) * form p f (toL2 (rx n x))‖ ≤
      ∫ ξ, freq ξ ^ (2 * p) * (‖fourierL2 f ξ‖ * ‖fS G ξ‖) := by
  have hprod : Integrable (fun z : Rd × Rd => conj (G z.1) * (((freq z.2 ^ (2 * p) : ℝ) : ℂ) *
      (fourierL2 f z.2 * (phase z.1 z.2 * conj (fS (r0 n) z.2))))) (volume.prod volume) := by
    refine ((G.integrable (μ := volume)).norm.mul_prod h0).mono' ?_ (Eventually.of_forall fun z => ?_)
    · refine (Complex.continuous_conj.comp_aestronglyMeasurable
        (G.continuous.aestronglyMeasurable.comp_fst)).mul ?_
      refine ((Complex.continuous_ofReal.comp (continuous_freq.pow _)).aestronglyMeasurable.comp_snd).mul ?_
      refine ((Lp.aestronglyMeasurable (fourierL2 f)).comp_snd).mul ?_
      refine AEStronglyMeasurable.mul ?_ ((Complex.continuous_conj.comp
        (fS (r0 n)).continuous).aestronglyMeasurable.comp_snd)
      have : Continuous fun z : Rd × Rd => phase z.1 z.2 :=
        continuous_induced_dom.comp (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_snd))
      exact this.aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (freq_nonneg _) _)]
      have h1 := norm_phase z.1 z.2
      have h2 := pow_nonneg (freq_nonneg z.2) (2 * p)
      have h3 : ‖phase z.1 z.2‖ * ‖fS (r0 n) z.2‖ ≤ ‖fS (r0 n) z.2‖ :=
        mul_le_of_le_one_left (norm_nonneg _) h1
      gcongr
  have e1 : ∫ x, conj (G x) * form p f (toL2 (rx n x)) = ∫ ξ, ((freq ξ ^ (2 * p) : ℝ) : ℂ) *
      (fourierL2 f ξ * (conj (fS (r0 n) ξ) * conj (fS G ξ))) := by
    simp only [form_rx, ← integral_const_mul]
    rw [integral_integral_swap hprod]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have e2 : conj (fS G ξ) = ∫ x, conj (G x) * phase x ξ := by
      rw [coe_fS, Real.fourierIntegral_eq, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Circle.smul_def, smul_eq_mul, map_mul]
      rw [phase, AddChar.map_neg_eq_inv, ← Circle.coe_inv_eq_conj, inv_inv, mul_comm]
    simp only
    rw [e2, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
  rw [e1]
  refine norm_integral_le_of_norm_le h (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (freq_nonneg _) _)]
  have h1 := norm_fS_r0 (d := d) n ξ
  have h2 := pow_nonneg (freq_nonneg ξ) (2 * p)
  have h3 : ‖fS (r0 n) ξ‖ * ‖fS G ξ‖ ≤ ‖fS G ξ‖ := mul_le_of_le_one_left (norm_nonneg _) h1
  gcongr

end ReyesMath.GC03
