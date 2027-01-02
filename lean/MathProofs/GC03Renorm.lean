import MathProofs.GC03Moll

/-!
# Renormalization at a fixed time

Let `W(t,x,z)` be a compactly supported test function that is constant along the flow of
`i z' = γ|z|^{s-1}z`.  If `f` has a homogeneous `H^σ` bound, `2p-1 ≤ σ`, the rate of change of
`∫ W(t,x,f)` under the equation is `O(δ + |β|)`, with a constant that does not see `f`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The derivative of `W` in the value variable, as a complex number. -/
def aW (W : ℝ × Rd × ℂ → ℝ) (P : ℝ × Rd × ℂ) : ℂ :=
  ((fderiv ℝ W P (0, 0, 1) : ℝ) : ℂ) + ((fderiv ℝ W P (0, 0, I) : ℝ) : ℂ) * I

theorem aW_re (W : ℝ × Rd × ℂ → ℝ) (P : ℝ × Rd × ℂ) (ζ : ℂ) :
    (conj (aW W P) * ζ).re = fderiv ℝ W P (0, 0, ζ) := by
  have h1 : ((0 : ℝ), (0 : Rd), ζ) = ζ.re • ((0 : ℝ), (0 : Rd), (1 : ℂ)) + ζ.im • ((0 : ℝ), (0 : Rd), I) := by
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, aW]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.mul_im]
  ring

theorem aW_smooth {W : ℝ × Rd × ℂ → ℝ} (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (aW W) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ W) := hW.fderiv_right (by simp)
  unfold aW
  exact (Complex.ofRealCLM.contDiff.comp (h.clm_apply contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp (h.clm_apply contDiff_const)).mul contDiff_const)

theorem W_radius {W : ℝ × Rd × ℂ → ℝ} (hWc : HasCompactSupport W) : ∃ R : ℝ, 0 < R ∧ ∀ P : ℝ × Rd × ℂ, R ≤ ‖P.2.1‖ → W P = 0 ∧ fderiv ℝ W P = 0 := by
  obtain ⟨R, hR⟩ := hWc.isCompact.isBounded.subset_closedBall (0 : ℝ × Rd × ℂ)
  have key : ∀ P : ℝ × Rd × ℂ, max R 0 + 1 ≤ ‖P.2.1‖ → P ∉ tsupport W := by
    intro P hP hPt
    have h1 := hR hPt
    rw [mem_closedBall_zero_iff] at h1
    have h2 : ‖P.2.1‖ ≤ ‖P‖ := (norm_fst_le P.2).trans (norm_snd_le P)
    linarith [le_max_left R 0]
  refine ⟨max R 0 + 1, by positivity, fun P hP => ⟨image_eq_zero_of_notMem_tsupport (key P hP), ?_⟩⟩
  by_contra h
  exact key P hP (support_fderiv_subset ℝ h)

theorem aW_cs {W : ℝ × Rd × ℂ → ℝ} (hWc : HasCompactSupport W) : HasCompactSupport (aW W) := by
  refine (hWc.fderiv ℝ).mono' fun P hP => ?_
  refine subset_tsupport _ ?_
  intro h
  apply hP
  simp [aW, h]

/-- The constants attached to `W`. -/
theorem W_const {W : ℝ × Rd × ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W) (r : ℝ) (hr : 1 < r) : ∃ K : ℝ, 0 ≤ K ∧ (∀ P, ‖aW W P‖ ≤ K) ∧ (∀ P, ‖fderiv ℝ W P‖ ≤ K) ∧
    (∀ P Q, ‖aW W P - aW W Q‖ ≤ K * ‖P - Q‖) ∧ ∀ P, ‖aW W P‖ * ‖P.2.2‖ ^ r ≤ K := by
  have ha := aW_smooth hW
  have hac := aW_cs hWc
  obtain ⟨K₁, h1⟩ := ha.continuous.bounded_above_of_compact_support hac
  obtain ⟨K₂, h2⟩ := (hW.continuous_fderiv (by simp)).bounded_above_of_compact_support (hWc.fderiv ℝ)
  obtain ⟨K₃, h3⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hac ha (by simp)
  have hc : Continuous fun P : ℝ × Rd × ℂ => ‖P.2.2‖ ^ r * ‖aW W P‖ :=
    ((continuous_snd.comp continuous_snd).norm.rpow_const fun _ => Or.inr (by linarith)).mul
      ha.continuous.norm
  obtain ⟨K₄, h4⟩ := hc.bounded_above_of_compact_support (hac.norm.mul_left)
  have k1 := (norm_nonneg _).trans (h1 0)
  have k2 := (norm_nonneg _).trans (h2 0)
  have k4 := (norm_nonneg _).trans (h4 0)
  have k3 : (0 : ℝ) ≤ K₃ := K₃.2
  refine ⟨K₁ + K₂ + K₃ + K₄, by positivity, fun P => by linarith [h1 P], fun P => by linarith [h2 P],
    fun P Q => ?_, fun P => ?_⟩
  · have := h3.dist_le_mul P Q
    rw [dist_eq_norm, dist_eq_norm] at this
    nlinarith [norm_nonneg (P - Q)]
  · have := (le_abs_self _).trans (h4 P)
    rw [mul_comm]; linarith

/-- `W(s,x,g(x))`-type test functions. -/
theorem slice_test {W : ℝ × Rd × ℂ → ℝ} (hW : ContDiff ℝ ∞ W) {R : ℝ}
    (hR : ∀ P : ℝ × Rd × ℂ, R ≤ ‖P.2.1‖ → W P = 0 ∧ fderiv ℝ W P = 0) (s : ℝ) {v : Rd → ℂ}
    (hv : ContDiff ℝ ∞ v) : ∃ G : SchwartzMap Rd ℂ, ∀ x, G x = aW W (s, x, v x) := by
  have h1 : ContDiff ℝ ∞ fun x => aW W (s, x, v x) :=
    (aW_smooth hW).comp (contDiff_const.prodMk (contDiff_id.prodMk hv))
  have h2 : HasCompactSupport fun x => aW W (s, x, v x) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Rd) R) fun x hx => ?_
    have : R ≤ ‖x‖ := by rw [mem_closedBall_zero_iff] at hx; exact (not_le.1 hx).le
    simp [aW, (hR (s, x, v x) this).2]
  exact ⟨schwartzOfCompact _ h1 h2, fun x => rfl⟩

set_option maxHeartbeats 800000 in
/-- **The dispersive term.** -/
theorem dispersive [NeZero d] {W : ℝ × Rd × ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W)
    {p : ℕ} {σ M : ℝ} (hM : 0 ≤ M) (hp : 2 * (p : ℝ) - 1 ≤ σ) (h1σ : 1 ≤ σ) (hσ : 2 * σ < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (f : L2 d), Hom σ M f → ∀ n : ℕ,
      ‖∫ x, conj (aW W (s, x, mo n f x)) * form p f (toL2 (rx n x))‖ ≤ C := by
  obtain ⟨R, hR0, hR⟩ := W_radius hWc
  obtain ⟨K, hK0, hK1, -, hK3, -⟩ := W_const hW hWc 2 one_lt_two
  obtain ⟨V, hV⟩ : ∃ V, V = volume.real (Metric.ball (0 : Rd) (R + 1)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * volume.real (Metric.ball (0 : Rd) (R + 1 + 1)) *
    ((lowc d 1 σ + M) / 2) ^ 2 + 2 * M := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ ENNReal.toReal_nonneg
  have hl1 := lowc_nonneg (d := d) 1 σ
  have hl2 := lowc_nonneg (d := d) (2 * p) σ
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨K * V * ((lowc d (2 * p) σ + M) / 2) + (M + d * (2 * K ^ 2 * (V + D))) / 2, by positivity,
    fun s f hf n => ?_⟩
  have hv := mo_smooth n (locInt_L2 f)
  obtain ⟨G, hG⟩ := slice_test hW hR s hv
  have i0 := (form_hom hp hσ hf (r0 n)).1
  obtain ⟨i1, b1⟩ := form_hom hp hσ hf G
  have h1 := smear_le n f G i0 i1
  simp only [hG] at h1
  refine h1.trans (b1.trans ?_)
  have hGout : ∀ x : Rd, x ∉ Metric.ball (0 : Rd) R → G x = 0 := fun x hx => by
    have : R ≤ ‖x‖ := by rw [mem_ball_zero_iff] at hx; exact not_lt.1 hx
    rw [hG]; simp [aW, (hR (s, x, mo n f x) this).2]
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) (R + 1))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have c1 : ∫ x, ‖G x‖ ≤ K * V := by
    have e : ∫ x, ‖G x‖ = ∫ x in Metric.ball (0 : Rd) (R + 1), ‖G x‖ := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      rw [hGout x fun h => hx (Metric.ball_subset_ball (by linarith) h), norm_zero]
    rw [e]
    refine (integral_mono (G.integrable (μ := volume)).norm.integrableOn (integrable_const K)
      fun x => ?_).trans ?_
    · simp only [hG]; exact hK1 _
    · rw [setIntegral_const, smul_eq_mul, ← hV, mul_comm]
  have c2 : ∫ ξ, freq ξ ^ 2 * ‖fS G ξ‖ ^ 2 ≤ d * (2 * K ^ 2 * (V + D)) := by
    refine freq_sq_of_diff fun y hy => ?_
    have e1 : (transL2 y (toL2 G) - toL2 G : L2 d) =ᵐ[volume] fun x => G (x + y) - G x := by
      have h3 : (fun x => (toL2 G : Rd → ℂ) (x + y)) =ᵐ[volume] fun x => G (x + y) :=
        (mp_add_right y).quasiMeasurePreserving.ae_eq_comp (coeFn_toL2 G)
      filter_upwards [Lp.coeFn_sub (transL2 y (toL2 G)) (toL2 G), coeFn_transL2 y (toL2 G),
        coeFn_toL2 G, h3] with x a1 a2 a3 a4
      rw [a1, Pi.sub_apply, a2, a3, a4]
    have hbd : ∀ x ∈ Metric.ball (0 : Rd) (R + 1), ‖G (x + y) - G x‖ ^ 2 ≤
        2 * K ^ 2 * (‖y‖ ^ 2 + ‖mo n f (x + y) - mo n f x‖ ^ 2) := by
      intro x _
      rw [hG, hG]
      have a1 := hK3 (s, x + y, mo n f (x + y)) (s, x, mo n f x)
      have a2 : ‖((s, x + y, mo n f (x + y)) : ℝ × Rd × ℂ) - (s, x, mo n f x)‖ ≤
          ‖y‖ + ‖mo n f (x + y) - mo n f x‖ := by
        rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self, add_sub_cancel_left, Prod.norm_def, Prod.norm_def]
        simp only [norm_zero]
        exact max_le (by positivity) (max_le (by linarith [norm_nonneg (mo n f (x + y) - mo n f x)])
          (by linarith [norm_nonneg y]))
      have a3 := a1.trans (mul_le_mul_of_nonneg_left a2 hK0)
      have a4 := pow_le_pow_left₀ (norm_nonneg _) a3 2
      refine a4.trans ?_
      rw [mul_pow]
      nlinarith [sq_nonneg (‖y‖ - ‖mo n f (x + y) - mo n f x‖), sq_nonneg K,
        mul_nonneg (sq_nonneg K) (sq_nonneg (‖y‖ - ‖mo n f (x + y) - mo n f x‖))]
    have hc1 : Continuous fun x => mo n f (x + y) - mo n f x :=
      (hv.continuous.comp (continuous_id.add continuous_const)).sub hv.continuous
    have ic : ∀ h : Rd → ℝ, Continuous h → IntegrableOn h (Metric.ball (0 : Rd) (R + 1)) := fun h hh =>
      (hh.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Rd) (R + 1))).mono_set
        Metric.ball_subset_closedBall
    have hc2 : Continuous fun x => G (x + y) - G x :=
      (G.continuous.comp (continuous_id.add continuous_const)).sub G.continuous
    rw [SpectralConc.norm_sq_L2]
    have e2 : ∫ x, ‖(transL2 y (toL2 G) - toL2 G : L2 d) x‖ ^ 2 =
        ∫ x in Metric.ball (0 : Rd) (R + 1), ‖G (x + y) - G x‖ ^ 2 := by
      have e3 : (fun x => ‖(transL2 y (toL2 G) - toL2 G : L2 d) x‖ ^ 2) =ᵐ[volume]
          fun x => ‖G (x + y) - G x‖ ^ 2 := by
        filter_upwards [e1] with x hx
        rw [hx]
      rw [integral_congr_ae e3]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      have a1 : R + 1 ≤ ‖x‖ := by rw [mem_ball_zero_iff] at hx; exact not_lt.1 hx
      have a2 : x ∉ Metric.ball (0 : Rd) R := by rw [mem_ball_zero_iff]; linarith
      have a3 : x + y ∉ Metric.ball (0 : Rd) R := by
        rw [mem_ball_zero_iff]
        have := norm_sub_le (x + y) y
        rw [add_sub_cancel_right] at this
        linarith
      rw [hGout _ a2, hGout _ a3]; simp
    rw [e2]
    have i3 : Integrable (fun _ : Rd => ‖y‖ ^ 2) (volume.restrict (Metric.ball (0 : Rd) (R + 1))) :=
      integrable_const _
    have i4 := ic _ (hc1.norm.pow 2)
    refine (setIntegral_mono_on (ic _ (hc2.norm.pow 2)) ((i3.add i4).const_mul (2 * K ^ 2))
      measurableSet_ball hbd).trans ?_
    rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add i3 i4, setIntegral_const, smul_eq_mul, ← hV]
    have h5 := (mo_diff n f y (R + 1)).trans (diff_hom h1σ hσ hf y
      (B := Metric.ball (0 : Rd) (R + 1 + 1)) measure_ball_lt_top.ne)
    rw [← hD] at h5
    have h6 : 0 ≤ 2 * K ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h5 h6]
  have h7 : 0 ≤ (lowc d (2 * p) σ + M) / 2 := by positivity
  have h8 := mul_le_mul_of_nonneg_right c1 h7
  linarith

/-! ### The nonlinear term -/

theorem Fnl_split (β γ r s : ℝ) (z : ℂ) :
    Fnl β γ r s z = Fnl 0 γ r s z - ((β * ‖z‖ ^ (r - 1) : ℝ) : ℂ) * z := by
  rw [Fnl, Fnl]; push_cast; ring

theorem norm_Fnl_le' {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (z : ℂ) :
    ‖Fnl β γ r s z‖ ≤ (|γ| + |β|) * (1 + ‖z‖ ^ s) := by
  have hz := norm_nonneg z
  have h1 := norm_Fnl_le β γ r s z
  rw [add_mul, mul_assoc, mul_assoc, pow_pred_mul (hr.trans hrs) hz, pow_pred_mul hr hz] at h1
  have h2 : ‖z‖ ^ r ≤ 1 + ‖z‖ ^ s := by
    rcases le_total ‖z‖ 1 with h | h
    · have := Real.rpow_le_one hz h (by linarith : 0 ≤ r)
      linarith [Real.rpow_nonneg hz s]
    · have := Real.rpow_le_rpow_of_exponent_le h hrs.le
      linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg β)
  nlinarith [abs_nonneg γ]

/-- The nonlinear term of a locally `L^s` function is locally integrable. -/
theorem Fnl_intOn {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) {f : L2 d} {R : ℝ}
    (hf : IntegrableOn (fun x => ‖f x‖ ^ s) (Metric.ball (0 : Rd) R)) :
    IntegrableOn (fun x => Fnl β γ r s (f x)) (Metric.ball (0 : Rd) R) ∧
      ∫ x in Metric.ball (0 : Rd) R, ‖Fnl β γ r s (f x)‖ ≤
        (|γ| + |β|) * (volume.real (Metric.ball (0 : Rd) R) + ∫ x in Metric.ball (0 : Rd) R, ‖f x‖ ^ s) := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have i0 : Integrable (fun _ : Rd => (1 : ℝ)) (volume.restrict (Metric.ball (0 : Rd) R)) := integrable_const _
  have i1 := (i0.add hf).const_mul (|γ| + |β|)
  have hi : IntegrableOn (fun x => Fnl β γ r s (f x)) (Metric.ball (0 : Rd) R) :=
    i1.mono' ((continuous_Fnl hr (hr.trans hrs)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f).restrict) (Eventually.of_forall fun x => norm_Fnl_le' hr hrs _)
  refine ⟨hi, (integral_mono hi.norm i1 fun x => norm_Fnl_le' hr hrs _).trans (le_of_eq ?_)⟩
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add i0 hf, setIntegral_const, smul_eq_mul, mul_one]

/-- Local integrability from integrability on all balls. -/
theorem locInt_of_balls {k : Rd → ℂ} (h : ∀ R : ℝ, IntegrableOn k (Metric.ball (0 : Rd) R)) :
    LocallyIntegrable k volume := fun x =>
  ⟨Metric.ball 0 (‖x‖ + 1), Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith), h _⟩

/-- **The nonlinear term converges to a term of size `|β|`.** -/
theorem nonlinear_limit {W : ℝ × Rd × ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W)
    {γ r s : ℝ} (hr : 1 < r) (hrs : r < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, ∀ t : ℝ,
      (∀ x z, fderiv ℝ W (t, x, z) (1, 0, -I * Fnl 0 γ r s z) = 0) →
      ∀ f : L2 d, (∀ R : ℝ, IntegrableOn (fun x => ‖f x‖ ^ s) (Metric.ball (0 : Rd) R)) →
      ∃ ℓ : ℝ, |ℓ| ≤ C * |β| ∧ Tendsto (fun n => (∫ x, fderiv ℝ W (t, x, mo n f x) (1, 0, 0)) +
        (-I * ∫ x, conj (aW W (t, x, mo n f x)) * mo n (fun y => Fnl β γ r s (f y)) x).re) atTop (𝓝 ℓ) := by
  obtain ⟨R, hR0, hR⟩ := W_radius hWc
  obtain ⟨K, hK0, hK1, hK2, hK3, hK4⟩ := W_const hW hWc r hr
  refine ⟨K * volume.real (Metric.ball (0 : Rd) R), mul_nonneg hK0 ENNReal.toReal_nonneg,
    fun β t hODE f hf => ?_⟩
  have hFc := continuous_Fnl (β := β) (γ := γ) hr (hr.trans hrs)
  have hFloc : LocallyIntegrable (fun y => Fnl β γ r s (f y)) volume :=
    locInt_of_balls fun R => (Fnl_intOn hr hrs (hf R)).1
  have hv := fun n => mo_smooth n (locInt_L2 f)
  have hconv := mo_tendsto (locInt_L2 f)
  have hconv2 := mo_tendsto hFloc
  have hDc : Continuous (fderiv ℝ W) := hW.continuous_fderiv (by simp)
  have hac : Continuous (aW W) := (aW_smooth hW).continuous
  have hpt : ∀ v : ℂ, Continuous fun x : Rd => ((t, x, v) : ℝ × Rd × ℂ) := fun v => by fun_prop
  have hout : ∀ x : Rd, x ∉ Metric.ball (0 : Rd) R → ∀ z, fderiv ℝ W (t, x, z) = 0 := fun x hx z =>
    (hR (t, x, z) (by rw [mem_ball_zero_iff] at hx; exact not_lt.1 hx)).2
  have haout : ∀ x : Rd, x ∉ Metric.ball (0 : Rd) R → ∀ z, aW W (t, x, z) = 0 := fun x hx z => by
    simp [aW, hout x hx z]
  -- first term
  have iind : Integrable ((Metric.ball (0 : Rd) R).indicator fun _ => K) :=
    locInt_indicator (integrableOn_const measure_ball_lt_top.ne)
  have hKb : ∀ x z, |fderiv ℝ W (t, x, z) (1, 0, 0)| ≤ (Metric.ball (0 : Rd) R).indicator (fun _ => K) x := by
    intro x z
    by_cases hx : x ∈ Metric.ball (0 : Rd) R
    · rw [indicator_of_mem hx]
      refine ((fderiv ℝ W (t, x, z)).le_opNorm _).trans ?_
      have : ‖((1 : ℝ), (0 : Rd), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
      rw [this, mul_one]; exact hK2 _
    · rw [indicator_of_notMem hx, hout x hx]; simp
  have T1 : Tendsto (fun n => ∫ x, fderiv ℝ W (t, x, mo n f x) (1, 0, 0)) atTop
      (𝓝 (∫ x, fderiv ℝ W (t, x, f x) (1, 0, 0))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) iind
      (fun n => Eventually.of_forall fun x => hKb x _) ?_
    · exact ((hDc.comp (continuous_const.prodMk (continuous_id.prodMk (hv n).continuous))).clm_apply
        continuous_const).aestronglyMeasurable
    · filter_upwards [hconv] with x hx
      have h1 : Continuous fun z : ℂ => fderiv ℝ W (t, x, z) (1, 0, 0) :=
        (hDc.comp (by fun_prop : Continuous fun z : ℂ => ((t, x, z) : ℝ × Rd × ℂ))).clm_apply continuous_const
      exact (h1.tendsto _).comp hx
  -- second term
  obtain ⟨k, hk⟩ : ∃ k : Rd → ℝ, k = (Metric.ball (0 : Rd) (R + 1)).indicator
    fun x => ‖Fnl β γ r s (f x)‖ := ⟨_, rfl⟩
  have hki : Integrable k := hk ▸ locInt_indicator (Fnl_intOn hr hrs (hf (R + 1))).1.norm
  have hk0 : ∀ x, 0 ≤ k x := fun x => hk ▸ indicator_nonneg (fun _ _ => norm_nonneg _) x
  have hb : ∀ n x, ‖conj (aW W (t, x, mo n f x)) * mo n (fun y => Fnl β γ r s (f y)) x‖ ≤ K * mo n k x := by
    intro n x
    rw [norm_mul, RCLike.norm_conj]
    by_cases hx : x ∈ Metric.ball (0 : Rd) R
    · refine mul_le_mul (hK1 _) ?_ (norm_nonneg _) hK0
      refine (norm_mo_le n _ x).trans (le_of_eq (mo_congr_ball n (fun y hy => ?_) hx))
      rw [hk, indicator_of_mem hy]
    · rw [haout x hx, norm_zero, zero_mul]
      exact mul_nonneg hK0 (integral_nonneg fun y => mul_nonneg (rn_nonneg n _) (hk0 y))
  obtain ⟨i2, T2⟩ := gen_dct (F := fun n x => conj (aW W (t, x, mo n f x)) *
      mo n (fun y => Fnl β γ r s (f y)) x)
    (f := fun x => conj (aW W (t, x, f x)) * Fnl β γ r s (f x))
    (g := fun n x => K * mo n k x) (g₀ := fun x => K * k x)
    (fun n => ((Complex.continuous_conj.comp (hac.comp (continuous_const.prodMk
      (continuous_id.prodMk (hv n).continuous)))).mul (mo_smooth n hFloc).continuous).aestronglyMeasurable)
    (fun n => (mo_integrable n hki).1.const_mul K) (hki.const_mul K)
    (fun n => Eventually.of_forall (hb n)) (by
      filter_upwards [hconv, hconv2] with x h1 h2
      have h3 : Continuous fun z : ℂ => conj (aW W (t, x, z)) :=
        Complex.continuous_conj.comp (hac.comp (by fun_prop))
      exact ((h3.tendsto _).comp h1).mul h2) (by
      filter_upwards [mo_tendsto hki.locallyIntegrable] with x h1
      exact h1.const_mul K) (by
      simp only [integral_const_mul, fun n => (mo_integrable n hki).2]
      exact tendsto_const_nhds)
  refine ⟨_, ?_, T1.add ((Complex.continuous_re.tendsto _).comp (T2.const_mul (-I)))⟩
  -- identification of the limit
  have i1 : Integrable fun x => fderiv ℝ W (t, x, f x) (1, 0, 0) := by
    refine iind.mono' ?_ (Eventually.of_forall fun x => hKb x _)
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Rd), (0 : ℂ))).continuous.comp hDc).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk (aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable f)))
  have i3 : Integrable fun x => (-I * (conj (aW W (t, x, f x)) * Fnl β γ r s (f x))).re :=
    (i2.const_mul (-I)).re
  have e1 : (-I * ∫ x, conj (aW W (t, x, f x)) * Fnl β γ r s (f x)).re =
      ∫ x, (-I * (conj (aW W (t, x, f x)) * Fnl β γ r s (f x))).re := by
    rw [← integral_const_mul]
    exact (integral_re (i2.const_mul (-I))).symm
  rw [e1, ← integral_add i1 i3]
  have hpw : ∀ x, |fderiv ℝ W (t, x, f x) (1, 0, 0) +
      (-I * (conj (aW W (t, x, f x)) * Fnl β γ r s (f x))).re| ≤
      |β| * (Metric.ball (0 : Rd) R).indicator (fun _ => K) x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Rd) R
    · rw [indicator_of_mem hx]
      have h1 := hODE x (f x)
      have h2 : ((1 : ℝ), (0 : Rd), -I * Fnl 0 γ r s (f x)) =
          ((1 : ℝ), (0 : Rd), (0 : ℂ)) + ((0 : ℝ), (0 : Rd), -I * Fnl 0 γ r s (f x)) := by
        simp [Prod.mk_add_mk]
      rw [h2, map_add, ← aW_re] at h1
      have h3 : (-I * (conj (aW W (t, x, f x)) * Fnl β γ r s (f x))).re =
          (conj (aW W (t, x, f x)) * (-I * Fnl 0 γ r s (f x))).re +
            (conj (aW W (t, x, f x)) * (I * (((β * ‖f x‖ ^ (r - 1) : ℝ) : ℂ) * f x))).re := by
        rw [← Complex.add_re, Fnl_split]; congr 1; ring
      rw [h3, ← add_assoc, h1, zero_add]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (f x)) _)]
      have h4 := hK4 (t, x, f x)
      have h5 := pow_pred_mul hr (norm_nonneg (f x))
      simp only at h4
      calc _ = |β| * (‖aW W (t, x, f x)‖ * (‖f x‖ ^ (r - 1) * ‖f x‖)) := by ring
        _ ≤ _ := by rw [h5]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg β)
    · rw [indicator_of_notMem hx, hout x hx, haout x hx]; simp
  refine (abs_integral_le_integral_abs).trans ((integral_mono (i1.add i3).abs (iind.const_mul |β|)
    hpw).trans (le_of_eq ?_))
  rw [integral_const_mul, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
  ring

end ReyesMath.GC03
