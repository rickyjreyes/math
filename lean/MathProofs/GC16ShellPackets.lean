import MathProofs.GC16PhaseHessian
import MathProofs.GC16MinimizerProfile

/-!
# GC16: continuous representatives and zero-energy shell packets

* `exists_cont_rep`: every `H²(ℝ²)` field has a continuous representative vanishing at infinity.
* `exists_packet`: the plane wave `exp(i k (x₀ cos a + x₁ sin a))` is a pointwise limit of
  uniformly bounded Schwartz packets whose kinetic energy `‖(Δ + k²)h‖²` tends to `0`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ZeroAtInfty
namespace ReyesMath.GC16EulerLagrange
open Sobolev Sobolev.H2 StrictBinding GC06SpectralMerging GC16Tube

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

/-! ### Continuous representatives -/

theorem forall_norm_le_of_ae {f : R2 → ℂ} (hf : Continuous f) {C : ℝ}
    (h : ∀ᵐ x ∂(volume : Measure R2), ‖f x‖ ≤ C) (x : R2) : ‖f x‖ ≤ C := by
  have hopen : IsOpen {x | C < ‖f x‖} := isOpen_lt continuous_const hf.norm
  have hz : volume {x | C < ‖f x‖} = 0 := by simpa [ae_iff, not_le] using h
  have he := hopen.eq_empty_of_measure_zero hz
  by_contra hx
  have : x ∈ {x | C < ‖f x‖} := not_le.1 hx
  rw [he] at this; exact this

theorem exists_cont_rep (e : Hsp 2) : ∃ g : R2 → ℂ, Continuous g ∧
    Tendsto g (cocompact R2) (𝓝 0) ∧ (vl e : R2 → ℂ) =ᵐ[volume] g := by
  obtain ⟨φ, hφ⟩ := exists_seq_ιS e
  set F : ℕ → C₀(R2, ℂ) := fun n => (φ n).toZeroAtInfty with hF
  have hd : ∀ n m, dist (F n) (F m) ≤ dist (ιS (φ n)) (ιS (φ m)) := by
    intro n m
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, BoundedContinuousFunction.dist_le dist_nonneg]
    intro x
    rw [dist_eq_norm, dist_eq_norm]
    refine forall_norm_le_of_ae (f := fun x => φ n x - φ m x)
      ((φ n).continuous.sub (φ m).continuous) ?_ x
    filter_upwards [ae_norm_vl_le (ιS (φ n) - ιS (φ m)), coeFn_toL2 (φ n), coeFn_toL2 (φ m),
      Lp.coeFn_sub (toL2 (φ n)) (toL2 (φ m))] with x h1 h2 h3 h4
    rwa [vl_sub, vl_ιS, vl_ιS, h4, Pi.sub_apply, h2, h3] at h1
  have hc : CauchySeq F := by
    have h1 := hφ.cauchySeq
    rw [Metric.cauchySeq_iff] at h1 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h1 ε hε
    exact ⟨N, fun m hm n hn => (hd m n).trans_lt (hN m hm n hn)⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  have hpt : ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (g x)) := by
    intro x
    rw [tendsto_iff_dist_tendsto_zero] at hg ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hg
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := (F n).toBCF) (g := g.toBCF) x
  refine ⟨g, g.continuous, zero_at_infty g, ?_⟩
  have hae : ∀ᵐ x ∂(volume : Measure R2), ∀ n, ‖vl e x - φ n x‖ ≤ ‖e - ιS (φ n)‖ := by
    rw [ae_all_iff]
    intro n
    filter_upwards [ae_norm_vl_le (e - ιS (φ n)), coeFn_toL2 (φ n),
      Lp.coeFn_sub (vl e) (toL2 (φ n))] with x h1 h2 h3
    rwa [vl_sub, vl_ιS, h3, Pi.sub_apply, h2] at h1
  have hz : Tendsto (fun n => ‖e - ιS (φ n)‖) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := e)).sub hφ
    rw [sub_self] at this
    simpa using this.norm
  filter_upwards [hae] with x hx
  have h1 : Tendsto (fun n => φ n x) atTop (𝓝 (vl e x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hz
    rw [dist_comm, dist_eq_norm]; exact hx n
  exact tendsto_nhds_unique h1 (hpt x)

/-! ### Shell packets -/

/-- Plane waves on the shell `|ξ| = k`, with complex angle allowed. -/
noncomputable def wave (k : ℝ) (z : ℂ) (x : R2) : ℂ :=
  Complex.exp (I * k * ((x 0 : ℂ) * Complex.cos z + (x 1 : ℂ) * Complex.sin z))

theorem wave_real (k a : ℝ) (x : R2) : wave k a x = Complex.exp (((k * l1 a x : ℝ) : ℂ) * I) := by
  rw [wave, l1]; congr 1; push_cast; ring

theorem exists_bump : ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ t, 0 ≤ η t) ∧ (∀ t, 1 ≤ |t| → η t = 0) ∧
    ∫ t, η t = 1 ∧ ∃ B, 0 ≤ B ∧ ∀ t, η t ≤ B := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, b.contDiff_normed, fun t => b.nonneg_normed t, fun t ht => ?_,
    b.integral_normed, ?_⟩
  · by_contra hne
    have h : t ∈ Function.support (b.normed volume) := hne
    rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h
    exact (not_lt.2 ht) h
  · obtain ⟨B, hB⟩ := (b.continuous_normed (μ := volume)).bounded_above_of_compact_support
      b.hasCompactSupport_normed
    exact ⟨B, (norm_nonneg _).trans (hB 0), fun t => (le_abs_self _).trans (hB t)⟩

theorem l1_frame (a t s : ℝ) : l1 a (frame a (t, s)) = t := by
  rw [frame_apply, l1]; simp; linear_combination t * Real.sin_sq_add_cos_sq a

theorem l2_frame (a t s : ℝ) : l2 a (frame a (t, s)) = s := by
  rw [frame_apply, l2]; simp; linear_combination s * Real.sin_sq_add_cos_sq a

theorem inner_eq_l (a : ℝ) (ξ x : R2) :
    inner ℝ ξ x = l1 a ξ * l1 a x + l2 a ξ * l2 a x := by
  rw [l1, l1, l2, l2, PiLp.inner_apply, Fin.sum_univ_two]
  simp
  linear_combination (-(ξ 0 * x 0 + ξ 1 * x 1)) * Real.sin_sq_add_cos_sq a

theorem contDiff_l1 (a : ℝ) : ContDiff ℝ ∞ (l1 a) := by
  unfold l1; fun_prop

theorem contDiff_l2 (a : ℝ) : ContDiff ℝ ∞ (l2 a) := by
  unfold l2; fun_prop

/-- The thin anisotropic density at `κ e_a`. -/
noncomputable def dens (η : ℝ → ℝ) (a κ ε : ℝ) (ξ : R2) : ℝ :=
  η ((l1 a ξ - κ) / ε ^ 2) / ε ^ 2 * (η (l2 a ξ / ε) / ε)

theorem integral_dens {η : ℝ → ℝ} (hη : ∫ t, η t = 1) (a κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ ξ, dens η a κ ε ξ = 1 := by
  rw [← (frame_measurePreserving a).integral_comp (frame a).measurableEmbedding]
  have h : ∀ p : ℝ × ℝ, dens η a κ ε (frame a p) =
      (η ((p.1 - κ) / ε ^ 2) / ε ^ 2) * (η (p.2 / ε) / ε) := fun p => by
    rw [dens, show p = (p.1, p.2) from rfl, l1_frame, l2_frame]
  simp_rw [h]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun t => η ((t - κ) / ε ^ 2) / ε ^ 2)
    (fun s => η (s / ε) / ε), integral_div, integral_div,
    integral_sub_right_eq_self (fun t => η (t / ε ^ 2)) κ, Measure.integral_comp_div,
    Measure.integral_comp_div, hη, abs_of_pos hε, abs_of_pos (by positivity : 0 < ε ^ 2)]
  simp only [smul_eq_mul, mul_one]
  rw [div_self (by positivity), div_self hε.ne', mul_one]

/-- The complex Schwartz function of a smooth compactly supported density. -/
noncomputable def densS (ρ : R2 → ℝ) (hρs : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) :
    SchwartzMap R2 ℂ :=
  schwartzOfCompact (fun ξ => ((ρ ξ : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp hρs) (hρc.comp_left Complex.ofReal_zero)

theorem packet_energy {ρ : R2 → ℝ} (hρs : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀ ξ, 0 ≤ ρ ξ) (hρ1 : ∫ ξ, ρ ξ = 1) {k L M : ℝ}
    (hb : ∀ ξ, ρ ξ ≠ 0 → |k ^ 2 - qS ξ| ≤ L) (hM : ∀ ξ, ρ ξ ≤ M) :
    ‖Asp k (ιS (fSi (densS ρ hρs hρc)))‖ ^ 2 ≤ L ^ 2 * M := by
  have hρi : Integrable ρ := hρs.continuous.integrable_of_hasCompactSupport hρc
  have e1 : ∀ ξ, fS (AS k (fSi (densS ρ hρs hρc))) ξ = ((k ^ 2 - qS ξ : ℝ) : ℂ) * (ρ ξ : ℂ) := by
    intro ξ
    rw [coe_fS, fourier_AS, ← coe_fS, fS_fSi]; rfl
  set f := fS (AS k (fSi (densS ρ hρs hρc))) with hf
  have e0 : ‖Asp k (ιS (fSi (densS ρ hρs hρc)))‖ = ‖toL2 f‖ := by
    rw [Asp_ιS, hf, norm_toL2_fS]
  rw [e0, norm_sq_L2]
  have e3 : ∫ ξ, L ^ 2 * M * ρ ξ = L ^ 2 * M := by rw [integral_const_mul, hρ1, mul_one]
  rw [← e3]
  refine integral_mono_ae (integrable_sq_L2' _) (hρi.const_mul _) ?_
  filter_upwards [coeFn_toL2 f] with ξ hξ
  rw [hξ, e1, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (hρ0 ξ)]
  by_cases h0 : ρ ξ = 0
  · rw [h0]; simp
  have b4 := pow_le_pow_left₀ (abs_nonneg _) (hb ξ h0) 2
  calc (|k ^ 2 - qS ξ| * ρ ξ) ^ 2 = |k ^ 2 - qS ξ| ^ 2 * (ρ ξ * ρ ξ) := by ring
    _ ≤ L ^ 2 * (M * ρ ξ) := mul_le_mul b4 (mul_le_mul_of_nonneg_right (hM ξ) (hρ0 ξ))
        (mul_nonneg (hρ0 _) (hρ0 _)) (sq_nonneg _)
    _ = _ := by ring

theorem packet_form {ρ : R2 → ℝ} (hρs : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (x : R2) :
    fSi (densS ρ hρs hρc) x =
      ∫ ξ, Complex.exp ((2 * Real.pi * inner ℝ ξ x : ℝ) * I) * (ρ ξ : ℂ) := by
  rw [coe_fSi, Real.fourierIntegralInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [smul_eq_mul]
  rfl

theorem packet_integrable {ρ : R2 → ℝ} (hρi : Integrable ρ) (x : R2) : Integrable fun ξ : R2 =>
    Complex.exp ((2 * Real.pi * inner ℝ ξ x : ℝ) * I) * (ρ ξ : ℂ) := by
  have hcont : Continuous fun ξ : R2 =>
      Complex.exp ((2 * Real.pi * inner ℝ ξ x : ℝ) * I) := by fun_prop
  exact hρi.ofReal.bdd_mul' (c := 1) hcont.aestronglyMeasurable
    (Eventually.of_forall fun ξ => (Complex.norm_exp_ofReal_mul_I _).le)

theorem packet_norm {ρ : R2 → ℝ} (hρs : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀ ξ, 0 ≤ ρ ξ) (hρ1 : ∫ ξ, ρ ξ = 1) (x : R2) : ‖fSi (densS ρ hρs hρc) x‖ ≤ 1 := by
  rw [packet_form]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (hρ0 _), one_mul]
  exact hρ1

theorem norm_exp_I_sub_one_le (θ : ℝ) : ‖Complex.exp (I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  refine le_of_sq_le_sq ?_ (abs_nonneg _)
  rw [sq_abs, ← Complex.normSq_eq_norm_sq, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.one_im]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
  have h2 := Real.sin_sq_add_cos_sq θ
  nlinarith

theorem norm_exp_sub_exp_le (θ θ' : ℝ) :
    ‖Complex.exp ((θ : ℂ) * I) - Complex.exp ((θ' : ℂ) * I)‖ ≤ |θ - θ'| := by
  have c1 : Complex.exp ((θ : ℂ) * I) - Complex.exp ((θ' : ℂ) * I) =
      Complex.exp ((θ' : ℂ) * I) * (Complex.exp (I * ((θ - θ' : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [c1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_exp_I_sub_one_le _

theorem packet_close {ρ : R2 → ℝ} (hρs : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρ0 : ∀ ξ, 0 ≤ ρ ξ) (hρ1 : ∫ ξ, ρ ξ = 1) (x : R2) {θ' D : ℝ}
    (hb : ∀ ξ, ρ ξ ≠ 0 → |2 * Real.pi * inner ℝ ξ x - θ'| ≤ D) :
    ‖fSi (densS ρ hρs hρc) x - Complex.exp ((θ' : ℂ) * I)‖ ≤ D := by
  have hρi : Integrable ρ := hρs.continuous.integrable_of_hasCompactSupport hρc
  set w := Complex.exp ((θ' : ℂ) * I) with hw
  have e1 : w = ∫ ξ, w * (ρ ξ : ℂ) := by
    rw [integral_const_mul, integral_complex_ofReal, hρ1]; simp
  have hi2 : Integrable fun ξ => w * (ρ ξ : ℂ) := hρi.ofReal.const_mul _
  have e2 : D = ∫ ξ, D * ρ ξ := by rw [integral_const_mul, hρ1, mul_one]
  rw [packet_form]
  nth_rw 1 [e1]
  rw [← integral_sub (packet_integrable hρi x) hi2, e2]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono ((packet_integrable hρi x).sub hi2).norm (hρi.const_mul _) fun ξ => ?_
  simp only
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ0 ξ)]
  by_cases h0 : ρ ξ = 0
  · rw [h0]; simp
  exact mul_le_mul_of_nonneg_right ((norm_exp_sub_exp_le _ _).trans (hb ξ h0)) (hρ0 ξ)

theorem dens_support {η : ℝ → ℝ} (h3 : ∀ t, 1 ≤ |t| → η t = 0) {a κ ε : ℝ} (hε : 0 < ε) {ξ : R2}
    (hξ : dens η a κ ε ξ ≠ 0) : |l1 a ξ - κ| ≤ ε ^ 2 ∧ |l2 a ξ| ≤ ε := by
  have hε2 : 0 < ε ^ 2 := by positivity
  constructor
  · by_contra hc
    refine hξ ?_
    rw [dens, h3 _ ?_]
    · simp
    · rw [abs_div, abs_of_pos hε2, one_le_div hε2]; exact (not_le.1 hc).le
  · by_contra hc
    refine hξ ?_
    rw [dens, h3 (l2 a ξ / ε) ?_]
    · simp
    · rw [abs_div, abs_of_pos hε, one_le_div hε]; exact (not_le.1 hc).le

theorem dens_contDiff {η : ℝ → ℝ} (h1 : ContDiff ℝ ∞ η) (a κ ε : ℝ) :
    ContDiff ℝ ∞ (dens η a κ ε) := by
  have a1 : ContDiff ℝ ∞ fun ξ => η ((l1 a ξ - κ) / ε ^ 2) :=
    h1.comp (((contDiff_l1 a).sub contDiff_const).div_const _)
  have a2 : ContDiff ℝ ∞ fun ξ => η (l2 a ξ / ε) := h1.comp ((contDiff_l2 a).div_const _)
  exact (a1.div_const _).mul (a2.div_const _)

theorem dens_compact {η : ℝ → ℝ} (h3 : ∀ t, 1 ≤ |t| → η t = 0) (a κ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) : HasCompactSupport (dens η a κ ε) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) (|κ| + 2)) fun ξ hξ => ?_
  by_contra hne
  obtain ⟨b1, b2⟩ := dens_support h3 hε hne
  have hε21 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  apply hξ
  rw [mem_closedBall_zero_iff]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← l_sq a ξ]
  have b3 : |l1 a ξ| ≤ |κ| + 1 := by
    have := abs_add_le (l1 a ξ - κ) κ
    rw [sub_add_cancel] at this; linarith
  have b4 := pow_le_pow_left₀ (abs_nonneg _) b3 2
  have b5 := pow_le_pow_left₀ (abs_nonneg _) (b2.trans hε1) 2
  rw [sq_abs] at b4 b5
  nlinarith [abs_nonneg κ]

theorem shell_bound {a κ ε : ℝ} (hε2 : ε ^ 2 ≤ 1) {ξ : R2} (b1 : |l1 a ξ - κ| ≤ ε ^ 2)
    (hε : 0 ≤ ε) (b2 : |l2 a ξ| ≤ ε) :
    |(2 * Real.pi * κ) ^ 2 - qS ξ| ≤ (2 * Real.pi) ^ 2 * (2 * |κ| + 2) * ε ^ 2 := by
  have q1 : (2 * Real.pi * κ) ^ 2 - qS ξ =
      (2 * Real.pi) ^ 2 * (-((l1 a ξ - κ) * (l1 a ξ + κ)) - l2 a ξ ^ 2) := by
    rw [qS, ← l_sq a ξ]; ring
  have q2 : |l1 a ξ + κ| ≤ 2 * |κ| + 1 := by
    have := abs_add_le (l1 a ξ - κ) (2 * κ)
    rw [show l1 a ξ - κ + 2 * κ = l1 a ξ + κ by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    linarith
  have q3 : |(l1 a ξ - κ) * (l1 a ξ + κ)| ≤ ε ^ 2 * (2 * |κ| + 1) := by
    rw [abs_mul]; exact mul_le_mul b1 q2 (abs_nonneg _) (sq_nonneg _)
  have q4 : l2 a ξ ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
  have q5 := abs_le.1 q3
  have q6 := sq_nonneg (l2 a ξ)
  rw [q1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_le]; constructor <;> linarith [q5.1, q5.2]

theorem packet_eps {η : ℝ → ℝ} (h1 : ContDiff ℝ ∞ η) (h2 : ∀ t, 0 ≤ η t)
    (h3 : ∀ t, 1 ≤ |t| → η t = 0) (h4 : ∫ t, η t = 1) {B : ℝ} (hB : 0 ≤ B) (h5 : ∀ t, η t ≤ B)
    (k a : ℝ) : ∃ K, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ h : SchwartzMap R2 ℂ,
      ‖Asp k (ιS h)‖ ^ 2 ≤ K * ε ∧ (∀ x, ‖h x‖ ≤ 1) ∧
      ∀ x, ‖h x - wave k a x‖ ≤ ε * (2 * Real.pi * (|l1 a x| + |l2 a x|)) := by
  obtain ⟨κ, hκ⟩ : ∃ κ, k = 2 * Real.pi * κ := ⟨k / (2 * Real.pi), by field_simp⟩
  have hπ : 0 < 2 * Real.pi := by positivity
  refine ⟨((2 * Real.pi) ^ 2 * (2 * |κ| + 2) * B) ^ 2, sq_nonneg _, fun ε hε hε1 => ?_⟩
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hρ0 : ∀ ξ, 0 ≤ dens η a κ ε ξ := fun ξ =>
    mul_nonneg (div_nonneg (h2 _) hε2.le) (div_nonneg (h2 _) hε.le)
  have hρB : ∀ ξ, dens η a κ ε ξ ≤ B ^ 2 / ε ^ 3 := by
    intro ξ
    calc dens η a κ ε ξ ≤ (B / ε ^ 2) * (B / ε) := mul_le_mul
          (div_le_div_of_nonneg_right (h5 _) hε2.le) (div_le_div_of_nonneg_right (h5 _) hε.le)
          (div_nonneg (h2 _) hε.le) (div_nonneg hB hε2.le)
      _ = _ := by field_simp
  have hρs := dens_contDiff h1 a κ ε
  have hρc := dens_compact h3 a κ hε hε1
  have hρ1 := integral_dens h4 a κ hε
  refine ⟨fSi (densS _ hρs hρc), ?_, packet_norm hρs hρc hρ0 hρ1, fun x => ?_⟩
  · refine (packet_energy hρs hρc hρ0 hρ1 (L := (2 * Real.pi) ^ 2 * (2 * |κ| + 2) * ε ^ 2)
      (fun ξ h0 => ?_) hρB).trans_eq ?_
    · obtain ⟨b1, b2⟩ := dens_support h3 hε h0
      rw [hκ]; exact shell_bound hε21 b1 hε.le b2
    · field_simp
  · rw [wave_real]
    refine packet_close hρs hρc hρ0 hρ1 x fun ξ h0 => ?_
    obtain ⟨b1, b2⟩ := dens_support h3 hε h0
    have c2 : 2 * Real.pi * inner ℝ ξ x - k * l1 a x =
        2 * Real.pi * ((l1 a ξ - κ) * l1 a x + l2 a ξ * l2 a x) := by
      rw [inner_eq_l a, hκ]; ring
    rw [c2, abs_mul, abs_of_pos hπ]
    have c3 : |(l1 a ξ - κ) * l1 a x + l2 a ξ * l2 a x| ≤ ε * (|l1 a x| + |l2 a x|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, mul_add]
      have hεε : ε ^ 2 ≤ ε := by nlinarith
      exact add_le_add (mul_le_mul_of_nonneg_right (b1.trans hεε) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right b2 (abs_nonneg _))
    calc _ ≤ 2 * Real.pi * (ε * (|l1 a x| + |l2 a x|)) := mul_le_mul_of_nonneg_left c3 hπ.le
      _ = _ := by ring

/-! ### Zero-energy limits -/

/-- `F` is a bounded pointwise limit of `H²` fields with vanishing kinetic energy. -/
def Good (k : ℝ) (F : R2 → ℂ) : Prop := ∃ h : ℕ → Hsp 2,
  Tendsto (fun n => ‖Asp k (h n)‖) atTop (𝓝 0) ∧
  (∃ C, ∀ n, ∀ᵐ x ∂(volume : Measure R2), ‖vl (h n) x‖ ≤ C) ∧
  ∀ᵐ x ∂(volume : Measure R2), Tendsto (fun n => vl (h n) x) atTop (𝓝 (F x))

theorem good_zero (k : ℝ) : Good k fun _ => 0 := by
  have h0 : Asp k (0 : Hsp 2) = 0 := by
    have := Asp_smul k (0 : ℂ) (0 : Hsp 2); rwa [zero_smul, zero_smul] at this
  have h1 : ∀ᵐ x ∂(volume : Measure R2), vl (0 : Hsp 2) x = 0 := Lp.coeFn_zero ℂ 2 volume
  refine ⟨fun _ => 0, by simp only [h0, norm_zero]; exact tendsto_const_nhds,
    ⟨0, fun _ => ?_⟩, ?_⟩
  · filter_upwards [h1] with x hx; rw [hx, norm_zero]
  · filter_upwards [h1] with x hx; rw [hx]; exact tendsto_const_nhds

theorem Good.add {F G : R2 → ℂ} (hF : Good k F) (hG : Good k G) : Good k fun x => F x + G x := by
  obtain ⟨h, h1, ⟨C, h2⟩, h3⟩ := hF
  obtain ⟨g, g1, ⟨D, g2⟩, g3⟩ := hG
  have hadd : ∀ n, ∀ᵐ x ∂(volume : Measure R2), vl (h n + g n) x = vl (h n) x + vl (g n) x :=
    fun n => Lp.coeFn_add (vl (h n)) (vl (g n))
  refine ⟨fun n => h n + g n, ?_, ⟨C + D, fun n => ?_⟩, ?_⟩
  · have := h1.add g1
    rw [add_zero] at this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) this
    rw [Asp_add]; exact norm_add_le _ _
  · filter_upwards [h2 n, g2 n, hadd n] with x a1 a2 a3
    rw [a3]; exact (norm_add_le _ _).trans (add_le_add a1 a2)
  · filter_upwards [h3, g3, ae_all_iff.2 hadd] with x a1 a2 a3
    simp_rw [a3]; exact a1.add a2

theorem Good.smul {F : R2 → ℂ} (hF : Good k F) (c : ℂ) : Good k fun x => c * F x := by
  obtain ⟨h, h1, ⟨C, h2⟩, h3⟩ := hF
  have hs : ∀ n, ∀ᵐ x ∂(volume : Measure R2), vl (c • h n) x = c * vl (h n) x :=
    fun n => Lp.coeFn_smul c (vl (h n))
  refine ⟨fun n => c • h n, ?_, ⟨‖c‖ * C, fun n => ?_⟩, ?_⟩
  · have := h1.const_mul ‖c‖
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [Asp_smul, norm_smul]
  · filter_upwards [h2 n, hs n] with x a1 a3
    rw [a3, norm_mul]; exact mul_le_mul_of_nonneg_left a1 (norm_nonneg _)
  · filter_upwards [h3, ae_all_iff.2 hs] with x a1 a3
    simp_rw [a3]; exact a1.const_mul c

theorem good_wave (k a : ℝ) : Good k (wave k a) := by
  obtain ⟨η, h1, h2, h3, h4, B, hB, h5⟩ := exists_bump
  obtain ⟨K, hK, hp⟩ := packet_eps h1 h2 h3 h4 hB h5 k a
  have hε : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hε1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  choose h e1 e2 e3 using fun n : ℕ => hp _ (hε n) (hε1 n)
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hv : ∀ n, ∀ᵐ x ∂(volume : Measure R2), vl (ιS (h n)) x = h n x := fun n => by
    rw [vl_ιS]; exact coeFn_toL2 (h n)
  refine ⟨fun n => ιS (h n), ?_, ⟨1, fun n => ?_⟩, ?_⟩
  · have h6 : Tendsto (fun n => ‖Asp k (ιS (h n))‖ ^ 2) atTop (𝓝 0) := by
      have := hlim.const_mul K
      rw [mul_zero] at this
      exact squeeze_zero (fun _ => sq_nonneg _) e1 this
    have h7 := h6.sqrt
    rw [Real.sqrt_zero] at h7
    exact h7.congr fun n => Real.sqrt_sq (norm_nonneg _)
  · filter_upwards [hv n] with x hx; rw [hx]; exact e2 n x
  · filter_upwards [ae_all_iff.2 hv] with x hx
    simp_rw [hx]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have := hlim.mul_const (2 * Real.pi * (|l1 a x| + |l2 a x|))
    rw [zero_mul] at this
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => e3 n x) this

theorem integrable_wt (β γ : ℝ) (e : Hsp 2) : Integrable fun x => wt β γ (vl e x) := by
  have h1 := (integrable_sq_val (ofSp e)).const_mul (-2 * β)
  have h2 := (integrable_Q (ofSp e)).const_mul (3 * γ)
  exact h1.add h2

theorem Good.bound {F : R2 → ℂ} (hF : Good k F) :
    ∃ C, 0 ≤ C ∧ ∀ᵐ x ∂(volume : Measure R2), ‖F x‖ ≤ C := by
  obtain ⟨h, -, ⟨C, h2⟩, h3⟩ := hF
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [h3, ae_all_iff.2 h2] with x a1 a2
  exact (le_of_tendsto a1.norm (Eventually.of_forall a2)).trans (le_max_left _ _)

/-- Nonnegativity of the phase-averaged form passes to zero-energy limits. -/
theorem Good.form_nonneg {e : Hsp 2} (hpos : ∀ h, 0 ≤ Ha β γ k e h) {F : R2 → ℂ}
    (hF : Good k F) : 0 ≤ ∫ x, wt β γ (vl e x) * ‖F x‖ ^ 2 := by
  obtain ⟨h, h1, ⟨C, h2⟩, h3⟩ := hF
  have hW := integrable_wt β γ e
  have h4 : Tendsto (fun n => ∫ x, wt β γ (vl e x) * ‖vl (h n) x‖ ^ 2) atTop
      (𝓝 (∫ x, wt β γ (vl e x) * ‖F x‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖wt β γ (vl e x)‖ * C ^ 2)
      (fun n => hW.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (vl (h n))).norm.pow 2)) (hW.norm.mul_const _) (fun n => ?_) ?_
    · filter_upwards [h2 n] with x hx
      rw [norm_mul, norm_pow, norm_norm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (norm_nonneg _)
    · filter_upwards [h3] with x hx
      exact (hx.norm.pow 2).const_mul _
  have h5 : Tendsto (fun n => Ha β γ k e (h n)) atTop
      (𝓝 (0 ^ 2 + ∫ x, wt β γ (vl e x) * ‖F x‖ ^ 2)) := (h1.pow 2).add h4
  have h6 := ge_of_tendsto' h5 fun n => hpos (h n)
  simpa using h6

end ReyesMath.GC16EulerLagrange
