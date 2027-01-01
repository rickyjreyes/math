import MathProofs.GC16ShellPackets

/-!
# GC16: the multiplier of a constrained minimizer is strictly negative for `k ≠ 0`

At zero multiplier the phase-averaged second variation would be nonnegative on all superpositions
of plane waves on the shell `|ξ| = k`.  By analytic continuation in the angle these are dense, on
every ball, in the set containing the growing exponentials `exp(s x₁ + …)`; such an exponential
sees only the top part of the field, where the density is small and the weight is negative.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate
namespace ReyesMath.GC16EulerLagrange
open Sobolev Sobolev.H2 StrictBinding GC06SpectralMerging GC16Tube

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

/-! ### Density of real-angle waves -/

theorem continuous_wave2 (k : ℝ) : Continuous fun p : ℂ × R2 => wave k p.1 p.2 := by
  unfold wave; fun_prop

theorem continuous_wave (k : ℝ) (z : ℂ) : Continuous (wave k z) := by
  unfold wave; fun_prop

/-- Derivative of a wave in its angle. -/
noncomputable def dwave (k : ℝ) (z : ℂ) (x : R2) : ℂ :=
  wave k z x * (I * k * ((x 0 : ℂ) * -Complex.sin z + (x 1 : ℂ) * Complex.cos z))

theorem continuous_dwave2 (k : ℝ) : Continuous fun p : ℂ × R2 => dwave k p.1 p.2 := by
  unfold dwave wave; fun_prop

theorem hasDerivAt_wave (k : ℝ) (z : ℂ) (x : R2) :
    HasDerivAt (fun w => wave k w x) (dwave k z x) z :=
  ((((Complex.hasDerivAt_cos z).const_mul _).add
    ((Complex.hasDerivAt_sin z).const_mul _)).const_mul (I * k)).cexp

section Density
variable (R : ℝ)

/-- Lebesgue measure on a closed ball. -/
noncomputable abbrev muB (R : ℝ) : Measure R2 := volume.restrict (Metric.closedBall 0 R)

instance instFiniteMuB : IsFiniteMeasure (muB R) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩

theorem memLp_of_continuous {f : R2 → ℂ} (hf : Continuous f) : MemLp f 2 (muB R) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R2) R).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall hC))

/-- The restriction of a wave to a ball. -/
noncomputable def wL (k : ℝ) (z : ℂ) : Lp ℂ 2 (muB R) := (memLp_of_continuous R (continuous_wave k z)).toLp

theorem wL_ae (k : ℝ) (z : ℂ) : (wL R k z : R2 → ℂ) =ᵐ[muB R] wave k z := MemLp.coeFn_toLp _

theorem inner_wL (g : Lp ℂ 2 (muB R)) (k : ℝ) (z : ℂ) :
    inner ℂ g (wL R k z) = ∫ x, conj (g x) * wave k z x ∂(muB R) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [wL_ae R k z] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

theorem differentiable_inner_wL (g : Lp ℂ 2 (muB R)) (k : ℝ) :
    Differentiable ℂ fun z => inner ℂ g (wL R k z) := by
  intro z₀
  simp_rw [inner_wL]
  have hg : Integrable (fun x => g x) (muB R) := (Lp.memLp g).integrable (by norm_num)
  have hgc : AEStronglyMeasurable (fun x => conj (g x)) (muB R) :=
    Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ 1).prod
    (isCompact_closedBall (0 : R2) R)).exists_bound_of_continuousOn
      (continuous_dwave2 k).continuousOn
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : R2) R).exists_bound_of_continuousOn
      (continuous_wave k z₀).continuousOn
  have hball : ∀ᵐ x ∂(muB R), x ∈ Metric.closedBall (0 : R2) R := ae_restrict_mem measurableSet_closedBall
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := (muB R))
    (F := fun (z : ℂ) (x : R2) => conj (g x) * wave k z x)
    (F' := fun z x => conj (g x) * dwave k z x) (bound := fun x => ‖g x‖ * M) (x₀ := z₀)
    one_pos
    (Eventually.of_forall fun z => hgc.mul (continuous_wave k z).aestronglyMeasurable)
    ?_ (hgc.mul ((continuous_dwave2 k).comp (Continuous.prodMk_right z₀)).aestronglyMeasurable)
    ?_ (hg.norm.mul_const M) ?_
  · exact key.2.differentiableAt
  · refine (hg.norm.mul_const M₀).mono' (hgc.mul (continuous_wave k z₀).aestronglyMeasurable) ?_
    filter_upwards [hball] with x hx
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hM₀ x hx) (norm_nonneg _)
  · filter_upwards [hball] with x hx z hz
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hM (z, x) ⟨Metric.ball_subset_closedBall hz, hx⟩)
      (norm_nonneg _)
  · exact Eventually.of_forall fun x z _ => (hasDerivAt_wave k z x).const_mul _

/-- Complex-angle waves lie in the closed span of real-angle waves on every ball. -/
theorem wL_mem_closure (k : ℝ) (z : ℂ) :
    wL R k z ∈ (Submodule.span ℂ (Set.range fun a : ℝ => wL R k a)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro g hg
  have hreal : ∀ a : ℝ, inner ℂ g (wL R k a) = 0 := fun a => by
    have h := (Submodule.mem_orthogonal _ _).1 hg (wL R k a) (Submodule.subset_span ⟨a, rfl⟩)
    rw [← inner_conj_symm, h, map_zero]
  have hd := differentiable_inner_wL R g k
  have han : AnalyticOnNhd ℂ (fun z => inner ℂ g (wL R k z)) univ := fun z _ => hd.analyticAt z
  have hfr : ∃ᶠ z in 𝓝[≠] (0 : ℂ), inner ℂ g (wL R k z) = (0 : ℂ → ℂ) z := by
    have ht : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h := (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
        rwa [Complex.ofReal_zero] at h
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact Complex.ofReal_ne_zero.2 this.ne'
    exact ht.frequently (Eventually.of_forall fun n => hreal _).frequently
  have := han.eq_of_frequently_eq analyticOnNhd_const hfr
  exact congrFun this z

theorem good_of_mem_span {k : ℝ} {v : Lp ℂ 2 (muB R)}
    (hv : v ∈ Submodule.span ℂ (Set.range fun a : ℝ => wL R k a)) :
    ∃ F : R2 → ℂ, Good k F ∧ Continuous F ∧ (v : R2 → ℂ) =ᵐ[muB R] F := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, rfl⟩ := hv
    exact ⟨wave k a, good_wave k a, continuous_wave k a, wL_ae R k a⟩
  | zero => exact ⟨fun _ => 0, good_zero k, continuous_const, Lp.coeFn_zero _ _ _⟩
  | add v w _ _ h1 h2 =>
    obtain ⟨F, a1, a2, a3⟩ := h1
    obtain ⟨G, b1, b2, b3⟩ := h2
    refine ⟨fun x => F x + G x, a1.add b1, a2.add b2, ?_⟩
    filter_upwards [Lp.coeFn_add v w, a3, b3] with x c1 c2 c3
    rw [c1, Pi.add_apply, c2, c3]
  | smul c v _ h1 =>
    obtain ⟨F, a1, a2, a3⟩ := h1
    refine ⟨fun x => c * F x, a1.smul c, continuous_const.mul a2, ?_⟩
    filter_upwards [Lp.coeFn_smul c v, a3] with x c1 c2
    rw [c1, Pi.smul_apply, c2, smul_eq_mul]

theorem norm_sq_Lp (h : Lp ℂ 2 (muB R)) : ‖h‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 ∂(muB R) := by
  have h1 : (inner ℂ h h).re = ‖h‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) h
  rw [← h1, L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (h x)

/-- Approximation of a complex-angle wave on a ball by zero-energy limits. -/
theorem approx_wave (k : ℝ) (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : R2 → ℂ, Good k F ∧ Continuous F ∧ ∫ x in Metric.closedBall 0 R, ‖F x - wave k z x‖ ^ 2 < δ := by
  have hm := wL_mem_closure R k z
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hm
  obtain ⟨v, hv, hd⟩ := hm (Real.sqrt δ) (Real.sqrt_pos.2 hδ)
  obtain ⟨F, h1, h2, h3⟩ := good_of_mem_span R hv
  refine ⟨F, h1, h2, ?_⟩
  have e : ∫ x, ‖F x - wave k z x‖ ^ 2 ∂(muB R) = ‖v - wL R k z‖ ^ 2 := by
    rw [norm_sq_Lp]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub v (wL R k z), h3, wL_ae R k z] with x a1 a2 a3
    rw [a1, Pi.sub_apply, a2, a3]
  rw [e, ← dist_eq_norm, dist_comm]
  exact (Real.lt_sqrt dist_nonneg).1 hd

end Density

/-! ### The negative direction -/

theorem wt_le_of_small {β γ : ℝ} (hγ : 0 < γ) {z : ℂ} (h : ‖z‖ ^ 2 ≤ β / (2 * γ)) :
    wt β γ z ≤ -(β / 2) * ‖z‖ ^ 2 := by
  have h1 : γ * ‖z‖ ^ 2 ≤ β / 2 := by
    calc γ * ‖z‖ ^ 2 ≤ γ * (β / (2 * γ)) := mul_le_mul_of_nonneg_left h hγ.le
      _ = _ := by field_simp
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖z‖)
  rw [wt, show ‖z‖ ^ 4 = ‖z‖ ^ 2 * ‖z‖ ^ 2 by ring]
  nlinarith

/-- Above some height the field is small, but it is nonzero somewhere there. -/
theorem exists_top {g : R2 → ℂ} (hg : Continuous g) (h0 : Tendsto g (cocompact R2) (𝓝 0))
    {s : ℝ} (hs : 0 < s) (hne : ∃ x, g x ≠ 0) :
    ∃ (c : ℝ) (p : R2), c < p 1 ∧ g p ≠ 0 ∧ ∀ x : R2, c < x 1 → ‖g x‖ ^ 2 ≤ s := by
  set A := {x : R2 | s ≤ ‖g x‖ ^ 2} with hA
  have hAc : IsClosed A := isClosed_le continuous_const (hg.norm.pow 2)
  have hAk : IsCompact A := by
    have h1 : Tendsto (fun x => ‖g x‖ ^ 2) (cocompact R2) (𝓝 0) := by
      have := h0.norm.pow 2; simpa using this
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (h1.eventually_lt_const hs)
    refine hK.of_isClosed_subset hAc fun x hx => ?_
    by_contra hxK
    have h2 : ‖g x‖ ^ 2 < s := hKs hxK
    exact absurd h2 (not_lt.2 hx)
  have hc1 : Continuous fun x : R2 => x 1 := by fun_prop
  rcases A.eq_empty_or_nonempty with he | hne'
  · obtain ⟨p, hp⟩ := hne
    refine ⟨p 1 - 1, p, by linarith, hp, fun x _ => ?_⟩
    have : x ∉ A := by rw [he]; exact notMem_empty x
    exact (not_le.1 this).le
  · obtain ⟨q, hq, hmax⟩ := hAk.exists_isMaxOn hne' hc1.continuousOn
    have hgq : g q ≠ 0 := by
      intro h
      have : s ≤ ‖g q‖ ^ 2 := hq
      rw [h] at this; norm_num at this; linarith
    have hopen : IsOpen {x : R2 | g x ≠ 0} := isOpen_ne_fun hg continuous_const
    have hcur : Tendsto (fun t : ℝ => q + t • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : R2))
        (𝓝[>] 0) (𝓝 q) := by
      have : Continuous fun t : ℝ => q + t • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : R2) := by
        fun_prop
      have h := this.tendsto 0
      rw [zero_smul, add_zero] at h
      exact tendsto_nhdsWithin_of_tendsto_nhds h
    obtain ⟨t, ht1, ht2⟩ := ((hcur.eventually (hopen.mem_nhds hgq)).and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht2
    refine ⟨q 1, _, ?_, ht1, fun x hx => ?_⟩
    · simp; exact ht0
    · by_contra hc
      have hxA : x ∈ A := (not_le.1 hc).le
      exact absurd (hmax hxA) (not_le.2 hx)

theorem norm_wave_sq (k τ : ℝ) (x : R2) :
    ‖wave k ((τ : ℂ) * I) x‖ ^ 2 = Real.exp (-(2 * k * Real.sinh τ) * x 1) := by
  rw [wave, Complex.norm_exp, ← Real.exp_nat_mul, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  congr 1
  have e : ∀ c s : ℝ, I * (k : ℂ) * ((x 0 : ℂ) * (c : ℂ) + (x 1 : ℂ) * ((s : ℂ) * I)) =
      ((k * x 0 * c : ℝ) : ℂ) * I + ((-(k * x 1 * s) : ℝ) : ℂ) := fun c s => by
    push_cast; linear_combination (k * x 1 * (s : ℂ)) * Complex.I_sq
  rw [e]
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, Complex.ofReal_re]
  push_cast; ring

/-- There is a complex-angle wave on which the weighted form over a ball is negative. -/
theorem exists_negative_wave {W : R2 → ℝ} {G : R2 → ℂ} (hk : k ≠ 0) {b M R c : ℝ} {p : R2}
    (hW : Continuous W) (hG : Continuous G) (hb : 0 < b) (hM : 0 ≤ M) (hWM : ∀ x, W x ≤ M)
    (hc : c < p 1) (hp : G p ≠ 0) (hWc : ∀ x : R2, c < x 1 → W x ≤ -b * ‖G x‖ ^ 2)
    (hR : ‖p‖ + 1 ≤ R) :
    ∃ z : ℂ, ∫ x in Metric.closedBall (0 : R2) R, W x * ‖wave k z x‖ ^ 2 < 0 := by
  -- a small ball around `p`
  set d := (p 1 - c) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set m := ‖G p‖ ^ 2 / 2 with hm
  have hm0 : 0 < m := by rw [hm]; positivity
  have hev : ∀ᶠ x in 𝓝 p, c + d < x 1 ∧ m < ‖G x‖ ^ 2 := by
    have h1 : Continuous fun x : R2 => x 1 := by fun_prop
    exact (h1.continuousAt.eventually_const_lt (by rw [hd]; linarith)).and
      ((hG.norm.pow 2).continuousAt.eventually_const_lt (by rw [hm]; have : 0 < ‖G p‖ ^ 2 := by positivity
                                                            linarith))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set ρ := min r 1 with hρ
  have hρ0 : 0 < ρ := lt_min hr one_pos
  set P := Metric.ball p ρ with hP
  set B := Metric.closedBall (0 : R2) R with hB
  have hPB : P ⊆ B := fun x hx => by
    rw [hB, mem_closedBall_zero_iff]
    have h1 : dist x p < 1 := (Metric.mem_ball.1 hx).trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h1
    calc ‖x‖ = ‖(x - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ R := by linarith
  have hPpos : 0 < volume.real P :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume p hρ0).ne' measure_ball_lt_top.ne
  set vB := volume.real B with hvB
  -- choose the growth rate
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ M * vB < b * m * volume.real P * Real.exp (2 * s * d) := by
    have h1 : Tendsto (fun s : ℝ => b * m * volume.real P * Real.exp (2 * s * d)) atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) (Real.tendsto_exp_atTop.comp ?_)
      exact (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const hd0
    obtain ⟨s, h2, h3⟩ := ((eventually_ge_atTop (0 : ℝ)).and (h1.eventually_gt_atTop (M * vB))).exists
    exact ⟨s, h2, h3⟩
  refine ⟨((Real.arsinh (-s / k) : ℝ) : ℂ) * I, ?_⟩
  have hwv : ∀ x, ‖wave k (((Real.arsinh (-s / k) : ℝ) : ℂ) * I) x‖ ^ 2 =
      Real.exp (2 * s * c) * Real.exp (2 * s * (x 1 - c)) := fun x => by
    rw [norm_wave_sq, Real.sinh_arsinh, ← Real.exp_add]; congr 1; field_simp; ring
  simp_rw [hwv]
  have e1 : ∀ x : R2, W x * (Real.exp (2 * s * c) * Real.exp (2 * s * (x 1 - c))) =
      Real.exp (2 * s * c) * (W x * Real.exp (2 * s * (x 1 - c))) := fun x => by ring
  simp_rw [e1]
  rw [integral_const_mul]
  refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
  have hpt : ∀ x ∈ B, W x * Real.exp (2 * s * (x 1 - c)) ≤
      M - P.indicator (fun _ => b * m * Real.exp (2 * s * d)) x := by
    intro x _
    by_cases hxP : x ∈ P
    · rw [indicator_of_mem hxP]
      obtain ⟨h1, h2⟩ := hball x (Metric.ball_subset_ball (min_le_left _ _) hxP)
      have h3 := hWc x (by linarith)
      have h4 : W x ≤ -(b * m) := by nlinarith
      have h5 : Real.exp (2 * s * d) ≤ Real.exp (2 * s * (x 1 - c)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have h6 : 0 < b * m := by positivity
      have h7 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (2 * s * (x 1 - c))).le
      have h8 := mul_le_mul_of_nonneg_left h5 h6.le
      linarith
    · rw [indicator_of_notMem hxP, sub_zero]
      rcases le_or_gt (x 1) c with h1 | h1
      · have h2 : Real.exp (2 * s * (x 1 - c)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        rcases le_or_gt (W x) 0 with h3 | h3
        · exact (mul_nonpos_of_nonpos_of_nonneg h3 (Real.exp_pos _).le).trans hM
        · exact (mul_le_of_le_one_right h3.le h2).trans (hWM x)
      · have h3 := hWc x h1
        have h4 : W x ≤ 0 := h3.trans (by have : 0 ≤ b * ‖G x‖ ^ 2 := by positivity
                                          linarith)
        exact (mul_nonpos_of_nonpos_of_nonneg h4 (Real.exp_pos _).le).trans hM
  have hfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have i1 : IntegrableOn (fun x : R2 => W x * Real.exp (2 * s * (x 1 - c))) B :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_closedBall _ _)
  have i2 : IntegrableOn (fun _ : R2 => M) B := integrableOn_const hfin
  have i3 : IntegrableOn (P.indicator fun _ => b * m * Real.exp (2 * s * d)) B :=
    (integrableOn_const hfin).indicator Metric.isOpen_ball.measurableSet
  have h1 := setIntegral_mono_on i1 (i2.sub i3) measurableSet_closedBall hpt
  refine h1.trans_lt ?_
  have h2 : ∫ x in B, M - P.indicator (fun _ => b * m * Real.exp (2 * s * d)) x =
      M * vB - b * m * Real.exp (2 * s * d) * volume.real P := by
    rw [integral_sub i2 i3, setIntegral_const, setIntegral_indicator Metric.isOpen_ball.measurableSet,
      inter_eq_right.2 hPB, setIntegral_const, smul_eq_mul, smul_eq_mul]
    ring
  change ∫ x in B, M - P.indicator (fun _ => b * m * Real.exp (2 * s * d)) x < 0
  rw [h2]; linarith

/-- **The multiplier of a constrained minimizer is strictly negative when `k ≠ 0`.** -/
theorem multiplier_neg (hβ : 0 < β) (hγ : 0 < γ) (hk : k ≠ 0) {U : H2 2} (hM : 0 < M U)
    (hU : energy β γ k U = Imin β γ k (M U)) : multiplier β γ k U < 0 := by
  refine lt_of_le_of_ne (multiplier_nonpos hβ hγ U hM hU
    (GC06PairExtraction.ordinary_subadditive hβ hγ)) fun hω => ?_
  set e := toSp U with he
  obtain ⟨g, hg, hg0, hge⟩ := exists_cont_rep e
  set W : R2 → ℝ := fun x => wt β γ (g x) with hWdef
  have hWc : Continuous W := (continuous_wt β γ).comp hg
  have hWe : (fun x => wt β γ (vl e x)) =ᵐ[volume] W := by
    filter_upwards [hge] with x hx; rw [hWdef, hx]
  have hWi : Integrable W := (integrable_wt β γ e).congr hWe
  have hne : ∃ x, g x ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    refine hM.ne' ?_
    have h1 : M U = ‖vl e‖ ^ 2 := rfl
    rw [h1, norm_sq_L2, integral_congr_ae (g := fun _ => (0 : ℝ))
      (by filter_upwards [hge] with x hx; rw [hx, hcon x]; simp)]
    simp
  have hs : 0 < β / (2 * γ) := by positivity
  obtain ⟨c, p, hcp, hgp, hsmall⟩ := exists_top hg hg0 hs hne
  -- uniform bound of the weight
  have hgb : ∀ x, ‖g x‖ ≤ ‖e‖ := forall_norm_le_of_ae hg (by
    filter_upwards [hge, ae_norm_vl_le e] with x h1 h2; rwa [← h1])
  set Mw := 2 * |β| * ‖e‖ ^ 2 + 3 * |γ| * ‖e‖ ^ 4 with hMw
  have hMw0 : 0 ≤ Mw := by positivity
  have hWb : ∀ x, |W x| ≤ Mw := fun x => abs_wt_le β γ (hgb x)
  -- a large ball outside which the weight is nonpositive
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℝ, ‖p‖ + 1 ≤ R ∧ ∀ x : R2, R < ‖x‖ → W x ≤ 0 := by
    have h1 : Tendsto (fun x => ‖g x‖ ^ 2) (cocompact R2) (𝓝 0) := by
      have := hg0.norm.pow 2; simpa using this
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (h1.eventually_lt_const hs)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨max R (‖p‖ + 1), le_max_right _ _, fun x hx => ?_⟩
    have hxK : x ∉ K := fun h => by
      have := mem_closedBall_zero_iff.1 (hR h)
      exact absurd ((le_max_left _ _).trans_lt hx) (not_lt.2 this)
    have h2 : ‖g x‖ ^ 2 ≤ β / (2 * γ) := (hKs hxK : _ < _).le
    refine (wt_le_of_small hγ h2).trans ?_
    have : 0 ≤ β / 2 * ‖g x‖ ^ 2 := by positivity
    linarith
  obtain ⟨z, hz⟩ := exists_negative_wave (k := k) hk hWc hg
    (by positivity : 0 < β / 2) hMw0 (fun x => (le_abs_self _).trans (hWb x)) hcp hgp
    (fun x hx => wt_le_of_small hγ (hsmall x hx)) hR1
  set B := Metric.closedBall (0 : R2) R with hB
  set N := ∫ x in B, W x * ‖wave k z x‖ ^ 2 with hN
  set L := ∫ x in B, ‖wave k z x‖ ^ 2 with hL
  have hL0 : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
  -- parameters
  set a := -N / (2 * (Mw * L + 1)) with ha
  have hML : 0 ≤ Mw * L := mul_nonneg hMw0 hL0
  have ha0 : 0 < a := div_pos (by linarith) (by linarith)
  have ha1 : Mw * L * a ≤ -N / 2 := by
    rw [ha, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  set q := Mw * (1 / a + 1) + 1 with hq
  have hq0 : 0 < q := by
    have : 0 ≤ Mw * (1 / a + 1) := mul_nonneg hMw0 (by positivity)
    linarith
  obtain ⟨F, hF, hFc, hFa⟩ := approx_wave R k z (δ := -N / 4 / q) (div_pos (by linarith) hq0)
  set η := ∫ x in B, ‖F x - wave k z x‖ ^ 2 with hη
  have hη0 : 0 ≤ η := integral_nonneg fun _ => sq_nonneg _
  have hηq : q * η < -N / 4 := by
    rw [lt_div_iff₀ hq0] at hFa; linarith
  -- positivity of the full form
  have hpos := hF.form_nonneg (β := β) (γ := γ) (e := e) (Ha_nonneg hβ hγ hM hU hω)
  have hpos' : 0 ≤ ∫ x, W x * ‖F x‖ ^ 2 := by
    refine hpos.trans_eq (integral_congr_ae ?_)
    filter_upwards [hWe] with x hx; rw [hx]
  obtain ⟨CF, hCF, hFb⟩ := hF.bound
  have hiF : Integrable fun x => W x * ‖F x‖ ^ 2 := by
    refine (hWi.norm.mul_const (CF ^ 2)).mono'
      (hWc.mul (hFc.norm.pow 2)).aestronglyMeasurable ?_
    filter_upwards [hFb] with x hx
    rw [norm_mul, norm_pow, norm_norm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (norm_nonneg _)
  have hsplit := integral_add_compl (measurableSet_closedBall : MeasurableSet B) hiF
  have hout : ∫ x in Bᶜ, W x * ‖F x‖ ^ 2 ≤ 0 := by
    refine setIntegral_nonpos measurableSet_closedBall.compl fun x hx => ?_
    have h1 : R < ‖x‖ := by
      rw [hB, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx; exact hx
    exact mul_nonpos_of_nonpos_of_nonneg (hR2 x h1) (sq_nonneg _)
  -- comparison on the ball
  have hK : IsCompact B := isCompact_closedBall _ _
  have hwc := continuous_wave k z
  have j1 : IntegrableOn (fun x => W x * ‖F x‖ ^ 2) B := hiF.integrableOn
  have j2 : IntegrableOn (fun x => W x * ‖wave k z x‖ ^ 2) B :=
    (hWc.mul (hwc.norm.pow 2)).continuousOn.integrableOn_compact hK
  have j3 : IntegrableOn (fun x => ‖wave k z x‖ ^ 2) B :=
    (hwc.norm.pow 2).continuousOn.integrableOn_compact hK
  have j4 : IntegrableOn (fun x => ‖F x - wave k z x‖ ^ 2) B :=
    ((hFc.sub hwc).norm.pow 2).continuousOn.integrableOn_compact hK
  have hcmp : ∫ x in B, W x * ‖F x‖ ^ 2 ≤
      ∫ x in B, (W x * ‖wave k z x‖ ^ 2 + (Mw * a * ‖wave k z x‖ ^ 2 +
        Mw * (1 / a + 1) * ‖F x - wave k z x‖ ^ 2)) := by
    refine setIntegral_mono_on j1 (j2.add ((j3.const_mul _).add (j4.const_mul _)))
      measurableSet_closedBall fun x _ => ?_
    set u := wave k z x
    set t := ‖F x - u‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    have h1 : ‖F x‖ ≤ ‖u‖ + t := by
      calc ‖F x‖ = ‖u + (F x - u)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have h2 : ‖u‖ ≤ ‖F x‖ + t := by
      calc ‖u‖ = ‖F x - (F x - u)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    have h3 : 2 * ‖u‖ * t ≤ a * ‖u‖ ^ 2 + 1 / a * t ^ 2 := by
      have h4 : 0 ≤ 1 / a * (a * ‖u‖ - t) ^ 2 := by positivity
      have h5 : 1 / a * (a * ‖u‖ - t) ^ 2 = a * ‖u‖ ^ 2 - 2 * ‖u‖ * t + 1 / a * t ^ 2 := by
        field_simp; ring
      linarith
    have h6 : |‖F x‖ ^ 2 - ‖u‖ ^ 2| ≤ a * ‖u‖ ^ 2 + (1 / a + 1) * t ^ 2 := by
      have h7 : |‖F x‖ - ‖u‖| ≤ t := by rw [abs_le]; constructor <;> linarith
      have h8 : |‖F x‖ + ‖u‖| ≤ 2 * ‖u‖ + t := by
        rw [abs_of_nonneg (by positivity)]; linarith
      have h9 : ‖F x‖ ^ 2 - ‖u‖ ^ 2 = (‖F x‖ - ‖u‖) * (‖F x‖ + ‖u‖) := by ring
      rw [h9, abs_mul]
      calc _ ≤ t * (2 * ‖u‖ + t) := mul_le_mul h7 h8 (abs_nonneg _) ht0
        _ ≤ _ := by linarith
    have h10 : W x * (‖F x‖ ^ 2 - ‖u‖ ^ 2) ≤ Mw * (a * ‖u‖ ^ 2 + (1 / a + 1) * t ^ 2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul (hWb x) h6 (abs_nonneg _) hMw0
    linarith
  have hval : ∫ x in B, (W x * ‖wave k z x‖ ^ 2 + (Mw * a * ‖wave k z x‖ ^ 2 +
        Mw * (1 / a + 1) * ‖F x - wave k z x‖ ^ 2)) =
      N + (Mw * a * L + Mw * (1 / a + 1) * η) := by
    have j5 := (j3.const_mul (Mw * a)).add (j4.const_mul (Mw * (1 / a + 1)))
    rw [hN, hL, hη, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (j3.const_mul (Mw * a)) (j4.const_mul (Mw * (1 / a + 1)))]
    exact integral_add j2 j5
  rw [hval] at hcmp
  have h1 : Mw * (1 / a + 1) * η ≤ q * η := mul_le_mul_of_nonneg_right (by linarith) hη0
  linarith

end ReyesMath.GC16EulerLagrange
