import MathProofs.GC03Homog

/-!
# Three measure-theoretic tools

A generalized dominated convergence theorem, joint measurability of functions that are continuous
in `x` and measurable in `t`, and the chain rule along absolutely continuous curves.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section
namespace ReyesMath.GC03

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- Dominated convergence with a convergent sequence of majorants. -/
theorem gen_dct {F : ℕ → Rd → ℂ} {f : Rd → ℂ} {g : ℕ → Rd → ℝ} {g₀ : Rd → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) volume) (hg : ∀ n, Integrable (g n)) (hg₀ : Integrable g₀)
    (hb : ∀ n, ∀ᵐ x ∂(volume : Measure Rd), ‖F n x‖ ≤ g n x)
    (hFl : ∀ᵐ x ∂(volume : Measure Rd), Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hgl : ∀ᵐ x ∂(volume : Measure Rd), Tendsto (fun n => g n x) atTop (𝓝 (g₀ x)))
    (hgi : Tendsto (fun n => ∫ x, g n x) atTop (𝓝 (∫ x, g₀ x))) :
    Integrable f ∧ Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ x, f x)) := by
  have hfm : AEStronglyMeasurable f volume := aestronglyMeasurable_of_tendsto_ae atTop hF hFl
  have hg0 : ∀ᵐ x ∂(volume : Measure Rd), ∀ n, 0 ≤ g n x := by
    filter_upwards [ae_all_iff.2 hb] with x hx n using (norm_nonneg _).trans (hx n)
  have hg00 : ∀ᵐ x ∂(volume : Measure Rd), 0 ≤ g₀ x := by
    filter_upwards [hg0, hgl] with x hx hl using ge_of_tendsto' hl hx
  have hfb : ∀ᵐ x ∂(volume : Measure Rd), ‖f x‖ ≤ g₀ x := by
    filter_upwards [ae_all_iff.2 hb, hFl, hgl] with x h1 h2 h3
    exact le_of_tendsto_of_tendsto' h2.norm h3 h1
  have hfi : Integrable f := hg₀.mono' hfm hfb
  refine ⟨hfi, ?_⟩
  -- the positive part of `g₀ - g n`
  have h1 : Tendsto (fun n => ∫ x, max (g₀ x - g n x) 0) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := (volume : Measure Rd))
      (F := fun n x => max (g₀ x - g n x) 0) (f := fun _ => (0 : ℝ)) g₀
      (fun n => (hg₀.aestronglyMeasurable.sub (hg n).aestronglyMeasurable).sup aestronglyMeasurable_const)
      hg₀ (fun n => by
        filter_upwards [hg0, hg00] with x a1 a2
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [a1 n]) a2) (by
        filter_upwards [hgl] with x hx
        have h3 : Tendsto (fun n => g₀ x - g n x) atTop (𝓝 (g₀ x - g₀ x)) := hx.const_sub _
        have h2 := h3.max (tendsto_const_nhds (x := (0 : ℝ)))
        simpa using h2)
    simpa using this
  have h2 : Tendsto (fun n => ∫ x, |g n x - g₀ x|) atTop (𝓝 0) := by
    have e : ∀ n, ∫ x, |g n x - g₀ x| = (∫ x, g n x) - (∫ x, g₀ x) + 2 * ∫ x, max (g₀ x - g n x) 0 := by
      intro n
      have i1 : Integrable fun x => max (g₀ x - g n x) 0 := (hg₀.sub (hg n)).pos_part
      have i2 : Integrable fun x => g n x - g₀ x := (hg n).sub hg₀
      rw [← integral_const_mul, ← integral_sub (hg n) hg₀, ← integral_add i2 (i1.const_mul 2)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rcases le_total (g₀ x) (g n x) with h | h
      · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
      · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    simp only [e]
    have := (hgi.sub_const (∫ x, g₀ x)).add (h1.const_mul 2)
    simpa using this
  have hFi : ∀ n, Integrable (F n) := fun n => (hg n).mono' (hF n) (hb n)
  have h3 : Tendsto (fun n => ∫ x, max (‖F n x - f x‖ - |g n x - g₀ x|) 0) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := (volume : Measure Rd))
      (F := fun n x => max (‖F n x - f x‖ - |g n x - g₀ x|) 0) (f := fun _ => (0 : ℝ)) (fun x => 2 * g₀ x)
      (fun n => (((hF n).sub hfm).norm.sub
        ((hg n).aestronglyMeasurable.sub hg₀.aestronglyMeasurable).norm).sup aestronglyMeasurable_const)
      (hg₀.const_mul 2) (fun n => by
        filter_upwards [hb n, hfb, hg00] with x a1 a2 a3
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (by linarith)
        have h4 := norm_sub_le (F n x) (f x)
        have h5 := le_abs_self (g n x - g₀ x)
        linarith) (by
        filter_upwards [hFl, hgl] with x a1 a2
        have b1 : Tendsto (fun n => ‖F n x - f x‖) atTop (𝓝 0) := by
          simpa using (a1.sub_const (f x)).norm
        have b2 : Tendsto (fun n => |g n x - g₀ x|) atTop (𝓝 0) := by
          simpa using (a2.sub_const (g₀ x)).abs
        have h2 := (b1.sub b2).max (tendsto_const_nhds (x := (0 : ℝ)))
        simpa using h2)
    simpa using this
  have h4 : Tendsto (fun n => ∫ x, ‖F n x - f x‖) atTop (𝓝 0) := by
    have h5 := h3.add h2
    rw [add_zero] at h5
    refine squeeze_zero (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_) h5
    have i1 : Integrable fun x => |g n x - g₀ x| := ((hg n).sub hg₀).abs
    have i2 : Integrable fun x => max (‖F n x - f x‖ - |g n x - g₀ x|) 0 :=
      (((hFi n).sub hfi).norm.sub i1).pos_part
    rw [← integral_add i2 i1]
    refine integral_mono ((hFi n).sub hfi).norm (i2.add i1) fun x => ?_
    simp only [Pi.add_apply]
    have := le_max_left (‖F n x - f x‖ - |g n x - g₀ x|) 0
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h4
  rw [← integral_sub (hFi n) hfi]
  exact norm_integral_le_integral_norm _

/-- A function continuous in `x` and measurable in `t` is jointly measurable, up to a null set of
times. -/
theorem joint_meas {μ : Measure ℝ} {g : ℝ → Rd → ℂ} (hc : ∀ᵐ s ∂μ, Continuous (g s))
    (hm : ∀ x, AEStronglyMeasurable (fun s => g s x) μ) :
    ∃ G : ℝ → Rd → ℂ, StronglyMeasurable (Function.uncurry G) ∧ (∀ s, Continuous (G s)) ∧
      ∀ᵐ s ∂μ, G s = g s := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Rd, DenseRange D := ⟨_, TopologicalSpace.denseRange_denseSeq Rd⟩
  have h1 : ∀ᵐ s ∂μ, Continuous (g s) ∧ ∀ k, g s (D k) = (hm (D k)).mk _ s :=
    hc.and (ae_all_iff.2 fun k => (hm (D k)).ae_eq_mk)
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have h2 : ∀ s, s ∉ N → Continuous (g s) ∧ ∀ k, g s (D k) = (hm (D k)).mk _ s := fun s hs => by
    by_contra h; exact hs (hN1 h)
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Rd → ℂ, G = fun s => if s ∈ N then 0 else g s := ⟨_, rfl⟩
  have hGc : ∀ s, Continuous (G s) := fun s => by
    rw [hG]; simp only
    split_ifs with h
    · exact continuous_const
    · exact (h2 s h).1
  have hGD : ∀ k, Measurable fun s => G s (D k) := fun k => by
    have h3 : (fun s => G s (D k)) = Nᶜ.indicator fun s => (hm (D k)).mk _ s := by
      funext s
      rw [hG]; simp only [indicator, mem_compl_iff]
      split_ifs with h
      · rfl
      · exact (h2 s h).2 k
    rw [h3]
    exact (hm (D k)).stronglyMeasurable_mk.measurable.indicator hN2.compl
  have hGm : ∀ x, Measurable fun s => G s x := fun x => by
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_seq_limit.1 (hD x)
    choose k hk using hz1
    refine measurable_of_tendsto_metrizable (fun j => hGD (k j)) (tendsto_pi_nhds.2 fun s => ?_)
    have := ((hGc s).tendsto x).comp hz2
    refine this.congr fun j => ?_
    simp only [Function.comp_apply, hk]
  refine ⟨G, ?_, hGc, ?_⟩
  · have h3 := measurable_uncurry_of_continuous_of_measurable (u := fun x s => G s x) hGc hGm
    exact (h3.comp measurable_swap).stronglyMeasurable
  · have h3 : ∀ᵐ s ∂μ, s ∉ N := by rw [ae_iff]; simpa using hN3
    filter_upwards [h3] with s hs
    rw [hG]; simp only [if_neg hs]

/-- **Chain rule along an absolutely continuous curve.** -/
theorem chain_ac {w : ℝ × ℂ → ℝ} (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) {g : ℝ → ℂ}
    {T : ℝ} (hg : IntegrableOn g (Icc 0 T)) (y₀ : ℂ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    w (t, y₀ + ∫ τ in (0 : ℝ)..t, g τ) - w (0, y₀) =
      ∫ s in (0 : ℝ)..t, fderiv ℝ w (s, y₀ + ∫ τ in (0 : ℝ)..s, g τ) (1, g s) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hDc : Continuous (fderiv ℝ w) := hw.continuous_fderiv le_rfl
  have hDs : HasCompactSupport (fderiv ℝ w) := hwc.fderiv ℝ
  obtain ⟨K, hK⟩ := hDc.bounded_above_of_compact_support hDs
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hU : UniformContinuous (fderiv ℝ w) := hDs.uniformContinuous_of_continuous hDc
  have hLip : ∀ a b, |w a - w b| ≤ K * ‖a - b‖ := fun a b => by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := w) (s := univ) (C := K)
      (fun x _ => (hw.differentiable le_rfl) x) (fun x _ => hK x) convex_univ (mem_univ b) (mem_univ a)
    exact this
  obtain ⟨G, hG⟩ : ∃ G, G = (Icc 0 T).indicator g := ⟨_, rfl⟩
  have hGi : Integrable G := hG ▸ (integrable_indicator_iff measurableSet_Icc).2 hg
  have hsub : ∀ s ∈ Icc 0 T, ∫ τ in (0 : ℝ)..s, g τ = ∫ τ in (0 : ℝ)..s, G τ := fun s hs => by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hs.1] at hτ
    have hm : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hs.2⟩
    rw [hG, indicator_of_mem hm]
  obtain ⟨y, hy⟩ : ∃ y : ℝ → ℂ, y = fun s => y₀ + ∫ τ in (0 : ℝ)..s, G τ := ⟨_, rfl⟩
  have hyc : Continuous y := by
    rw [hy]; exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => hGi.intervalIntegrable) 0)
  have e1 : ∫ s in (0 : ℝ)..t, fderiv ℝ w (s, y₀ + ∫ τ in (0 : ℝ)..s, g τ) (1, g s) =
      ∫ s in (0 : ℝ)..t, fderiv ℝ w (s, y s) (1, G s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [hsub s hs', hy, hG, indicator_of_mem hs']
  rw [e1, hsub t ht, show y₀ + ∫ τ in (0 : ℝ)..t, G τ = y t by rw [hy],
    show w (0, y₀) = w (0, y 0) by rw [hy]; simp]
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * K + (T + ∫ s, ‖G s‖) + K := ⟨_, rfl⟩
  have hGn : 0 ≤ ∫ s, ‖G s‖ := integral_nonneg fun s => norm_nonneg _
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hpair : ∀ z : ℂ, ‖((1 : ℝ), z)‖ ≤ 1 + ‖z‖ := fun z => by
    rw [Prod.norm_def]; simp only [norm_one]
    exact max_le (by linarith [norm_nonneg z]) (by linarith)
  have main : ∀ ε > 0, |w (t, y t) - w (0, y 0) - ∫ s in (0 : ℝ)..t, fderiv ℝ w (s, y s) (1, G s)| ≤
      ε * C := by
    intro ε hε
    obtain ⟨η, hη, hη2⟩ := Metric.uniformContinuous_iff.1 hU ε hε
    obtain ⟨h, h1, h2, h3, h4⟩ := hGi.exists_hasCompactSupport_integral_sub_le
      (ε := min ε (η / 2)) (lt_min hε (half_pos hη))
    have h2a : ∫ s, ‖G s - h s‖ ≤ ε := h2.trans (min_le_left _ _)
    have h2b : ∫ s, ‖G s - h s‖ < η := (h2.trans (min_le_right _ _)).trans_lt (by linarith)
    obtain ⟨z, hz⟩ : ∃ z : ℝ → ℂ, z = fun s => y₀ + ∫ τ in (0 : ℝ)..s, h τ := ⟨_, rfl⟩
    have hzd : ∀ s, HasDerivAt z (h s) s := fun s => by
      rw [hz]
      exact (intervalIntegral.integral_hasDerivAt_right (h3.intervalIntegrable _ _)
        (h3.stronglyMeasurableAtFilter _ _) h3.continuousAt).const_add y₀
    have hzc : Continuous z := continuous_iff_continuousAt.2 fun s => (hzd s).continuousAt
    have hyz : ∀ s, ‖y s - z s‖ ≤ ∫ s, ‖G s - h s‖ := fun s => by
      rw [hy, hz]; simp only
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hGi.intervalIntegrable
        (h3.intervalIntegrable _ _)]
      refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
      exact setIntegral_le_integral (hGi.sub h4).norm (Eventually.of_forall fun _ => norm_nonneg _)
    have hzw : ∀ s, HasDerivAt (fun s => w (s, z s)) (fderiv ℝ w (s, z s) (1, h s)) s := fun s => by
      have a1 : HasDerivAt (fun s : ℝ => (s, z s)) (1, h s) s := (hasDerivAt_id s).prodMk (hzd s)
      exact (((hw.differentiable le_rfl) (s, z s)).hasFDerivAt).comp_hasDerivAt s a1
    have cz : Continuous fun s => fderiv ℝ w (s, z s) (1, h s) :=
      (hDc.comp (continuous_id.prodMk hzc)).clm_apply (continuous_const.prodMk h3)
    have f1 : ∫ s in (0 : ℝ)..t, fderiv ℝ w (s, z s) (1, h s) = w (t, z t) - w (0, z 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hzw s) (cz.intervalIntegrable _ _)
    have my : Continuous fun s => fderiv ℝ w (s, y s) := hDc.comp (continuous_id.prodMk hyc)
    have iy : Integrable (fun s => fderiv ℝ w (s, y s) (1, G s)) (volume.restrict (Ioc 0 t)) := by
      have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) := ⟨by simp⟩
      have b1 : Integrable (fun s => K * (1 + ‖G s‖)) (volume.restrict (Ioc 0 t)) :=
        ((integrable_const 1).add hGi.norm.integrableOn).const_mul K
      refine b1.mono' ?_ (Eventually.of_forall fun s => ?_)
      · exact (ContinuousLinearMap.aestronglyMeasurable_comp₂ (ContinuousLinearMap.apply ℝ ℝ).flip
          my.aestronglyMeasurable (aestronglyMeasurable_const.prodMk hGi.aestronglyMeasurable.restrict))
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hK _) (hpair _) (norm_nonneg _) hK0)
    have f2 : |(∫ s in (0 : ℝ)..t, fderiv ℝ w (s, y s) (1, G s)) -
        ∫ s in (0 : ℝ)..t, fderiv ℝ w (s, z s) (1, h s)| ≤ ε * (T + ∫ s, ‖G s‖) + K * ε := by
      have iz : Integrable (fun s => fderiv ℝ w (s, z s) (1, h s)) (volume.restrict (Ioc 0 t)) :=
        (cz.intervalIntegrable 0 t).1
      have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) := ⟨by simp⟩
      have b1 : Integrable (fun s => ε * (1 + ‖G s‖)) (volume.restrict (Ioc 0 t)) :=
        ((integrable_const 1).add hGi.norm.integrableOn).const_mul ε
      have b2 : Integrable (fun s => K * ‖G s - h s‖) (volume.restrict (Ioc 0 t)) :=
        ((hGi.sub h4).norm.integrableOn).const_mul K
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        ← integral_sub iy iz, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (b1.add b2) (Eventually.of_forall fun s => ?_)).trans ?_
      · have c1 : fderiv ℝ w (s, y s) (1, G s) - fderiv ℝ w (s, z s) (1, h s) =
            (fderiv ℝ w (s, y s) - fderiv ℝ w (s, z s)) (1, G s) +
              fderiv ℝ w (s, z s) (0, G s - h s) := by
          have c2 : ((0 : ℝ), G s - h s) = (1, G s) - (1, h s) := by
            rw [Prod.mk_sub_mk, sub_self]
          rw [c2, map_sub, ContinuousLinearMap.sub_apply]; ring
        rw [c1]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ (hpair _) (norm_nonneg _) hε.le)
          have c3 : dist (s, y s) (s, z s) < η := by
            rw [Prod.dist_eq, dist_self, dist_eq_norm]
            exact max_lt hη ((hyz s).trans_lt h2b)
          have := hη2 c3
          rw [dist_eq_norm] at this; exact this.le
        · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hK _) ?_ (norm_nonneg _) hK0)
          rw [Prod.norm_def]; simp
      · simp only [Pi.add_apply]
        rw [integral_add b1 b2, integral_const_mul, integral_const_mul, integral_add (integrable_const 1)
          hGi.norm.integrableOn]
        have c4 : ∫ _ in Ioc (0 : ℝ) t, (1 : ℝ) ≤ T := by
          simp [ht.1, ht.2]
        have c5 : ∫ s in Ioc (0 : ℝ) t, ‖G s‖ ≤ ∫ s, ‖G s‖ :=
          setIntegral_le_integral hGi.norm (Eventually.of_forall fun _ => norm_nonneg _)
        have c6 : ∫ s in Ioc (0 : ℝ) t, ‖G s - h s‖ ≤ ε :=
          (setIntegral_le_integral (hGi.sub h4).norm (Eventually.of_forall fun _ => norm_nonneg _)).trans h2a
        gcongr
    have hpn : ∀ s, ‖(s, y s) - (s, z s)‖ ≤ ε := fun s => by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_def]; simp only [norm_zero]
      exact max_le hε.le ((hyz s).trans h2a)
    have f3 := (hLip (t, y t) (t, z t)).trans (mul_le_mul_of_nonneg_left (hpn t) hK0)
    have f4 := (hLip (0, y 0) (0, z 0)).trans (mul_le_mul_of_nonneg_left (hpn 0) hK0)
    rw [f1] at f2
    rw [abs_le] at f2 f3 f4 ⊢
    rw [hC]
    constructor <;> nlinarith [f2.1, f2.2, f3.1, f3.2, f4.1, f4.2]
  have h0 : |w (t, y t) - w (0, y 0) - ∫ s in (0 : ℝ)..t, fderiv ℝ w (s, y s) (1, G s)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := main (ε / (C + 1)) (by positivity)
    refine this.trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have := abs_nonpos_iff.1 h0
  linarith

end ReyesMath.GC03
