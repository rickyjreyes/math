import Mathlib

/-! A necessary cancellation at every resonant spatial frequency of a periodic solution.
The hypotheses concern one Fourier coefficient of the forcing and the corresponding L² mode.
No temporal bandwidth or positive resonant radius is assumed. -/
open Filter Topology MeasureTheory Metric
open scoped Real
namespace ReyesMath.GC05
local notation "R2" => EuclideanSpace ℝ (Fin 2)

theorem cancel_at_zero {D : R2 → ℝ} {F u : R2 → ℂ} {z : R2}
    (hd : DifferentiableAt ℝ D z) (hz : D z = 0) (hf : ContinuousAt F z)
    (hu : Integrable (fun x => ‖u x‖ ^ 2) volume)
    (he : ∀ᵐ x ∂volume, F x = (D x : ℂ) * u x) : F z = 0 := by
  by_contra hn
  let a := ‖F z‖ / 2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr hn)
  obtain ⟨C, hc, hb⟩ := hd.hasFDerivAt.isBigO_sub.exists_pos
  have hnear : ∀ᶠ x in 𝓝 z, a < ‖F x‖ ∧ ‖D x‖ ≤ C * ‖x - z‖ := by
    refine (hf.norm.eventually (lt_mem_nhds (show a < ‖F z‖ from half_lt_self
      (norm_pos_iff.mpr hn)))).and ?_
    simpa only [hz, sub_zero] using hb.bound
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp hnear
  have hvol : Tendsto (volume ∘ fun r : ℝ => ball z r) (𝓝[>] 0) (𝓝 0) := by
    simp only [Function.comp_def, EuclideanSpace.volume_ball_fin_two]
    have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ 2 * π)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => ENNReal.ofReal (r ^ 2 * π)) := ENNReal.continuous_ofReal.comp (by fun_prop : Continuous (fun r : ℝ => r ^ 2 * π))
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (le_of_lt hr)]
  have ht := hu.tendsto_setIntegral_nhds_zero (s := fun r => ball z r) hvol
  obtain ⟨r, hr, hrδ, hrI⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds).and (ht.eventually
      (gt_mem_nhds (show 0 < π * a ^ 2 / C ^ 2 by positivity))))).exists
  change 0 < r at hr
  have hle : (∫ _x in ball z r, a ^ 2 ∂volume) ≤
      ∫ x in ball z r, (C * r) ^ 2 * ‖u x‖ ^ 2 ∂volume := by
    refine setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne)
      ((hu.const_mul _).integrableOn) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae he] with x hx heq
    have hx' := mem_ball.mp hx
    obtain ⟨h1, h2⟩ := hh (lt_trans hx' hrδ)
    rw [heq, norm_mul, Complex.norm_real] at h1
    rw [dist_eq_norm] at hx'
    have h3 := h1.le.trans (mul_le_mul_of_nonneg_right
      (h2.trans (mul_le_mul_of_nonneg_left hx'.le hc.le)) (norm_nonneg _))
    simpa only [mul_pow] using pow_le_pow_left₀ ha.le h3 2
  rw [setIntegral_const, Measure.real, EuclideanSpace.volume_ball_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul, integral_const_mul] at hle
  have hl := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity : 0 < C ^ 2)).mp hrI)
    (by positivity : 0 < r ^ 2)
  linarith only [hle, hl]

theorem resonance (k ω : ℝ) (n : ℤ) {F u : R2 → ℂ}
    (hf : Continuous F) (hu : Integrable (fun x => ‖u x‖ ^ 2) volume)
    (he : ∀ᵐ x ∂volume, F x = ((n * ω - (‖x‖ ^ 2 - k ^ 2) ^ 2 : ℝ) : ℂ) * u x)
    (z : R2) (hz : (‖z‖ ^ 2 - k ^ 2) ^ 2 = n * ω) : F z = 0 := by
  refine cancel_at_zero (D := fun x => n * ω - (‖x‖ ^ 2 - k ^ 2) ^ 2)
    ?_ (sub_eq_zero.mpr hz.symm) hf.continuousAt hu he
  have hh : DifferentiableAt ℝ (fun x : R2 => ‖x‖ ^ 2) z := (differentiableAt_id (𝕜 := ℝ) (x := z)).norm_sq ℝ
  exact (differentiableAt_const _).sub ((hh.sub_const _).pow 2)

#print axioms resonance
end ReyesMath.GC05
