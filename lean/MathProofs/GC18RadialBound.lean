import MathProofs.GC18Average
import MathProofs.GC17RadialDecay

/-!
# The energy of a radial field in the strong-shell regime

Averaging over circles is a contraction of `L²` (`contraction`), it fixes radial fields, and it turns `Δψ + k²ψ`
into the radial operator (`radialODE_av`).  With the cost of a transition (`transition_cost`) this gives, for a
radial `U ∈ H²` of mass `m ≥ 3π` and `k ≥ 40`,

`T_k(U) + ∫ |U|²(|U|² - 3/4)²/3 ≥ 10⁻⁵ min(k√m, m)`   (`radial_lower`).
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set Real
open scoped ContDiff ENNReal
namespace ReyesMath.GC18
open Sobolev Sobolev.H2 GC17Radial StrictBinding ReyesMath.GC16Tube ReyesMath.GC17Rot

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-! ### Averages over rotations -/

theorem rotE_pt (a r θ : ℝ) : rotE a (pt r θ) = pt r (θ + a) := by
  rw [rotE_apply, pt, pt, Real.cos_add, Real.sin_add]
  ext i; fin_cases i <;> simp <;> ring_nf

theorem exists_polar (x : R2) : ∃ θ, x = pt ‖x‖ θ := by
  refine ⟨Complex.arg ⟨x 0, x 1⟩, ?_⟩
  have hn : ‖(⟨x 0, x 1⟩ : ℂ)‖ = ‖x‖ := by
    rw [Complex.norm_def, Complex.normSq_mk, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, sq, sq]
  have h1 := Complex.norm_mul_cos_arg ⟨x 0, x 1⟩
  have h2 := Complex.norm_mul_sin_arg ⟨x 0, x 1⟩
  rw [hn] at h1 h2
  ext i; fin_cases i
  · exact h1.symm
  · exact h2.symm

theorem av_eq (ψ : SchwartzMap R2 ℂ) (x : R2) :
    av ψ ‖x‖ = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ a in (-π)..π, ψ (rotE a x) := by
  obtain ⟨θ, hθ⟩ := exists_polar x
  have hper : Function.Periodic (fun t => ψ (pt ‖x‖ t)) (2 * π) := fun t => by
    simp only [pt, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h1 : ∫ a in (-π)..π, ψ (rotE a x) = ∫ a in (-π)..π, ψ (pt ‖x‖ (θ + a)) := by
    refine intervalIntegral.integral_congr fun a _ => ?_
    beta_reduce
    conv_lhs => rw [hθ, rotE_pt]
  have h2 := hper.intervalIntegral_add_eq (θ + -π) (-π)
  rw [h1, intervalIntegral.integral_comp_add_left (fun t => ψ (pt ‖x‖ t)) θ, av, GC18.ring]
  rw [show θ + -π + 2 * π = θ + π by ring, show -π + 2 * π = π by ring] at h2
  rw [h2]
  simp

/-- The plane function with value `av ψ` at distance `‖x‖`. -/
noncomputable def Av (ψ : SchwartzMap R2 ℂ) (x : R2) : ℂ := av ψ ‖x‖

theorem continuous_Av (ψ : SchwartzMap R2 ℂ) : Continuous (Av ψ) := (continuous_av ψ).comp continuous_norm

theorem measurable_rot : Measurable fun p : ℝ × R2 => rotE p.1 p.2 := by
  have : (fun p : ℝ × R2 => rotE p.1 p.2) = fun p =>
      (p.2 0 * Real.cos p.1 - p.2 1 * Real.sin p.1) • ev 0 + (p.2 0 * Real.sin p.1 + p.2 1 * Real.cos p.1) • ev 1 := by
    funext p; rw [rotE_apply]; ext i; fin_cases i <;> simp [ev]
  rw [this]
  refine Continuous.measurable ?_
  fun_prop

attribute [local irreducible] rotE

theorem measurable_rot_left (x : R2) : Measurable fun a : ℝ => rotE a x := by
  have h : Measurable fun a : ℝ => ((a, x) : ℝ × R2) := measurable_id.prodMk measurable_const
  have h2 := Measurable.comp measurable_rot h
  simpa only [Function.comp_def] using h2

theorem measurable_rot_swap : Measurable fun p : R2 × ℝ => rotE p.2 p.1 := by
  have h : Measurable fun p : R2 × ℝ => ((p.2, p.1) : ℝ × R2) := measurable_snd.prodMk measurable_fst
  have h2 := Measurable.comp measurable_rot h
  simpa only [Function.comp_def] using h2

/-- Jensen's inequality on a circle. -/
theorem jensen_circle {g : ℝ → ℂ} (hg : Measurable g) :
    ‖((2 * π : ℝ) : ℂ)⁻¹ * ∫ a in (-π)..π, g a‖ₑ ^ 2 ≤
      (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ a in Ioc (-π) π, ‖g a‖ₑ ^ 2 := by
  have hπ := Real.pi_pos
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ, μ = volume.restrict (Ioc (-π) π) := ⟨_, rfl⟩
  have hμ1 : μ univ = ENNReal.ofReal (2 * π) := by
    rw [hμ, Measure.restrict_apply_univ, Real.volume_Ioc]; congr 1; ring
  have hP : ENNReal.ofReal (2 * π) ≠ 0 := by simpa using hπ
  rw [enorm_mul, intervalIntegral.integral_of_le (by linarith), ← hμ]
  have h1 : ‖((2 * π : ℝ) : ℂ)⁻¹‖ₑ = (ENNReal.ofReal (2 * π))⁻¹ := by
    rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [h1]
  have h3 : (∫⁻ a, ‖g a‖ₑ ∂μ) ^ 2 ≤ ENNReal.ofReal (2 * π) * ∫⁻ a, ‖g a‖ₑ ^ 2 ∂μ := by
    have h4 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (f := fun a => ‖g a‖ₑ) (g := fun _ => 1) hg.enorm.aemeasurable aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul, hμ1] at h4
    have h5 := pow_le_pow_left₀ (zero_le _) h4 2
    refine h5.trans (le_of_eq ?_)
    rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
    rw [mul_comm]
  calc ((ENNReal.ofReal (2 * π))⁻¹ * ‖∫ a, g a ∂μ‖ₑ) ^ 2 ≤
        ((ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ a, ‖g a‖ₑ ∂μ) ^ 2 := by
        gcongr; exact enorm_integral_le_lintegral_enorm _
    _ = (ENNReal.ofReal (2 * π))⁻¹ ^ 2 * (∫⁻ a, ‖g a‖ₑ ∂μ) ^ 2 := by rw [mul_pow]
    _ ≤ (ENNReal.ofReal (2 * π))⁻¹ ^ 2 * (ENNReal.ofReal (2 * π) * ∫⁻ a, ‖g a‖ₑ ^ 2 ∂μ) := by gcongr
    _ = _ := by
      rw [sq, mul_assoc, ← mul_assoc _ (ENNReal.ofReal (2 * π)), ENNReal.inv_mul_cancel hP ENNReal.ofReal_ne_top,
        one_mul]

/-- **Averaging over rotations is a contraction of `L²`.** -/
theorem contraction {G c : R2 → ℂ} (hG : Measurable G)
    (hc : ∀ᵐ x ∂(volume : Measure R2), c x = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ a in (-π)..π, G (rotE a x)) :
    ∫⁻ x, ‖c x‖ₑ ^ 2 ≤ ∫⁻ x, ‖G x‖ₑ ^ 2 := by
  have hπ := Real.pi_pos
  obtain ⟨F, hF⟩ : ∃ F : R2 → ℝ≥0∞, F = fun x => ‖G x‖ₑ ^ 2 := ⟨_, rfl⟩
  have hFm : Measurable F := by rw [hF]; exact hG.enorm.pow_const 2
  have hP : ENNReal.ofReal (2 * π) ≠ 0 := by simpa using hπ
  have h1 : ∀ᵐ x ∂(volume : Measure R2), ‖c x‖ₑ ^ 2 ≤
      (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ a in Ioc (-π) π, F (rotE a x) := by
    filter_upwards [hc] with x hx
    rw [hx, hF]
    exact jensen_circle (hG.comp (measurable_rot_left x))
  have hinv : ∀ a : ℝ, ∫⁻ x, F (rotE a x) = ∫⁻ x, F x := fun a => (rotE a).measurePreserving.lintegral_comp hFm
  have hjoint : Measurable fun p : R2 × ℝ => F (rotE p.2 p.1) := hFm.comp measurable_rot_swap
  have h2 : ∫⁻ x, ‖c x‖ₑ ^ 2 ≤ (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ x, ∫⁻ a in Ioc (-π) π, F (rotE a x) := by
    refine (lintegral_mono_ae h1).trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ (by simpa using hπ)]
  have h3 : ∫⁻ x, ∫⁻ a in Ioc (-π) π, F (rotE a x) = ∫⁻ a in Ioc (-π) π, ∫⁻ x, F (rotE a x) :=
    lintegral_lintegral_swap hjoint.aemeasurable
  rw [h3] at h2
  simp_rw [hinv] at h2
  rw [setLIntegral_const, Real.volume_Ioc, show π - -π = 2 * π by ring, mul_comm, mul_assoc,
    ENNReal.mul_inv_cancel hP ENNReal.ofReal_ne_top, mul_one, hF] at h2
  exact h2

/-- The averaged Schwartz function approximates a radial field at least as well as the function itself. -/
theorem contraction_radial {U : H2 2} (hU : ∀ a, rotU a U = U) (ψ : SchwartzMap R2 ℂ) :
    ∫⁻ x, ‖Av ψ x - U.val x‖ₑ ^ 2 ≤ ∫⁻ x, ‖ψ x - U.val x‖ₑ ^ 2 := by
  have hum : Measurable (U.val : R2 → ℂ) := (Lp.stronglyMeasurable U.val).measurable
  refine contraction (G := fun x => ψ x - U.val x) (ψ.continuous.measurable.sub hum) ?_
  have h1 : ∀ a : ℝ, ∀ᵐ x ∂(volume : Measure R2), U.val (rotE a x) = U.val x := fun a => by
    have h2 := coeFn_rotL2 a U.val
    have h3 : rotL2 a U.val = U.val := congrArg H2.val (hU a)
    rw [h3] at h2
    filter_upwards [h2] with x hx using hx.symm
  have hset : MeasurableSet {p : ℝ × R2 | U.val (rotE p.1 p.2) = U.val p.2} :=
    measurableSet_eq_fun (hum.comp measurable_rot) (hum.comp measurable_snd)
  have h2 : ∀ᵐ x ∂(volume : Measure R2), ∀ᵐ a ∂(volume : Measure ℝ), U.val (rotE a x) = U.val x :=
    (Measure.ae_ae_comm hset).1 (Eventually.of_forall h1)
  filter_upwards [h2] with x hx
  have hc : Continuous fun a : ℝ => ψ (rotE a x) := by
    have : Continuous fun a : ℝ => rotE a x := by
      have h3 : (fun a : ℝ => rotE a x) = fun a => (x 0 * Real.cos a - x 1 * Real.sin a) • ev 0 +
          (x 0 * Real.sin a + x 1 * Real.cos a) • ev 1 := by
        funext a; rw [rotE_apply]; ext i; fin_cases i <;> simp [ev]
      rw [h3]; fun_prop
    exact ψ.continuous.comp this
  have h3 : ∫ a in (-π)..π, (ψ (rotE a x) - U.val (rotE a x)) = ∫ a in (-π)..π, (ψ (rotE a x) - U.val x) :=
    intervalIntegral.integral_congr_ae (by filter_upwards [hx] with a ha _; rw [ha])
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [Av, av_eq, h3, intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, mul_sub, show π - -π = 2 * π by ring, Complex.real_smul, inv_mul_cancel_left₀ hπ]

end ReyesMath.GC18
