import MathProofs.GC18Transition
import MathProofs.GC17Rotation

/-!
# Angular averages of Schwartz functions

For a Schwartz function `ψ` on the plane, `av ψ r` is its mean over the circle of radius `r`.  The mean of a field
solves a radial equation: with `g = Δψ + k²ψ`,

`(av ψ)'' + (av ψ)'/r + k² av ψ = av g`   (`radialODE_av`),

because the angular part of the Laplacian has mean zero.  Averaging is a contraction in `L²` (`norm_avg_sq_le`).
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set Real
open scoped ContDiff
namespace ReyesMath.GC18
open Sobolev Sobolev.H2

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- The point with polar coordinates `(r, θ)`. -/
noncomputable def pt (r θ : ℝ) : R2 := !₂[r * Real.cos θ, r * Real.sin θ]

theorem pt_eq (r θ : ℝ) : pt r θ = (r * Real.cos θ) • ev 0 + (r * Real.sin θ) • ev 1 := by
  ext i; fin_cases i <;> simp [pt, ev]

theorem norm_pt (r θ : ℝ) : ‖pt r θ‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [pt, Real.norm_eq_abs, sq_abs]
  show √((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = |r|
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring,
    Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq_eq_abs]

theorem continuous_pt : Continuous fun p : ℝ × ℝ => pt p.1 p.2 := by
  simp_rw [pt_eq]; fun_prop

theorem hasDerivAt_pt_r (r θ : ℝ) :
    HasDerivAt (fun r => pt r θ) (Real.cos θ • ev 0 + Real.sin θ • ev 1) r := by
  simp_rw [pt_eq]
  have h1 := ((hasDerivAt_id r).mul_const (Real.cos θ)).smul_const (ev 0 : R2)
  have h2 := ((hasDerivAt_id r).mul_const (Real.sin θ)).smul_const (ev 1 : R2)
  simpa using h1.add h2

theorem hasDerivAt_pt_θ (r θ : ℝ) :
    HasDerivAt (fun θ => pt r θ) ((r * -Real.sin θ) • ev 0 + (r * Real.cos θ) • ev 1) θ := by
  simp_rw [pt_eq]
  exact (((Real.hasDerivAt_cos θ).const_mul r).smul_const (ev 0 : R2)).add
    (((Real.hasDerivAt_sin θ).const_mul r).smul_const (ev 1 : R2))

theorem fderiv_comb (ψ : SchwartzMap R2 ℂ) (x : R2) (a b : ℝ) :
    fderiv ℝ (⇑ψ) x (a • ev 0 + b • ev 1) = (a : ℂ) * dS 0 ψ x + (b : ℂ) * dS 1 ψ x := by
  rw [map_add, map_smul, map_smul, ← dS_apply, ← dS_apply, Complex.real_smul, Complex.real_smul]

theorem hasDerivAt_comp_r (ψ : SchwartzMap R2 ℂ) (r θ : ℝ) : HasDerivAt (fun r => ψ (pt r θ))
    ((Real.cos θ : ℂ) * dS 0 ψ (pt r θ) + (Real.sin θ : ℂ) * dS 1 ψ (pt r θ)) r := by
  have h := (ψ.differentiable (pt r θ)).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_pt_r r θ)
  rwa [fderiv_comb] at h

theorem hasDerivAt_comp_θ (ψ : SchwartzMap R2 ℂ) (r θ : ℝ) : HasDerivAt (fun θ => ψ (pt r θ))
    (((r * -Real.sin θ : ℝ) : ℂ) * dS 0 ψ (pt r θ) + ((r * Real.cos θ : ℝ) : ℂ) * dS 1 ψ (pt r θ)) θ := by
  have h := (ψ.differentiable (pt r θ)).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_pt_θ r θ)
  rwa [fderiv_comb] at h

theorem exists_bound (ψ : SchwartzMap R2 ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖ψ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ψ.decay 0 0
  refine ⟨C, hC.1.le, fun x => ?_⟩
  have := hC.2 x
  simpa using this

theorem cont_comp (ψ : SchwartzMap R2 ℂ) : Continuous fun p : ℝ × ℝ => ψ (pt p.1 p.2) := ψ.continuous.comp continuous_pt

theorem cont_comp' (ψ : SchwartzMap R2 ℂ) (r : ℝ) : Continuous fun θ : ℝ => ψ (pt r θ) :=
  (cont_comp ψ).comp (continuous_const.prodMk continuous_id)

/-- Weighted circular integral. -/
noncomputable def ring (w : ℝ → ℂ) (ψ : SchwartzMap R2 ℂ) (r : ℝ) : ℂ := ∫ θ in (-π)..π, w θ * ψ (pt r θ)

theorem continuous_ring {w : ℝ → ℂ} (hw : Continuous w) (ψ : SchwartzMap R2 ℂ) : Continuous (ring w ψ) := by
  unfold ring
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun r θ => w θ * ψ (pt r θ)) ((hw.comp continuous_snd).mul (cont_comp ψ)) _ _

theorem hasDerivAt_ring {w : ℝ → ℂ} (hw : Continuous w) (ψ : SchwartzMap R2 ℂ) (r : ℝ) :
    HasDerivAt (ring w ψ) (ring (fun θ => w θ * (Real.cos θ : ℂ)) (dS 0 ψ) r +
      ring (fun θ => w θ * (Real.sin θ : ℂ)) (dS 1 ψ) r) r := by
  obtain ⟨C0, hC0, h0⟩ := exists_bound (dS 0 ψ)
  obtain ⟨C1, hC1, h1⟩ := exists_bound (dS 1 ψ)
  have hc0 := cont_comp' (dS 0 ψ) r
  have hc1 := cont_comp' (dS 1 ψ) r
  have hcos : Continuous fun θ : ℝ => (Real.cos θ : ℂ) := by fun_prop
  have hsin : Continuous fun θ : ℝ => (Real.sin θ : ℂ) := by fun_prop
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := -π) (b := π)
    (F := fun r θ => w θ * ψ (pt r θ))
    (F' := fun r θ => w θ * ((Real.cos θ : ℂ) * dS 0 ψ (pt r θ) + (Real.sin θ : ℂ) * dS 1 ψ (pt r θ)))
    (x₀ := r) (bound := fun θ => ‖w θ‖ * (C0 + C1)) one_pos
    (Eventually.of_forall fun x => (hw.mul (cont_comp' ψ x)).aestronglyMeasurable)
    ((hw.mul (cont_comp' ψ r)).intervalIntegrable _ _)
    ((hw.mul ((hcos.mul hc0).add (hsin.mul hc1))).aestronglyMeasurable)
    (Eventually.of_forall fun θ _ x _ => ?_)
    ((hw.norm.mul continuous_const).intervalIntegrable _ _)
    (Eventually.of_forall fun θ _ x _ => (hasDerivAt_comp_r ψ x θ).const_mul (w θ))
  · refine key.2.congr_deriv ?_
    rw [ring, ring, ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only; ring_nf
    · exact ((hw.mul hcos).mul hc0).intervalIntegrable _ _
    · exact ((hw.mul hsin).mul hc1).intervalIntegrable _ _
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    have h2 : ‖Real.cos θ‖ * ‖dS 0 ψ (pt x θ)‖ ≤ 1 * C0 :=
      mul_le_mul (Real.abs_cos_le_one θ) (h0 _) (norm_nonneg _) zero_le_one
    have h3 : ‖Real.sin θ‖ * ‖dS 1 ψ (pt x θ)‖ ≤ 1 * C1 :=
      mul_le_mul (Real.abs_sin_le_one θ) (h1 _) (norm_nonneg _) zero_le_one
    linarith

/-- The circular mean. -/
noncomputable def av (ψ : SchwartzMap R2 ℂ) (r : ℝ) : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ * ring (fun _ => 1) ψ r

/-- Its radial derivative. -/
noncomputable def av' (ψ : SchwartzMap R2 ℂ) (r : ℝ) : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
  (ring (fun θ => (Real.cos θ : ℂ)) (dS 0 ψ) r + ring (fun θ => (Real.sin θ : ℂ)) (dS 1 ψ) r)

theorem hasDerivAt_av (ψ : SchwartzMap R2 ℂ) (r : ℝ) : HasDerivAt (av ψ) (av' ψ r) r := by
  have h := (hasDerivAt_ring (w := fun _ => 1) continuous_const ψ r).const_mul (((2 * π : ℝ) : ℂ)⁻¹)
  simp only [one_mul] at h
  exact h

theorem continuous_av (ψ : SchwartzMap R2 ℂ) : Continuous (av ψ) :=
  continuous_const.mul (continuous_ring continuous_const ψ)

/-- The angular part of the Laplacian has mean zero. -/
theorem angular (ψ : SchwartzMap R2 ℂ) (r : ℝ) :
    (r : ℂ) * (ring (fun θ => (Real.sin θ : ℂ) ^ 2) (dS 0 (dS 0 ψ)) r -
        ring (fun θ => (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) (dS 1 (dS 0 ψ)) r -
        ring (fun θ => (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) (dS 0 (dS 1 ψ)) r +
        ring (fun θ => (Real.cos θ : ℂ) ^ 2) (dS 1 (dS 1 ψ)) r) =
      ring (fun θ => (Real.cos θ : ℂ)) (dS 0 ψ) r + ring (fun θ => (Real.sin θ : ℂ)) (dS 1 ψ) r := by
  have hcos : Continuous fun θ : ℝ => (Real.cos θ : ℂ) := by fun_prop
  have hsin : Continuous fun θ : ℝ => (Real.sin θ : ℂ) := by fun_prop
  have c00 := cont_comp' (dS 0 (dS 0 ψ)) r
  have c10 := cont_comp' (dS 1 (dS 0 ψ)) r
  have c01 := cont_comp' (dS 0 (dS 1 ψ)) r
  have c11 := cont_comp' (dS 1 (dS 1 ψ)) r
  have c0 := cont_comp' (dS 0 ψ) r
  have c1 := cont_comp' (dS 1 ψ) r
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => -(Real.sin θ : ℂ) * dS 0 ψ (pt r θ) + (Real.cos θ : ℂ) * dS 1 ψ (pt r θ))
      (((r : ℂ) * ((Real.sin θ : ℂ) ^ 2 * dS 0 (dS 0 ψ) (pt r θ) -
        (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * dS 1 (dS 0 ψ) (pt r θ) -
        (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * dS 0 (dS 1 ψ) (pt r θ) +
        (Real.cos θ : ℂ) ^ 2 * dS 1 (dS 1 ψ) (pt r θ))) -
        ((Real.cos θ : ℂ) * dS 0 ψ (pt r θ) + (Real.sin θ : ℂ) * dS 1 ψ (pt r θ))) θ := by
    intro θ
    have h1 := ((Real.hasDerivAt_sin θ).ofReal_comp.neg).mul (hasDerivAt_comp_θ (dS 0 ψ) r θ)
    have h2 := ((Real.hasDerivAt_cos θ).ofReal_comp).mul (hasDerivAt_comp_θ (dS 1 ψ) r θ)
    refine (h1.add h2).congr_deriv ?_
    simp only [Pi.neg_apply]
    push_cast; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π) (fun θ _ => hd θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hper : pt r π = pt r (-π) := by simp [pt_eq]
  rw [hper] at hint
  simp only [Real.sin_pi, Real.sin_neg, Real.cos_neg, neg_zero, sub_self] at hint
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at hint
  simp only [ring]
  linear_combination hint

theorem ring_add {w v : ℝ → ℂ} (hw : Continuous w) (hv : Continuous v) (ψ : SchwartzMap R2 ℂ) (r : ℝ) :
    ring w ψ r + ring v ψ r = ring (fun θ => w θ + v θ) ψ r := by
  have c := cont_comp' ψ r
  rw [ring, ring, ring, ← intervalIntegral.integral_add ((hw.mul c).intervalIntegrable _ _)
    ((hv.mul c).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun θ _ => by beta_reduce; ring_nf

/-- The mean of `Δψ + k²ψ` is the radial operator applied to the mean of `ψ`. -/
theorem radialODE_av (k : ℝ) (ψ : SchwartzMap R2 ℂ) :
    RadialODE k (av ψ) (av' ψ) (av (lapS ψ + ((k ^ 2 : ℝ) : ℂ) • ψ)) := by
  have hcos : Continuous fun θ : ℝ => (Real.cos θ : ℂ) := by fun_prop
  have hsin : Continuous fun θ : ℝ => (Real.sin θ : ℂ) := by fun_prop
  refine ⟨fun r _ => hasDerivAt_av ψ r, fun r hr => ?_, (continuous_av _).continuousOn⟩
  have h := ((hasDerivAt_ring hcos (dS 0 ψ) r).add (hasDerivAt_ring hsin (dS 1 ψ) r)).const_mul (((2 * π : ℝ) : ℂ)⁻¹)
  refine h.congr_deriv ?_
  have hang := angular ψ r
  have hcos2 : Continuous fun θ : ℝ => (Real.cos θ : ℂ) ^ 2 := hcos.pow 2
  have hsin2 : Continuous fun θ : ℝ => (Real.sin θ : ℂ) ^ 2 := hsin.pow 2
  have e0 := ring_add hcos2 hsin2 (dS 0 (dS 0 ψ)) r
  have e1 := ring_add hcos2 hsin2 (dS 1 (dS 1 ψ)) r
  have hone : (fun θ : ℝ => (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = fun _ => 1 := by
    funext θ; norm_cast; rw [Real.cos_sq_add_sin_sq]
  rw [hone] at e0 e1
  have hl : ring (fun _ => 1) (lapS ψ + ((k ^ 2 : ℝ) : ℂ) • ψ) r =
      ring (fun _ => 1) (dS 0 (dS 0 ψ)) r + ring (fun _ => 1) (dS 1 (dS 1 ψ)) r +
        ((k ^ 2 : ℝ) : ℂ) * ring (fun _ => 1) ψ r := by
    simp only [ring]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((continuous_const.mul (cont_comp' _ r)).intervalIntegrable _ _)
      ((continuous_const.mul (cont_comp' _ r)).intervalIntegrable _ _), ← intervalIntegral.integral_add
      (((continuous_const.mul (cont_comp' _ r)).add (continuous_const.mul (cont_comp' _ r))).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_const.mul (cont_comp' _ r))).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h3 : lapS ψ (pt r θ) = dS 0 (dS 0 ψ) (pt r θ) + dS 1 (dS 1 ψ) (pt r θ) := by
      simp [lapS, Fin.sum_univ_two]
    beta_reduce
    rw [SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul, h3]
    ring_nf
  rw [av, hl, ← e0, ← e1, av', av]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [Complex.real_smul, Complex.real_smul, ← hang]
  have sc : ∀ ψ' : SchwartzMap R2 ℂ, ring (fun θ : ℝ => (Real.cos θ : ℂ) * (Real.sin θ : ℂ)) ψ' r =
      ring (fun θ : ℝ => (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) ψ' r := fun ψ' => by
    congr 1; funext θ; ring_nf
  have s2 : ∀ ψ' : SchwartzMap R2 ℂ, ring (fun θ : ℝ => (Real.cos θ : ℂ) * (Real.cos θ : ℂ)) ψ' r =
      ring (fun θ : ℝ => (Real.cos θ : ℂ) ^ 2) ψ' r := fun ψ' => by
    congr 1; funext θ; ring_nf
  have s3 : ∀ ψ' : SchwartzMap R2 ℂ, ring (fun θ : ℝ => (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) ψ' r =
      ring (fun θ : ℝ => (Real.sin θ : ℂ) ^ 2) ψ' r := fun ψ' => by
    congr 1; funext θ; ring_nf
  rw [sc, s2, s3]
  push_cast
  field_simp
  ring

end ReyesMath.GC18
