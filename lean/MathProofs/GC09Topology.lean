import MathProofs.GC09Evolution

/-!
# GC09, part 3: the theorem

`gc09`: for continuous `u : ℝ³ → ℂ` with far-field modulus `a > 0`,

1. winding along any loop forces `∫|Δ(u - A)|² + ∫|u - A|² ≥ c a²`, with `c > 0` independent of `u`;
2. this does not preclude decay: there is a solution `u` of `∂ₜu = iΔu` whose second-order energy is
   finite and conserved, which winds at time `0`, and which converges to the constant state uniformly
   in space, with no winding along any loop from some time on;
3. the first-order Ginzburg–Landau energy of winding configurations has infimum `0`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff unitInterval
noncomputable section
namespace ReyesMath.GC09
open Sobolev Sobolev.H2 GC47

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### A winding configuration -/

theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun x : R3 => ((x i : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- `χ(x) (x₀ + i x₁ - a)`. -/
def defect (a : ℝ) : SchwartzMap R3 ℂ :=
  (chi (d := 3) 0).mulS 0 + schwartzOfCompact
    (fun x => ((chi (d := 3) 0).f x : ℂ) * ((x 0 : ℝ) + Complex.I * (x 1 : ℝ) - a))
    ((Complex.ofRealCLM.contDiff.comp (chi (d := 3) 0).smooth).mul
      (((contDiff_coord 0).add (contDiff_const.mul (contDiff_coord 1))).sub contDiff_const))
    (((chi (d := 3) 0).supp.comp_left Complex.ofReal_zero).mul_right)

theorem defect_apply (a : ℝ) (x : R3) :
    defect a x = ((chi (d := 3) 0).f x : ℂ) * ((x 0 : ℝ) + Complex.I * (x 1 : ℝ) - a) := by
  rw [defect, SchwartzMap.add_apply, TestFun.mulS_apply]
  simp

theorem hasCompactSupport_defect (a : ℝ) : HasCompactSupport (defect a) := by
  have h : (defect a : R3 → ℂ) =
      fun x => ((chi (d := 3) 0).f x : ℂ) * ((x 0 : ℝ) + Complex.I * (x 1 : ℝ) - a) :=
    funext (defect_apply a)
  rw [h]
  exact ((chi (d := 3) 0).supp.comp_left Complex.ofReal_zero).mul_right

/-- The circle of radius `1/2` in the plane `x₂ = 0`. -/
def circ : C(I, R3) where
  toFun t := (Real.cos (2 * Real.pi * t) / 2) • ev 0 + (Real.sin (2 * Real.pi * t) / 2) • ev 1
  continuous_toFun := by fun_prop

theorem circ_apply (t : I) : circ t =
    (Real.cos (2 * Real.pi * t) / 2) • ev 0 + (Real.sin (2 * Real.pi * t) / 2) • ev 1 := rfl

theorem defect_circ (a : ℝ) (t : I) :
    a + defect a (circ t) = Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I) / 2 := by
  have h0 : circ t 0 = Real.cos (2 * Real.pi * t) / 2 := by rw [circ_apply]; simp [ev]
  have h1 : circ t 1 = Real.sin (2 * Real.pi * t) / 2 := by rw [circ_apply]; simp [ev]
  have hn : ‖circ t‖ ≤ ((0 : ℕ) : ℝ) + 1 := by
    rw [circ_apply]
    refine (norm_add_le _ _).trans ?_
    have h2 := Real.abs_cos_le_one (2 * Real.pi * t)
    have h3 := Real.abs_sin_le_one (2 * Real.pi * t)
    have h4 : ∀ i : Fin 3, ‖(ev i : R3)‖ = 1 := fun i => by simp [ev]
    rw [norm_smul, norm_smul, h4, h4, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_two]
    push_cast; linarith
  rw [defect_apply, chi_eq_one hn, h0, h1, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  push_cast; ring

/-- The scaled configuration `a + ψ(x/s)` winds along the scaled circle. -/
theorem winds_defect (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Winds (fun x => a + defect a (s⁻¹ • x)) (s • circ) := by
  have hv : ∀ t, a + defect a (s⁻¹ • (s • circ) t) =
      Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I) / 2 := fun t => by
    have : s⁻¹ • (s • circ) t = circ t := by
      show s⁻¹ • s • circ t = circ t
      rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [this, defect_circ]
  refine ⟨?_, fun t => ?_, ?_⟩
  · show s • circ 0 = s • circ 1
    rw [circ_apply, circ_apply]
    simp
  · show a + defect a (s⁻¹ • (s • circ) t) ≠ 0
    rw [hv]
    exact div_ne_zero (Complex.exp_ne_zero _) two_ne_zero
  · rintro ⟨L, hL, hLe⟩
    have h1 : ∀ t, Complex.exp (L t) = Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I) / 2 :=
      fun t => (hLe t).trans (hv t)
    -- the imaginary part of `L t - 2πit`
    obtain ⟨h, hh⟩ : ∃ h : I → ℝ, h = fun t => (L t).im - 2 * Real.pi * (t : ℝ) - (L 0).im := ⟨_, rfl⟩
    have hc : Continuous h := by rw [hh]; fun_prop
    have h2 : ∀ t, Complex.exp ((h t : ℝ) * Complex.I) = 1 := by
      intro t
      have h3 : ∀ t, Complex.exp (((L t).im : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I) := by
        intro t
        have h4 := h1 t
        rw [← Complex.re_add_im (L t), Complex.exp_add] at h4
        have h5 : ‖Complex.exp ((L t).re : ℂ)‖ = 1 / 2 := by
          have h6 := congrArg norm h4
          rw [norm_mul, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
            mul_one, Complex.norm_ofNat] at h6
          exact h6
        have h7 : Complex.exp ((L t).re : ℂ) = 1 / 2 := by
          rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h5
          rw [← Complex.ofReal_exp, h5]; push_cast; ring
        rw [h7] at h4
        linear_combination 2 * h4
      have h8 : ((h t : ℝ) * Complex.I : ℂ) = ((L t).im : ℝ) * Complex.I -
          (2 * Real.pi * (t : ℝ) : ℝ) * Complex.I - ((L 0).im : ℝ) * Complex.I := by
        rw [hh]; push_cast; ring
      rw [h8, Complex.exp_sub, Complex.exp_sub, h3 t, h3 0, div_self (Complex.exp_ne_zero _)]
      simp
    have hh0 : h 0 = 0 := by rw [hh]; simp
    have hh1 : h 1 = -(2 * Real.pi) := by rw [hh]; simp [hL]
    obtain ⟨t, ht⟩ : ∃ t, h t = -Real.pi := by
      have h9 := mem_range_of_exists_le_of_exists_ge hc (c := -Real.pi)
        ⟨1, by rw [hh1]; linarith [Real.pi_pos]⟩ ⟨0, by rw [hh0]; linarith [Real.pi_pos]⟩
      exact h9
    have h10 := h2 t
    rw [ht] at h10
    have h11 : Complex.exp ((-Real.pi : ℝ) * Complex.I) = -1 := by
      rw [Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi, Complex.sin_pi]; simp
    rw [h11] at h10
    norm_num at h10

/-! ### The first-order energy -/

/-- The Ginzburg–Landau energy `½∫|∇u|² + ¼∫(a² - |u|²)²`. -/
def glEnergy (a : ℝ) (u : R3 → ℂ) : ℝ :=
  (∫ x, ‖fderiv ℝ u x‖ ^ 2) / 2 + (∫ x, (a ^ 2 - ‖u x‖ ^ 2) ^ 2) / 4

theorem GL_scaled (a : ℝ) {ψ : R3 → ℂ} {s : ℝ} (hs : 0 < s) :
    glEnergy a (fun x => a + ψ (s⁻¹ • x)) = s * ((∫ x, ‖fderiv ℝ ψ x‖ ^ 2) / 2) +
      s ^ 3 * ((∫ x, (a ^ 2 - ‖a + ψ x‖ ^ 2) ^ 2) / 4) := by
  have h1 : ∀ x, ‖fderiv ℝ (fun x => (a : ℂ) + ψ (s⁻¹ • x)) x‖ ^ 2 =
      (s ^ 2)⁻¹ * ‖fderiv ℝ ψ (s⁻¹ • x)‖ ^ 2 := fun x => by
    rw [fderiv_const_add, fderiv_comp_smul, norm_smul, mul_pow, Real.norm_of_nonneg
      (inv_pos.2 hs).le, inv_pow]
  have h2 : ∀ f : R3 → ℝ, ∫ x, f (s⁻¹ • x) = s ^ 3 * ∫ x, f x := fun f => by
    rw [Measure.integral_comp_inv_smul_of_nonneg _ _ hs.le, finrank_euclideanSpace_fin, smul_eq_mul]
  rw [glEnergy]
  simp_rw [h1]
  rw [integral_const_mul, h2 fun x => ‖fderiv ℝ ψ x‖ ^ 2,
    h2 fun x => (a ^ 2 - ‖(a : ℂ) + ψ x‖ ^ 2) ^ 2]
  field_simp

/-! ### The theorem -/

/-- **GC09.** -/
theorem gc09 :
    -- winding forces a lower bound for the second-order energy
    (∃ c > 0, ∀ (a : ℝ) (u : R3 → ℂ) (γ : C(I, R3)) (e : ℝ), Continuous u → Winds u γ →
      HasEnergy a u e → c * a ^ 2 ≤ e) ∧
    -- but finite-energy evolution still disperses the defect
    (∀ a : ℝ, 0 < a → ∃ u : ℝ → R3 → ℂ, (∀ t, ContDiff ℝ ∞ (u t)) ∧
      (∀ t x, HasDerivAt (fun s => u s x) (Complex.I * Δ (u t) x) t) ∧
      (∀ t, Tendsto (fun x => ‖u t x‖) (cocompact R3) (𝓝 a)) ∧
      (∃ e, ∀ t, HasEnergy a (u t) e) ∧
      (∃ γ, Winds (u 0) γ) ∧
      (∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ x, ‖u t x - a‖ ≤ ε) ∧
      ∃ T, ∀ t ≥ T, ∀ γ, ¬ Winds (u t) γ) ∧
    -- and the first-order energy has no positive lower bound
    ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ u : R3 → ℂ, ContDiff ℝ ∞ u ∧
      HasCompactSupport (fun x => u x - a) ∧
      (∃ γ, Winds u γ) ∧ Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) ∧
      Integrable (fun x => (a ^ 2 - ‖u x‖ ^ 2) ^ 2) ∧ glEnergy a u < ε := by
  refine ⟨⟨J⁻¹, inv_pos.2 J_pos, fun a u γ e hu hw he => ?_⟩, fun a ha => ?_, fun a ha ε hε => ?_⟩
  · have := energy_lower_bound hu hw he
    rwa [div_eq_inv_mul] at this
  · have hdecay : ∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ x, ‖(a : ℂ) + SC t (defect a) x - a‖ ≤ ε := by
      intro ε hε
      have h1 : Tendsto (fun t : ℝ => (1 / (4 * Real.pi * |t|)) ^ (((3 : ℕ) : ℝ) / 2) *
          ∫ y, ‖defect a y‖) atTop (𝓝 0) := by
        have h2 : Tendsto (fun t : ℝ => 1 / (4 * Real.pi * |t|)) atTop (𝓝 0) := by
          refine tendsto_const_nhds.div_atTop ?_
          exact tendsto_abs_atTop_atTop.const_mul_atTop (by positivity)
        have h3 := h2.rpow_const (p := ((3 : ℕ) : ℝ) / 2) (Or.inr (by norm_num))
        rw [Real.zero_rpow (by norm_num)] at h3
        simpa using h3.mul_const (∫ y, ‖defect a y‖)
      obtain ⟨T, hT⟩ := ((h1.eventually_le_const hε).and (eventually_gt_atTop 0)).exists_forall_of_atTop
      refine ⟨T, fun t ht x => ?_⟩
      obtain ⟨h4, h5⟩ := hT t ht
      rw [add_sub_cancel_left]
      exact (dispersive (defect a) h5.ne' x).trans h4
    refine ⟨fun t x => a + SC t (defect a) x, fun t => contDiff_const.add ((SC t (defect a)).smooth ⊤),
      fun t x => ?_, fun t => ?_, ⟨‖toL2 (lapS (defect a))‖ ^ 2 + ‖toL2 (defect a)‖ ^ 2, fun t => ?_⟩,
      ⟨(1 : ℝ) • circ, ?_⟩, hdecay, ?_⟩
    · have h1 := (hasDerivAt_SC (defect a) x t).const_add (a : ℂ)
      have h2 : Δ (fun x => (a : ℂ) + SC t (defect a) x) x = Δ (⇑(SC t (defect a))) x := by
        have h3 : (fun x => (a : ℂ) + SC t (defect a) x) = (fun _ => (a : ℂ)) + ⇑(SC t (defect a)) := rfl
        rw [h3, ContDiffAt.laplacian_add contDiffAt_const
          (((SC t (defect a)).smooth 2).contDiffAt)]
        have h4 : Δ (fun _ : R3 => (a : ℂ)) x = 0 := by
          rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [iteratedFDeriv_const_of_ne two_ne_zero]; rfl
        rw [h4, zero_add]
      rw [h2]; exact h1
    · have h1 : Tendsto (fun x => (a : ℂ) + SC t (defect a) x) (cocompact R3) (𝓝 (a + 0)) :=
        tendsto_const_nhds.add (SC t (defect a)).toZeroAtInfty.zero_at_infty'
      have h2 := h1.norm
      rw [add_zero, Complex.norm_real, Real.norm_of_nonneg ha.le] at h2
      exact h2
    · refine ⟨a, ofSchwartz (SC t (defect a)), ?_, ?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
      · filter_upwards [coeFn_toL2 (SC t (defect a))] with x hx
        show _ = (a : ℂ) + (toL2 (SC t (defect a)) : R3 → ℂ) x
        rw [hx]
      · show ‖toL2 (lapS (SC t (defect a)))‖ ^ 2 + ‖toL2 (SC t (defect a))‖ ^ 2 = _
        rw [normSq_lapS_SC, normSq_toL2_SC]
    · have h1 := winds_defect a one_pos
      have h2 : (fun x => (a : ℂ) + SC 0 (defect a) x) =
          fun x => (a : ℂ) + defect a ((1 : ℝ)⁻¹ • x) := by
        funext x; rw [SC_zero, inv_one, one_smul]
      show Winds (fun x => (a : ℂ) + SC 0 (defect a) x) _
      rw [h2]; exact h1
    · obtain ⟨T, hT⟩ := hdecay (a / 2) (by linarith)
      refine ⟨T, fun t ht γ hw => ?_⟩
      obtain ⟨x, hx⟩ := hw.exists_zero (continuous_const.add (SC t (defect a)).continuous)
      have h1 := hT t ht x
      change (a : ℂ) + SC t (defect a) x = 0 at hx
      rw [hx, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha.le] at h1
      linarith
  · obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (∫ x, ‖fderiv ℝ (defect a) x‖ ^ 2) / 2 := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (∫ x, (a ^ 2 - ‖(a : ℂ) + defect a x‖ ^ 2) ^ 2) / 4 := ⟨_, rfl⟩
    have h1 : Tendsto (fun s : ℝ => s * A + s ^ 3 * B) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => s * A + s ^ 3 * B := by fun_prop
      have h2 := this.tendsto 0
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := ((h1.eventually_lt_const hε).and self_mem_nhdsWithin).exists
    have hs0 : 0 < s := hs0
    have hsm : ContDiff ℝ ∞ fun x : R3 => (a : ℂ) + defect a (s⁻¹ • x) :=
      contDiff_const.add (((defect a).smooth ⊤).comp (contDiff_id.const_smul _))
    have hsupp : HasCompactSupport fun x : R3 => defect a (s⁻¹ • x) :=
      (hasCompactSupport_defect a).comp_smul (inv_ne_zero hs0.ne')
    refine ⟨fun x => (a : ℂ) + defect a (s⁻¹ • x), hsm, ?_, ⟨_, winds_defect a hs0⟩, ?_, ?_, ?_⟩
    · simpa only [add_sub_cancel_left] using hsupp
    · have h2 : (fun x => fderiv ℝ (fun x : R3 => (a : ℂ) + defect a (s⁻¹ • x)) x) =
          fderiv ℝ (fun x : R3 => defect a (s⁻¹ • x)) := by
        funext x; rw [fderiv_const_add]
      have h3 : Continuous fun x => fderiv ℝ (fun x : R3 => (a : ℂ) + defect a (s⁻¹ • x)) x :=
        hsm.continuous_fderiv (by simp)
      refine (h3.norm.pow 2).integrable_of_hasCompactSupport ?_
      have h4 : HasCompactSupport (fderiv ℝ (fun x : R3 => defect a (s⁻¹ • x))) := hsupp.fderiv ℝ
      rw [← h2] at h4
      exact (h4.comp_left (g := fun L => ‖L‖ ^ 2) (by simp))
    · have h3 : Continuous fun x : R3 => (a : ℂ) + defect a (s⁻¹ • x) := hsm.continuous
      refine ((continuous_const.sub (h3.norm.pow 2)).pow 2).integrable_of_hasCompactSupport ?_
      exact hsupp.comp_left (g := fun z : ℂ => (a ^ 2 - ‖(a : ℂ) + z‖ ^ 2) ^ 2) (by simp)
    · rw [GL_scaled a hs0, ← hA, ← hB]; exact hs

end ReyesMath.GC09
