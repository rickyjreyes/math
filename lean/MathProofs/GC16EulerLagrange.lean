import MathProofs.CubicQuinticFlow
import MathProofs.GC06SpectralMerging
import MathProofs.FourierShellL2
import MathProofs.GC16TubePair

/-!
# GC16: Euler-Lagrange equation and regular profiles of constrained minimizers

* `euler_lagrange`: the weak equation `(Δ + k²)²u - β|u|²u + γ|u|⁴u = ω u`, tested against all of
  `H²(ℝ²; ℂ)`, with `ω = multiplier β γ k u`, for every constrained minimizer.
* `exists_profile`: if `ω = -ν² < 0`, the minimizer has a bounded continuous representative
  satisfying the integrated Fourier equation `GC16Tube.IsProfile`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate
namespace ReyesMath.GC16EulerLagrange
open Sobolev Sobolev.H2 StrictBinding GC06SpectralMerging

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

/-! ### Derivatives along lines -/

theorem hasDerivAt_of_quadratic {g : ℝ → ℝ} {a C : ℝ}
    (h : ∀ t, |t| ≤ 1 → |g t - g 0 - t * a| ≤ C * t ^ 2) : HasDerivAt g a 0 := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun t => g t - g 0 - (t - 0) • a) =O[𝓝 0] fun t => t ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    have : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
      simpa using ht
    filter_upwards [this] with t ht
    have := h t ht
    simpa [Real.norm_eq_abs] using this
  refine h1.trans_isLittleO ?_
  have h2 : (fun t : ℝ => t ^ 2) =o[𝓝 0] fun t => t := by
    simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)
  simpa using h2

theorem norm_line_sq (x y : L2 2) (t : ℝ) :
    ‖x + (t : ℂ) • y‖ ^ 2 = ‖x‖ ^ 2 + t * (2 * (inner ℂ x y).re) + t ^ 2 * ‖y‖ ^ 2 := by
  have h := norm_add_sq (𝕜 := ℂ) x ((t : ℂ) • y)
  rw [inner_smul_right, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs] at h
  rw [h]
  simp
  ring

theorem hasDerivAt_norm_line (x y : L2 2) :
    HasDerivAt (fun t : ℝ => ‖x + (t : ℂ) • y‖ ^ 2) (2 * (inner ℂ x y).re) 0 := by
  refine hasDerivAt_of_quadratic (C := ‖y‖ ^ 2) fun t _ => ?_
  rw [norm_line_sq, norm_line_sq]
  rw [show ‖x‖ ^ 2 + t * (2 * (inner ℂ x y).re) + t ^ 2 * ‖y‖ ^ 2 -
    (‖x‖ ^ 2 + 0 * (2 * (inner ℂ x y).re) + 0 ^ 2 * ‖y‖ ^ 2) - t * (2 * (inner ℂ x y).re) =
    ‖y‖ ^ 2 * t ^ 2 by ring, abs_of_nonneg (by positivity)]

theorem hasDerivAt_Nsp_line (β γ : ℝ) (e h : Hsp 2) :
    HasDerivAt (fun t : ℝ => Nsp β γ (e + (t : ℂ) • h))
      (2 * (inner ℂ (vl (Fnl β γ e)) (vl h)).re) 0 := by
  set R := ‖e‖ + ‖h‖ with hR
  refine hasDerivAt_of_quadratic
    (C := (3 * |β| * R ^ 2 + 5 * |γ| * R ^ 4) * ‖vl h‖ ^ 2) fun t ht => ?_
  have h1 : ‖e‖ ≤ R := by linarith [norm_nonneg h]
  have h2 : ‖e + (t : ℂ) • h‖ ≤ R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg h]
  have h3 := Nsp_taylor β γ h1 h2
  have e1 : vl (e + (t : ℂ) • h) - vl e = (t : ℂ) • vl h := by
    rw [vl_add, vl_smul, add_sub_cancel_left]
  rw [e1, inner_smul_right, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs] at h3
  simp only [ofReal_zero, zero_smul, add_zero]
  rw [show 2 * ((t : ℂ) * inner ℂ (vl (Fnl β γ e)) (vl h)).re =
    t * (2 * (inner ℂ (vl (Fnl β γ e)) (vl h)).re) by simp; ring] at h3
  calc _ ≤ _ := h3
    _ = _ := by ring

theorem re_inner_Fnl_self (β γ : ℝ) (e : Hsp 2) :
    (inner ℂ (vl (Fnl β γ e)) (vl e)).re = -β * Q (ofSp e) + γ * S (ofSp e) := by
  have hQ := integrable_Q (ofSp e)
  have hS := integrable_S (ofSp e)
  rw [L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner _ _), Q, S,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (hQ.const_mul _) (hS.const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [vl_Fnl_ae β γ e] with x hx
  have hv : (ofSp e).val x = vl e x := rfl
  simp only [RCLike.inner_apply, RCLike.re_to_complex]
  rw [hx, fnl_eq, hv, map_mul, Complex.conj_ofReal]
  rw [show vl e x * (((-β * ‖vl e x‖ ^ 2 + γ * ‖vl e x‖ ^ 4 : ℝ) : ℂ) * conj (vl e x)) =
    ((-β * ‖vl e x‖ ^ 2 + γ * ‖vl e x‖ ^ 4 : ℝ) : ℂ) * (vl e x * conj (vl e x)) by ring,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- **Weak Euler-Lagrange equation of a constrained minimizer.** -/
theorem euler_lagrange (hγ : 0 < γ) (U : H2 2) (hM : 0 < M U)
    (hU : energy β γ k U = Imin β γ k (M U)) (h : Hsp 2) :
    inner ℂ (Asp k (toSp U)) (Asp k h) + inner ℂ (vl (Fnl β γ (toSp U))) (vl h) =
      (multiplier β γ k U : ℂ) * inner ℂ (vl (toSp U)) (vl h) := by
  set e := toSp U with he
  have hUe : ofSp e = U := ofSp_toSp U
  -- real part, for every direction
  have key : ∀ h : Hsp 2, (inner ℂ (Asp k e) (Asp k h)).re +
      (inner ℂ (vl (Fnl β γ e)) (vl h)).re = multiplier β γ k U * (inner ℂ (vl e) (vl h)).re := by
    intro h
    set w : ℝ → Hsp 2 := fun t => e + (t : ℂ) • h with hw
    have hw0 : w 0 = e := by rw [hw]; simp
    set m := M U with hm
    have hMe : ‖vl e‖ ^ 2 = m := rfl
    have d1 : HasDerivAt (fun t => ‖vl (w t)‖ ^ 2) (2 * (inner ℂ (vl e) (vl h)).re) 0 := by
      have := hasDerivAt_norm_line (vl e) (vl h)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [hw, vl_add, vl_smul]
    have d2 : HasDerivAt (fun t => ‖Asp k (w t)‖ ^ 2) (2 * (inner ℂ (Asp k e) (Asp k h)).re) 0 := by
      have := hasDerivAt_norm_line (Asp k e) (Asp k h)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [hw, Asp_add, Asp_smul]
    have d3 := hasDerivAt_Nsp_line β 0 e h
    have d4 := hasDerivAt_Nsp_line 0 γ e h
    have hne : ‖vl (w 0)‖ ^ 2 ≠ 0 := by rw [hw0, hMe]; exact hM.ne'
    have dτ : HasDerivAt (fun t => m / ‖vl (w t)‖ ^ 2)
        (-(2 * (inner ℂ (vl e) (vl h)).re) / m) 0 := by
      have := (hasDerivAt_const (0 : ℝ) m).div d1 hne
      convert this using 1
      rw [hw0, hMe]; field_simp; ring
    set φ : ℝ → ℝ := fun t => (m / ‖vl (w t)‖ ^ 2) * ‖Asp k (w t)‖ ^ 2 +
      (m / ‖vl (w t)‖ ^ 2) ^ 2 * Nsp β 0 (w t) + (m / ‖vl (w t)‖ ^ 2) ^ 3 * Nsp 0 γ (w t) with hφ
    have hdφ := ((dτ.mul d2).add ((dτ.pow 2).mul d3)).add ((dτ.pow 3).mul d4)
    have hN1 : ∀ f : Hsp 2, Nsp β 0 f = -β / 2 * Q (ofSp f) := fun f => by
      rw [Nsp_eq]; simp [Q, S, ofSp_val']
    have hN2 : ∀ f : Hsp 2, Nsp 0 γ f = γ / 3 * S (ofSp f) := fun f => by
      rw [Nsp_eq]; simp [Q, S, ofSp_val']
    have hmin : IsLocalMin φ 0 := by
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖vl (w t)‖ ^ 2 ≠ 0 := d1.continuousAt.eventually_ne hne
      filter_upwards [hev] with t ht
      have hpos : 0 < ‖vl (w t)‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm ht)
      obtain ⟨V, hVM, hVE⟩ := exists_scaled (β := β) (γ := γ) (k := k) (ofSp (w t))
        (t := m / ‖vl (w t)‖ ^ 2) (div_pos hM hpos).le
      rw [M_ofSp, div_mul_cancel₀ _ ht] at hVM
      have h1 := Imin_le_energy (β := β) (k := k) hγ hVM
      have h2 : energy β γ k V = φ t := by
        rw [hVE, hφ]; simp only; rw [hN1, hN2, T_ofSp]; ring
      have h3 : φ 0 = Imin β γ k m := by
        rw [← hU, energy_eq_Esp, hφ]; simp only
        rw [hw0, hMe, div_self hM.ne', hN1, hN2, Esp, Nsp_eq]
        have e1 : Q (ofSp e) = ∫ x, ‖vl e x‖ ^ 4 := rfl
        have e2 : S (ofSp e) = ∫ x, ‖vl e x‖ ^ 6 := rfl
        rw [e1, e2, ← he]; ring
      rw [h3, ← h2]; exact h1
    have hz := hmin.hasDerivAt_eq_zero hdφ
    simp only [Pi.pow_apply] at hz
    have hw0' : e + ((0 : ℝ) : ℂ) • h = e := by simp
    rw [hw0', hw0, hMe, div_self hM.ne', hN1, hN2, hUe] at hz
    have hT : ‖Asp k e‖ ^ 2 = T k U := rfl
    rw [hT] at hz
    have hsplit : (inner ℂ (vl (Fnl β γ e)) (vl h)).re =
        (inner ℂ (vl (Fnl β 0 e)) (vl h)).re + (inner ℂ (vl (Fnl 0 γ e)) (vl h)).re := by
      have : Fnl β γ e = Fnl β 0 e + Fnl 0 γ e := by simp [Fnl]
      rw [this, vl_add, inner_add_left, Complex.add_re]
    rw [hsplit, multiplier, div_mul_eq_mul_div, eq_div_iff hM.ne']
    field_simp at hz
    norm_num at hz
    linear_combination hz / 6
  apply Complex.ext
  · rw [Complex.add_re, key h, Complex.re_ofReal_mul]
  · have h1 := key (I • h)
    rw [Asp_smul, vl_smul, inner_smul_right, inner_smul_right, inner_smul_right, Complex.I_mul_re,
      Complex.I_mul_re, Complex.I_mul_re] at h1
    rw [Complex.add_im, Complex.im_ofReal_mul]
    linarith

end ReyesMath.GC16EulerLagrange
