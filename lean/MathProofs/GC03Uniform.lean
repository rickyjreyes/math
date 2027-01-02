import MathProofs.GC03Renormalized

/-!
# Uniform mollification estimates

When `H^k ⊂ L^q_loc` with `q > s`, the nonlinearity commutes with the mollification up to an error which
is small uniformly on bounded sets of the homogeneous Sobolev space.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

theorem rn_zero' (n : ℕ) {x : Rd} (hx : 1 / ((n : ℝ) + 1) ≤ ‖x‖) : rn n x = 0 := by
  by_contra h
  have h1 : x ∈ Function.support ((bn d n).normed volume) := h
  rw [(bn d n).support_normed_eq, mem_ball_zero_iff] at h1
  exact absurd h1 (not_lt.2 hx)

/-- **The `L¹` error of the mollification.** -/
theorem mo_err (n : ℕ) {g : Rd → ℂ} {R E : ℝ} (hg : IntegrableOn g (Metric.ball (0 : Rd) (R + 1)))
    (h : ∀ z : Rd, ‖z‖ ≤ 1 / ((n : ℝ) + 1) → ∫ x in Metric.ball (0 : Rd) R, ‖g (x + z) - g x‖ ≤ E) :
    IntegrableOn (fun x => mo n g x - g x) (Metric.ball (0 : Rd) R) ∧
      ∫ x in Metric.ball (0 : Rd) R, ‖mo n g x - g x‖ ≤ E := by
  obtain ⟨G, hG⟩ : ∃ G : Rd → ℂ, G = (Metric.ball (0 : Rd) (R + 1)).indicator g := ⟨_, rfl⟩
  have hGi : Integrable G := hG ▸ locInt_indicator hg
  have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hGg : ∀ x ∈ Metric.ball (0 : Rd) (R + 1), G x = g x := fun x hx => by rw [hG, indicator_of_mem hx]
  have hsub : Metric.ball (0 : Rd) R ⊆ Metric.ball (0 : Rd) (R + 1) := Metric.ball_subset_ball (by linarith)
  have i1 : Integrable (fun P : Rd × Rd => rn n P.2 • G (P.1 - P.2)) (volume.prod volume) := by
    have := (rn_int (d := d) n).convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) hGi
    exact this
  have i2 : Integrable (fun P : Rd × Rd => rn n P.2 • G P.1) (volume.prod volume) :=
    ((rn_int (d := d) n).smul_prod hGi).swap
  have i3 := i1.sub i2
  have e1 : ∀ x ∈ Metric.ball (0 : Rd) R, mo n g x - g x = ∫ z, (rn n z • G (x - z) - rn n z • G x) := by
    intro x hx
    have a1 : mo n g x = mo n G x := mo_congr_ball n (fun y hy => (hGg y hy).symm) hx
    have a2 : mo n G x = ∫ z, rn n z • G (x - z) := by rw [mo_eq]; rfl
    have a3 : Integrable fun z => rn n z • G (x - z) := by
      have := ((mo_slice n hGi.locallyIntegrable x).comp_sub_left x)
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp only
      rw [show x - z - x = -z by abel, rn_neg]
    rw [integral_sub a3 ((rn_int n).smul_const _), integral_smul_const, rn_integral, one_smul, ← a2, a1,
      hGg x (hsub hx)]
  have i4 : Integrable (fun P : Rd × Rd => rn n P.2 • G (P.1 - P.2) - rn n P.2 • G P.1)
      ((volume.restrict (Metric.ball (0 : Rd) R)).prod volume) := by
    have := i3.restrict (s := Metric.ball (0 : Rd) R ×ˢ univ)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at this
  have i5 : Integrable (fun x => ∫ z, (rn n z • G (x - z) - rn n z • G x))
      (volume.restrict (Metric.ball (0 : Rd) R)) := i4.integral_prod_left
  have i6 : IntegrableOn (fun x => mo n g x - g x) (Metric.ball (0 : Rd) R) :=
    i5.congr ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => (e1 x hx).symm))
  refine ⟨i6, ?_⟩
  have h1 : ∫ x in Metric.ball (0 : Rd) R, ‖mo n g x - g x‖ ≤
      ∫ x in Metric.ball (0 : Rd) R, ∫ z, ‖rn n z • G (x - z) - rn n z • G x‖ := by
    refine setIntegral_mono_on i6.norm i4.norm.integral_prod_left measurableSet_ball fun x hx => ?_
    rw [e1 x hx]; exact norm_integral_le_integral_norm _
  refine h1.trans ?_
  rw [integral_integral_swap i4.norm]
  have h2 : ∀ z : Rd, ∫ x in Metric.ball (0 : Rd) R, ‖rn n z • G (x - z) - rn n z • G x‖ ≤ rn n z * E := by
    intro z
    by_cases hz : 1 / ((n : ℝ) + 1) ≤ ‖z‖
    · rw [rn_zero' n hz]; simp
    · have hz' := (not_le.1 hz).le
      have a1 : ∫ x in Metric.ball (0 : Rd) R, ‖rn n z • G (x - z) - rn n z • G x‖ =
          ∫ x in Metric.ball (0 : Rd) R, rn n z * ‖g (x + -z) - g x‖ := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
        have b1 : x - z ∈ Metric.ball (0 : Rd) (R + 1) := by
          rw [mem_ball_zero_iff] at hx ⊢
          exact (norm_sub_le _ _).trans_lt (by linarith)
        simp only
        rw [hGg _ b1, hGg x (hsub hx), ← smul_sub, norm_smul, Real.norm_of_nonneg (rn_nonneg n z), sub_eq_add_neg x z]
      rw [a1, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h (-z) (by rw [norm_neg]; exact hz')) (rn_nonneg n z)
  have h3 : ∫ z : Rd, rn n z * E = E := by rw [integral_mul_const, rn_integral, one_mul]
  refine (integral_mono i4.norm.integral_prod_right ((rn_int n).mul_const E) h2).trans h3.le

/-- **Jensen's inequality.** -/
theorem mo_rpow_le (n : ℕ) {q R : ℝ} (hq : 1 ≤ q) {f : L2 d}
    (hf : IntegrableOn (fun x => ‖f x‖ ^ q) (Metric.ball (0 : Rd) (R + 1))) {x : Rd}
    (hx : x ∈ Metric.ball (0 : Rd) R) : ‖mo n f x‖ ^ q ≤
      mo n ((Metric.ball (0 : Rd) (R + 1)).indicator fun y => ‖f y‖ ^ q) x := by
  have hq0 : 0 < q := by linarith
  have hi := locInt_indicator hf
  obtain ⟨t, ht⟩ : ∃ t, t = ‖mo n f x‖ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ norm_nonneg _
  rw [← ht]
  rcases ht0.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow hq0.ne']
    exact integral_nonneg fun y => mul_nonneg (rn_nonneg n _) (indicator_nonneg (fun _ _ => by positivity) y)
  have h1 : ∀ a : ℝ, 0 ≤ a → t ^ q + q * t ^ (q - 1) * (a - t) ≤ a ^ q := by
    intro a ha
    have h2 := one_add_mul_self_le_rpow_one_add (s := a / t - 1) (by have := div_nonneg ha h0.le; linarith) hq
    rw [add_sub_cancel, Real.div_rpow ha h0.le, le_div_iff₀ (Real.rpow_pos_of_pos h0 _)] at h2
    have h3 : t ^ q = t ^ (q - 1) * t := by
      rw [← Real.rpow_add_one h0.ne', sub_add_cancel]
    refine le_trans (le_of_eq ?_) h2
    rw [h3]; field_simp
  have i1 : Integrable fun y => rn n (y - x) * ‖f y‖ := by
    refine (mo_slice n (locInt_L2 f) x).norm.congr (Eventually.of_forall fun y => ?_)
    simp only [norm_smul, Real.norm_of_nonneg (rn_nonneg n _)]
  have i0 : Integrable fun y => rn n (y - x) := (rn_int n).comp_sub_right x
  have i2 : Integrable fun y => rn n (y - x) * (Metric.ball (0 : Rd) (R + 1)).indicator (fun y => ‖f y‖ ^ q) y :=
    mo_slice n hi.locallyIntegrable x
  have h4 : t ≤ ∫ y, rn n (y - x) * ‖f y‖ := by rw [ht]; exact norm_mo_le n f x
  have h5 : ∫ y : Rd, rn n (y - x) = 1 := by
    rw [integral_sub_right_eq_self (fun y => rn n y), rn_integral]
  have h6 : ∫ y, (rn n (y - x) * (t ^ q - q * t ^ (q - 1) * t) + q * t ^ (q - 1) * (rn n (y - x) * ‖f y‖)) =
      (t ^ q - q * t ^ (q - 1) * t) + q * t ^ (q - 1) * ∫ y, rn n (y - x) * ‖f y‖ := by
    rw [integral_add (i0.mul_const _) (i1.const_mul _), integral_mul_const, h5, one_mul, integral_const_mul]
  have h7 : 0 ≤ q * t ^ (q - 1) := by positivity
  have h8 : t ^ q ≤ (t ^ q - q * t ^ (q - 1) * t) + q * t ^ (q - 1) * ∫ y, rn n (y - x) * ‖f y‖ := by
    nlinarith [mul_le_mul_of_nonneg_left h4 h7]
  refine h8.trans (h6 ▸ integral_mono ((i0.mul_const _).add (i1.const_mul _)) i2 fun y => ?_)
  simp only
  by_cases hy : 1 ≤ ‖y - x‖
  · rw [rn_zero n hy]; simp
  · have hyB : y ∈ Metric.ball (0 : Rd) (R + 1) := by
      rw [mem_ball_zero_iff] at hx ⊢
      have := norm_add_le (y - x) x
      rw [sub_add_cancel] at this
      linarith [not_le.1 hy]
    rw [indicator_of_mem hyB]
    have := mul_le_mul_of_nonneg_left (h1 ‖f y‖ (norm_nonneg _)) (rn_nonneg n (y - x))
    exact le_trans (le_of_eq (by ring)) this

theorem mo_rpow_int (n : ℕ) {q R : ℝ} (hq : 1 ≤ q) {f : L2 d}
    (hf : IntegrableOn (fun x => ‖f x‖ ^ q) (Metric.ball (0 : Rd) (R + 1))) :
    IntegrableOn (fun x => ‖mo n f x‖ ^ q) (Metric.ball (0 : Rd) R) ∧
      ∫ x in Metric.ball (0 : Rd) R, ‖mo n f x‖ ^ q ≤ ∫ x in Metric.ball (0 : Rd) (R + 1), ‖f x‖ ^ q := by
  have hi := locInt_indicator hf
  obtain ⟨m1, m2⟩ := mo_integrable n hi
  have hb := fun x hx => mo_rpow_le n hq hf (x := x) hx
  have hq0 : 0 ≤ q := by linarith
  have j1 : IntegrableOn (fun x => ‖mo n f x‖ ^ q) (Metric.ball (0 : Rd) R) := by
    refine m1.integrableOn.mono' ((mo_smooth n (locInt_L2 f)).continuous.norm.rpow_const
      fun x => Or.inr hq0).aestronglyMeasurable ((ae_restrict_iff' measurableSet_ball).2
        (Eventually.of_forall fun x hx => ?_))
    rw [Real.norm_of_nonneg (by positivity)]; exact hb x hx
  refine ⟨j1, (setIntegral_mono_on j1 m1.integrableOn measurableSet_ball hb).trans ?_⟩
  refine (setIntegral_le_integral m1 (Eventually.of_forall fun x => integral_nonneg fun y =>
    mul_nonneg (rn_nonneg n _) (indicator_nonneg (fun _ _ => by positivity) y))).trans (le_of_eq ?_)
  rw [m2, integral_indicator measurableSet_ball]

/-- The modulus of continuity of the nonlinearity, weighted by a higher power. -/
theorem Fnl_mod (γ : ℝ) {r s q : ℝ} (hr : 1 < r) (hs : 1 < s) (hsq : s < q) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℂ, ‖Fnl 0 γ r s a - Fnl 0 γ r s b‖ ≤
      η * (1 + ‖a‖ ^ q + ‖b‖ ^ q) + C * ‖a - b‖ := by
  have hF : ∀ a : ℂ, ‖Fnl 0 γ r s a‖ = |γ| * ‖a‖ ^ s := fun a => by
    rw [Fnl, zero_mul, sub_zero, norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity), mul_assoc, pow_pred_mul hs (norm_nonneg a)]
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℝ, 1 ≤ N ∧ 2 * |γ| * N ^ (s - q) ≤ η := by
    have h1 : Tendsto (fun x : ℝ => 2 * |γ| * x ^ (-(q - s))) atTop (𝓝 (2 * |γ| * 0)) :=
      (tendsto_rpow_neg_atTop (by linarith)).const_mul _
    rw [mul_zero] at h1
    obtain ⟨N, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hη)).and (eventually_ge_atTop 1)).exists
    refine ⟨N, h3, ?_⟩
    rw [show s - q = -(q - s) by ring]; exact h2.le
  have hN0 : 0 < N := by linarith
  have huc : UniformContinuousOn (Fnl 0 γ r s) (Metric.closedBall (0 : ℂ) N) :=
    (isCompact_closedBall 0 N).uniformContinuousOn_of_continuous (continuous_Fnl hr hs).continuousOn
  obtain ⟨θ, hθ, h1⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  refine ⟨2 * |γ| * N ^ s / θ, by positivity, fun a b => ?_⟩
  have hbig : ∀ a b : ℂ, N < ‖a‖ → ‖b‖ ≤ ‖a‖ → ‖Fnl 0 γ r s a - Fnl 0 γ r s b‖ ≤ η * ‖a‖ ^ q := by
    intro a b ha hab
    have ha0 : 0 < ‖a‖ := hN0.trans ha
    have h2 : ‖b‖ ^ s ≤ ‖a‖ ^ s := Real.rpow_le_rpow (norm_nonneg _) hab (by linarith)
    have h3 : ‖a‖ ^ s = ‖a‖ ^ (s - q) * ‖a‖ ^ q := by rw [← Real.rpow_add ha0, sub_add_cancel]
    have h4 : ‖a‖ ^ (s - q) ≤ N ^ (s - q) := Real.rpow_le_rpow_of_nonpos hN0 ha.le (by linarith)
    have h5 : 0 ≤ ‖a‖ ^ q := by positivity
    calc _ ≤ |γ| * ‖a‖ ^ s + |γ| * ‖b‖ ^ s := by rw [← hF, ← hF]; exact norm_sub_le _ _
      _ ≤ 2 * |γ| * ‖a‖ ^ s := by nlinarith [abs_nonneg γ]
      _ = 2 * |γ| * ‖a‖ ^ (s - q) * ‖a‖ ^ q := by rw [h3]; ring
      _ ≤ 2 * |γ| * N ^ (s - q) * ‖a‖ ^ q := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hN h5
  have ha0 : 0 ≤ ‖a‖ ^ q := by positivity
  have hb0 : 0 ≤ ‖b‖ ^ q := by positivity
  have hc0 : 0 ≤ 2 * |γ| * N ^ s / θ * ‖a - b‖ := by positivity
  by_cases hA : ‖a‖ ≤ N ∧ ‖b‖ ≤ N
  · by_cases hd : ‖a - b‖ < θ
    · have := (h1 a (mem_closedBall_zero_iff.2 hA.1) b (mem_closedBall_zero_iff.2 hA.2)
        (by rw [dist_eq_norm]; exact hd)).le
      rw [dist_eq_norm] at this
      nlinarith
    · have h2 : ‖Fnl 0 γ r s a - Fnl 0 γ r s b‖ ≤ 2 * |γ| * N ^ s := by
        have e1 := Real.rpow_le_rpow (norm_nonneg a) hA.1 (by linarith : 0 ≤ s)
        have e2 := Real.rpow_le_rpow (norm_nonneg b) hA.2 (by linarith : 0 ≤ s)
        calc _ ≤ |γ| * ‖a‖ ^ s + |γ| * ‖b‖ ^ s := by rw [← hF, ← hF]; exact norm_sub_le _ _
          _ ≤ _ := by nlinarith [abs_nonneg γ]
      have h3 : 2 * |γ| * N ^ s ≤ 2 * |γ| * N ^ s / θ * ‖a - b‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
        exact mul_le_mul_of_nonneg_left (not_lt.1 hd) (by positivity)
      have : 0 ≤ η * (1 + ‖a‖ ^ q + ‖b‖ ^ q) := by positivity
      linarith
  · rcases le_total ‖b‖ ‖a‖ with hab | hab
    · have : N < ‖a‖ := by
        by_contra h; exact hA ⟨not_lt.1 h, hab.trans (not_lt.1 h)⟩
      have := hbig a b this hab
      nlinarith
    · have : N < ‖b‖ := by
        by_contra h; exact hA ⟨hab.trans (not_lt.1 h), not_lt.1 h⟩
      have := hbig b a this hab
      rw [norm_sub_rev] at this
      nlinarith

end ReyesMath.GC03
