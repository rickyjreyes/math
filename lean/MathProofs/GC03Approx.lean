import MathProofs.GC03Trunc
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall

/-!
# Truncated equations

For a truncation level `N` the equation `i w' = min((-Δ)^p, N) w + γ tp_a(w) - β tp_b(w)` is an
ordinary differential equation in `L²` with a Lipschitz field.  Its solutions are global and
conserve the mass and the truncated energy (`trunc_solution`).
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal NNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

/-! ### Global solutions of Lipschitz equations with conserved norm -/

section ODE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The radial factor. -/
def rc (R : ℝ) (x : E) : ℝ := min 1 (R / ‖x‖)

theorem norm_ofReal_smul' {c : ℝ} (hc : 0 ≤ c) (x : E) : ‖((c : ℝ) : ℂ) • x‖ = c * ‖x‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]

theorem rc_nonneg {R : ℝ} (hR : 0 ≤ R) (x : E) : 0 ≤ rc R x := le_min zero_le_one (by positivity)

theorem rc_mul {R : ℝ} (hR : 0 ≤ R) (x : E) : rc R x * ‖x‖ = min ‖x‖ R := by
  rcases (norm_nonneg x).eq_or_lt with h | h
  · rw [← h, mul_zero, min_eq_left hR]
  · rw [rc, min_mul_of_nonneg _ _ h.le, one_mul, div_mul_cancel₀ _ h.ne']

theorem rc_lip {R : ℝ} (hR : 0 ≤ R) (x y : E) :
    ‖((rc R x : ℝ) : ℂ) • x - ((rc R y : ℝ) : ℂ) • y‖ ≤ 2 * ‖x - y‖ := by
  wlog h : ‖y‖ ≤ ‖x‖ generalizing x y
  · rw [norm_sub_rev, norm_sub_rev x]; exact this y x (le_of_not_ge h)
  rcases (norm_nonneg y).eq_or_lt with hy | hy
  · rw [norm_eq_zero.1 hy.symm, smul_zero, sub_zero, sub_zero,
      norm_ofReal_smul' (rc_nonneg hR x), rc_mul hR]
    linarith [min_le_left ‖x‖ R, norm_nonneg x]
  have hx : 0 < ‖x‖ := hy.trans_le h
  have h0 : 0 ≤ rc R x := rc_nonneg hR x
  have h1 : rc R x ≤ rc R y := min_le_min_left _ (by gcongr)
  have e : ((rc R x : ℝ) : ℂ) • x - ((rc R y : ℝ) : ℂ) • y =
      ((rc R x : ℝ) : ℂ) • (x - y) + ((rc R x - rc R y : ℝ) : ℂ) • y := by
    rw [smul_sub, Complex.ofReal_sub, sub_smul]; abel
  have h2 := rc_mul hR x
  have h3 := rc_mul hR y
  have h4 : min ‖y‖ R ≤ min ‖x‖ R := min_le_min_right _ h
  have h5 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le _ _
  have h6 : rc R x ≤ 1 := min_le_left _ _
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_ofReal_smul' h0, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 h1)]
  have h7 : (rc R y - rc R x) * ‖y‖ ≤ rc R x * (‖x‖ - ‖y‖) := by nlinarith
  have h8 : rc R x * (‖x‖ - ‖y‖) ≤ 1 * ‖x - y‖ :=
    mul_le_mul h6 h5 (sub_nonneg.2 h) zero_le_one
  have h9 : rc R x * ‖x - y‖ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
  linarith

variable [CompleteSpace E]

theorem global_bounded {V : E → E} {K : ℝ≥0} (hV : LipschitzWith K V) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, ‖V x‖ ≤ B) (u₀ : E) : ∃ W : ℝ → E, W 0 = u₀ ∧ ∀ t, HasDerivAt W (V (W t)) t := by
  have hloc : ∀ n : ℕ, ∃ α : ℝ → E, α 0 = u₀ ∧ ∀ t ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
      HasDerivWithinAt α (V (α t)) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) t := by
    intro n
    have hT : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have h0 : (0 : ℝ) ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := ⟨by linarith, hT⟩
    have hPL : IsPicardLindelof (fun _ => V) (tmin := -((n : ℝ) + 1)) (tmax := (n : ℝ) + 1) ⟨0, h0⟩
        u₀ ⟨B * ((n : ℝ) + 1), mul_nonneg hB hT⟩ 0 ⟨B, hB⟩ K := by
      refine ⟨fun t _ => hV.lipschitzOnWith, fun x _ => continuousOn_const, fun t _ x _ => ?_, ?_⟩
      · rw [NNReal.coe_mk]; exact hb x
      · simp only [NNReal.coe_mk, NNReal.coe_zero, sub_zero, zero_sub, neg_neg, max_self]
        exact le_refl _
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα0 hα using hloc
  have hder : ∀ (n : ℕ) (t : ℝ), |t| < (n : ℝ) + 1 → HasDerivAt (α n) (V (α n t)) t := by
    intro n t ht
    have h1 := neg_abs_le t
    have h2 := le_abs_self t
    exact (hα n t ⟨by linarith, by linarith⟩).hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
  have hcons : ∀ (m n : ℕ) (t : ℝ), |t| < (m : ℝ) + 1 → |t| < (n : ℝ) + 1 → α m t = α n t := by
    intro m n t hm hn
    obtain ⟨T, hT⟩ : ∃ T, T = min ((m : ℝ) + 1) ((n : ℝ) + 1) := ⟨_, rfl⟩
    have hTm : T ≤ (m : ℝ) + 1 := hT ▸ min_le_left _ _
    have hTn : T ≤ (n : ℝ) + 1 := hT ▸ min_le_right _ _
    have htT : |t| < T := hT ▸ lt_min hm hn
    have hT0 : 0 < T := lt_of_le_of_lt (abs_nonneg t) htT
    have key := ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ)
      (fun s _ => hV.lipschitzOnWith) (show (0 : ℝ) ∈ Ioo (-T) T from ⟨by linarith, hT0⟩)
      (fun s hs => ⟨hder m s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩), trivial⟩)
      (fun s hs => ⟨hder n s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩), trivial⟩)
      ((hα0 m).trans (hα0 n).symm)
    exact key ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  refine ⟨fun t => α ⌈|t|⌉₊ t, hα0 _, fun t => ?_⟩
  have hn : |t| < (⌈|t|⌉₊ : ℝ) + 1 := lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  refine (hder _ t hn).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds hn)] with s hs
  exact hcons _ _ s (lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)) hs

theorem hasDerivAt_of_taylor {Φ : E → ℝ} {g G : E} {C : ℝ}
    (h : ∀ f, |Φ f - Φ g - (inner ℂ (f - g) G).re| ≤ C * ‖f - g‖ ^ 2) {W : ℝ → E} {W' : E} {t : ℝ}
    (hW : HasDerivAt W W' t) (hg : W t = g) :
    HasDerivAt (fun τ => Φ (W τ)) (inner ℂ W' G).re t := by
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] ℝ, ∀ x, L x = (inner ℂ x G).re :=
    ⟨Complex.reCLM.comp ((innerSL ℂ G).restrictScalars ℝ), fun x => by
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, Complex.reCLM_apply,
        ContinuousLinearMap.coe_restrictScalars', innerSL_apply]
      exact inner_re_symm (𝕜 := ℂ) _ _⟩
  have h1 : HasFDerivAt Φ L g := by
    refine .of_isLittleO ?_
    have h2 : (fun f => Φ f - Φ g - L (f - g)) =O[𝓝 g] fun f => ‖f - g‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun f => ?_)
      rw [hL, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact h f
    exact h2.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub g one_lt_two)
  rw [← hL]
  exact (hg ▸ h1).comp_hasDerivAt t hW

/-- Global solutions with conserved norm. -/
theorem global_ode {V : E → E} {K : ℝ≥0} (hV : LipschitzWith K V)
    (hm : ∀ (c : ℝ) (x : E), (inner ℂ x (V (((c : ℝ) : ℂ) • x))).re = 0) (u₀ : E) :
    ∃ W : ℝ → E, W 0 = u₀ ∧ (∀ t, HasDerivAt W (V (W t)) t) ∧ ∀ t, ‖W t‖ = ‖u₀‖ := by
  obtain ⟨R, hR⟩ : ∃ R, R = ‖u₀‖ := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ norm_nonneg _
  have h1 : LipschitzWith (K * 2) fun x => V (((rc R x : ℝ) : ℂ) • x) := by
    refine hV.comp (LipschitzWith.of_dist_le_mul fun x y => ?_)
    rw [dist_eq_norm, dist_eq_norm]; exact rc_lip hR0 x y
  have h2 : ∀ x, ‖V (((rc R x : ℝ) : ℂ) • x)‖ ≤ ‖V 0‖ + K * R := by
    intro x
    have h3 := hV.dist_le_mul (((rc R x : ℝ) : ℂ) • x) 0
    rw [dist_eq_norm, dist_zero_right, norm_ofReal_smul' (rc_nonneg hR0 x),
      rc_mul hR0] at h3
    have h4 := norm_le_norm_add_norm_sub' (V (((rc R x : ℝ) : ℂ) • x)) (V 0)
    have h5 : (K : ℝ) * min ‖x‖ R ≤ K * R := mul_le_mul_of_nonneg_left (min_le_right _ _) K.2
    linarith
  obtain ⟨W, hW0, hW⟩ := global_bounded h1 (by positivity) h2 u₀
  have h3 : ∀ t, ‖W t‖ ^ 2 = ‖W 0‖ ^ 2 := by
    have h4 : ∀ t, HasDerivAt (fun t => ‖W t‖ ^ 2) 0 t := by
      intro t
      have h5 := hasDerivAt_of_taylor (Φ := fun f : E => ‖f‖ ^ 2) (g := W t) (G := (2 : ℂ) • W t)
        (C := 1) (fun f => by
          have h6 : ‖f‖ ^ 2 = ‖W t‖ ^ 2 + 2 * (inner ℂ (f - W t) (W t)).re + ‖f - W t‖ ^ 2 := by
            have h7 := @norm_add_sq ℂ _ _ _ _ (f - W t) (W t)
            rw [sub_add_cancel] at h7
            have h8 : RCLike.re (inner ℂ (f - W t) (W t)) = (inner ℂ (f - W t) (W t)).re := rfl
            rw [h7, h8]; ring
          have h9 : (inner ℂ (f - W t) ((2 : ℂ) • W t)).re = 2 * (inner ℂ (f - W t) (W t)).re := by
            rw [inner_smul_right, Complex.mul_re]
            have e1 : (2 : ℂ).re = 2 := rfl
            have e2 : (2 : ℂ).im = 0 := rfl
            rw [e1, e2, zero_mul, sub_zero]
          simp only
          rw [h6, h9, one_mul, show ‖W t‖ ^ 2 + 2 * (inner ℂ (f - W t) (W t)).re + ‖f - W t‖ ^ 2 -
            ‖W t‖ ^ 2 - 2 * (inner ℂ (f - W t) (W t)).re = ‖f - W t‖ ^ 2 by ring,
            abs_of_nonneg (sq_nonneg _)]) (hW t) rfl
      have h6 : (inner ℂ (V (((rc R (W t) : ℝ) : ℂ) • W t)) ((2 : ℂ) • W t)).re = 0 := by
        have h7 := hm (rc R (W t)) (W t)
        have h8 : (inner ℂ (V (((rc R (W t) : ℝ) : ℂ) • W t)) (W t)).re = 0 := by
          rw [← h7]; exact inner_re_symm (𝕜 := ℂ) _ _
        rw [inner_smul_right, Complex.mul_re, h8]; simp
      rwa [h6] at h5
    intro t
    exact is_const_of_deriv_eq_zero (fun t => (h4 t).differentiableAt) (fun t => (h4 t).deriv) t 0
  have h4 : ∀ t, ‖W t‖ = R := by
    intro t
    have := h3 t
    rw [hW0, ← hR] at this
    exact (pow_left_inj₀ (norm_nonneg _) hR0 two_ne_zero).1 this
  refine ⟨W, hW0, fun t => ?_, fun t => hR ▸ h4 t⟩
  have h5 := hW t
  have h6 : ((rc R (W t) : ℝ) : ℂ) • W t = W t := by
    rcases hR0.eq_or_lt with h7 | h7
    · have : W t = 0 := norm_eq_zero.1 ((h4 t).trans h7.symm)
      rw [this, smul_zero]
    · rw [rc, h4 t, div_self h7.ne', min_self, Complex.ofReal_one, one_smul]
  rwa [h6] at h5

end ODE

end ReyesMath.GC03
