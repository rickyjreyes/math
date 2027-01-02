import MathProofs.GC41Flow

/-!
# Small-data global solutions and stability of `u_t = Lu - |u|²u` when the symbol of `L` is at most `-1/2`
-/

open Filter Topology Complex Set MeasureTheory
open scoped ComplexConjugate ENNReal BoundedContinuousFunction
noncomputable section
namespace ReyesMath.GC41

variable {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
variable {lam : (Fin d → ℤ) → ℝ} (hl : ∀ n, lam n ≤ -(1 / 2))

include hs in
theorem continuous_cub : Continuous (cub hs : E d → E d) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun x : E d => 3 * Cs d s ^ 2 * (‖x₀‖ + 1) ^ 2 * ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
    have h2 : Continuous fun x : E d => 3 * Cs d s ^ 2 * (‖x₀‖ + 1) ^ 2 * ‖x - x₀‖ :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    have h3 := h2.tendsto x₀
    rwa [sub_self, norm_zero, mul_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  refine cub_lip hs ?_ (by linarith)
  have := norm_sub_norm_le x x₀
  linarith

attribute [local irreducible] Sg cub

/-- The Duhamel integral. -/
def duh (g : ℝ → E d) (t : ℝ) : E d := ∫ τ in (0 : ℝ)..max t 0, Sg hl (t - τ) (g τ)

theorem continuous_integrand {g : ℝ → E d} (hg : Continuous g) (t : ℝ) :
    Continuous fun τ => Sg hl (t - τ) (g τ) := by
  have h1 : Continuous fun τ : ℝ => ((t - τ, g τ) : ℝ × E d) := (continuous_const.sub continuous_id).prodMk hg
  exact (continuous_Sg₂ hl).comp h1

theorem continuous_duh {g : ℝ → E d} (hg : Continuous g) : Continuous (duh hl g) := by
  have h0 : Continuous fun p : ℝ × ℝ => ((p.1 - p.2, g p.2) : ℝ × E d) :=
    (continuous_fst.sub continuous_snd).prodMk (hg.comp continuous_snd)
  have h1 : Continuous (Function.uncurry fun t τ : ℝ => Sg hl (t - τ) (g τ)) := (continuous_Sg₂ hl).comp h0
  have h2 : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h1 h2

theorem integral_exp_le {t : ℝ} (ht : 0 ≤ t) : ∫ τ in (0 : ℝ)..t, Real.exp (-((t - τ) / 2)) ≤ 2 := by
  have h1 : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt (fun τ => 2 * Real.exp (-((t - τ) / 2))) (Real.exp (-((t - τ) / 2))) τ := by
    intro τ _
    have h2 : HasDerivAt (fun τ : ℝ => -((t - τ) / 2)) (1 / 2) τ :=
      (((hasDerivAt_id τ).const_sub t).div_const 2).neg.congr_deriv (by ring)
    exact (h2.exp.const_mul 2).congr_deriv (by ring)
  have hce : Continuous fun τ : ℝ => Real.exp (-((t - τ) / 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hce.intervalIntegrable _ _)]
  have h2 := Real.exp_pos (-((t - 0) / 2))
  rw [sub_self, zero_div, neg_zero, Real.exp_zero]; linarith

theorem norm_duh_le {g : ℝ → E d} {K : ℝ} (hK : ∀ τ, ‖g τ‖ ≤ K) (t : ℝ) : ‖duh hl g t‖ ≤ 2 * K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have ht : 0 ≤ max t 0 := le_max_right _ _
  have h1 : ‖duh hl g t‖ ≤ ∫ τ in (0 : ℝ)..max t 0, Real.exp (-((max t 0 - τ) / 2)) * K := by
    have hce : Continuous fun τ : ℝ => Real.exp (-((max t 0 - τ) / 2)) * K := by fun_prop
    refine intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall fun τ hτ => ?_)
      (hce.intervalIntegrable _ _)
    have h2 : max (t - τ) 0 = max t 0 - τ := by
      rcases le_total t 0 with h | h
      · rw [max_eq_right h] at hτ; exact absurd (hτ.1.trans_le hτ.2) (lt_irrefl _)
      · rw [max_eq_left h] at hτ ⊢; exact max_eq_left (by linarith [hτ.2])
    have h3 := norm_Sg_le hl (t - τ)
    rw [h2] at h3
    exact ((Sg hl (t - τ)).le_opNorm _).trans (mul_le_mul h3 (hK τ) (norm_nonneg _) (Real.exp_pos _).le)
  refine h1.trans ?_
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (integral_exp_le ht) hK0

theorem duh_sub {g g' : ℝ → E d} (hg : Continuous g) (hg' : Continuous g') (t : ℝ) :
    duh hl g t - duh hl g' t = duh hl (fun τ => g τ - g' τ) t := by
  rw [duh, duh, duh, ← intervalIntegral.integral_sub ((continuous_integrand hl hg t).intervalIntegrable _ _)
    ((continuous_integrand hl hg' t).intervalIntegrable _ _)]
  congr 1; funext τ; rw [map_sub]

/-- **Small data give a global mild solution.** -/
theorem exists_mild {r : ℝ} (hr : 0 < r) (hr2 : 12 * Cs d s ^ 2 * r ^ 2 ≤ 1) {x₀ : E d} (hx₀ : ‖x₀‖ ≤ r / 2) :
    ∃ u : ℝ → E d, Continuous u ∧ (∀ t, ‖u t‖ ≤ r) ∧
      ∀ t, u t = Sg hl t x₀ - duh hl (fun τ => cub hs (u τ)) t := by
  have hC := Cs_nonneg (d := d) s
  have hcub : ∀ x : E d, ‖x‖ ≤ r → ‖cub hs x‖ ≤ r / 12 := fun x hx => by
    refine (norm_cub_le hs x).trans ?_
    have h1 : ‖x‖ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hx 3
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Cs d s))
    nlinarith
  have hball : ∀ u : ℝ →ᵇ E d, ‖u‖ ≤ r → ∀ t, ‖Sg hl t x₀ - duh hl (fun τ => cub hs (u τ)) t‖ ≤ r := by
    intro u hu t
    have h1 : ‖Sg hl t x₀‖ ≤ r / 2 :=
      ((Sg hl t).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_Sg_le_one hl t)).trans hx₀)
    have h2 := norm_duh_le hl (g := fun τ => cub hs (u τ)) (fun τ => hcub _ ((u.norm_coe_le_norm τ).trans hu)) t
    have h3 := norm_sub_le (Sg hl t x₀) (duh hl (fun τ => cub hs (u τ)) t)
    linarith
  have hcont : ∀ u : ℝ →ᵇ E d, Continuous fun t => Sg hl t x₀ - duh hl (fun τ => cub hs (u τ)) t := fun u =>
    (continuous_Sg hl x₀).sub (continuous_duh hl ((continuous_cub hs).comp u.continuous))
  classical
  let Φ : (ℝ →ᵇ E d) → (ℝ →ᵇ E d) := fun u => if h : ‖u‖ ≤ r then
    BoundedContinuousFunction.ofNormedAddCommGroup _ (hcont u) r (hball u h) else 0
  have hΦ : ∀ u, ‖u‖ ≤ r → ∀ t, Φ u t = Sg hl t x₀ - duh hl (fun τ => cub hs (u τ)) t := fun u hu t => by
    simp only [Φ, dif_pos hu]; rfl
  let B : Set (ℝ →ᵇ E d) := {u | ‖u‖ ≤ r}
  have hBc : IsComplete B := (isClosed_le continuous_norm continuous_const).isComplete
  have hmaps : MapsTo Φ B B := fun u hu => by
    refine (BoundedContinuousFunction.norm_le hr.le).2 fun t => ?_
    rw [hΦ u hu]; exact hball u hu t
  have hlip : ContractingWith (1 / 2) (hmaps.restrict Φ B B) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := v
    show dist (Φ u) (Φ v) ≤ _ * dist u v
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    have hcu : Continuous fun τ => cub hs (u τ) := (continuous_cub hs).comp u.continuous
    have hcv : Continuous fun τ => cub hs (v τ) := (continuous_cub hs).comp v.continuous
    rw [hΦ u hu, hΦ v hv, dist_eq_norm, sub_sub_sub_cancel_left, duh_sub hl hcv hcu]
    have h1 := norm_duh_le hl (g := fun τ => cub hs (v τ) - cub hs (u τ)) (K := 3 * Cs d s ^ 2 * r ^ 2 * dist u v)
      (fun τ => (cub_lip hs ((v.norm_coe_le_norm τ).trans hv) ((u.norm_coe_le_norm τ).trans hu)).trans (by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← dist_eq_norm, dist_comm]; exact BoundedContinuousFunction.dist_coe_le_dist τ)) t
    refine h1.trans ?_
    have h2 : (0 : ℝ) ≤ dist u v := dist_nonneg
    push_cast
    nlinarith
  obtain ⟨u, hu, hfix, -⟩ := hlip.exists_fixedPoint' hBc hmaps (x := 0) (by show ‖(0 : ℝ →ᵇ E d)‖ ≤ r; simpa using hr.le)
    (edist_ne_top _ _)
  have hu' : ‖u‖ ≤ r := hu
  refine ⟨u, u.continuous, fun t => (u.norm_coe_le_norm t).trans hu', fun t => ?_⟩
  rw [← hΦ u hu', hfix.eq]

/-- Evaluation at a frequency. -/
def ev (n : Fin d → ℤ) : E d →L[ℂ] ℂ :=
  LinearMap.mkContinuous { toFun := fun x => x n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    fun x => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x n

theorem ev_apply (n : Fin d → ℤ) (x : E d) : ev n x = x n := rfl

/-- Each coefficient of a mild solution solves its ordinary differential equation. -/
theorem mild_coeff {g u : ℝ → E d} (hg : Continuous g) {x₀ : E d} (hu : ∀ t, u t = Sg hl t x₀ - duh hl g t)
    (n : Fin d → ℤ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => u τ n) ((lam n : ℂ) * u t n - g t n) (Ici 0) t := by
  have hgn : Continuous fun τ => g τ n := (ev n).continuous.comp hg
  have hc : Continuous fun τ : ℝ => Complex.exp (-(τ * lam n)) * g τ n := by fun_prop
  have key : ∀ t, 0 ≤ t → u t n = Complex.exp (t * lam n) * (x₀ n - ∫ τ in (0 : ℝ)..t, Complex.exp (-(τ * lam n)) * g τ n) := by
    intro t ht
    have h1 : duh hl g t n = ∫ τ in (0 : ℝ)..t, Complex.exp (t * lam n) * (Complex.exp (-(τ * lam n)) * g τ n) := by
      rw [← ev_apply n, duh, max_eq_left ht]
      rw [← (ev n).intervalIntegral_comp_comm ((continuous_integrand hl hg t).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le ht] at hτ
      beta_reduce
      rw [ev_apply, Sg_apply, max_eq_left (by linarith [hτ.2]), ← mul_assoc, ← Complex.exp_add]
      congr 1; push_cast; congr 1; ring
    rw [hu t, lp.coeFn_sub, Pi.sub_apply, h1, Sg_apply, max_eq_left ht, intervalIntegral.integral_const_mul]
    push_cast; ring
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp (t * lam n) *
      (x₀ n - ∫ τ in (0 : ℝ)..t, Complex.exp (-(τ * lam n)) * g τ n))
      (Complex.exp (t * lam n) * lam n * (x₀ n - ∫ τ in (0 : ℝ)..t, Complex.exp (-(τ * lam n)) * g τ n) +
        Complex.exp (t * lam n) * (-(Complex.exp (-(t * lam n)) * g t n))) t := by
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp (t * lam n)) (Complex.exp (t * lam n) * lam n) t := by
      have := (((hasDerivAt_id t).ofReal_comp).mul_const (lam n : ℂ)).cexp
      simpa using this
    exact h3.mul (((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)).const_sub _)
  refine (h2.hasDerivWithinAt.congr_deriv ?_).congr (fun τ hτ => key τ hτ) (key t ht)
  have e : Complex.exp (t * lam n) * Complex.exp (-(t * lam n)) = 1 := by rw [← Complex.exp_add]; simp
  rw [key t ht]
  linear_combination -(g t n) * e

include hs hl in
/-- **Existence** of a global solution for small data. -/
theorem exists_sol {l : List (RatCode × List ℕ)} (hsy : ∀ n : Fin d → ℤ, symb (l, cubicTerm) n = lam n)
    {r : ℝ} (hr : 0 < r) (hr2 : 12 * Cs d s ^ 2 * r ^ 2 ≤ 1) {a : (Fin d → ℤ) → ℂ} (ha : InHs s a)
    (ha2 : nrm s a ≤ r / 2) : ∃ u, IsSol (l, cubicTerm) s u ∧ u 0 = a := by
  obtain ⟨u, hc, -, hu⟩ := exists_mild hs hl hr hr2 (x₀ := toE ha) (by rw [norm_toE]; exact ha2)
  refine ⟨fun t => co s (u t), ⟨fun t _ => inHs_co s _, fun t _ => ?_, fun t ht n => ?_⟩, ?_⟩
  · simp_rw [nrm_co_sub]
    have h1 : Continuous fun τ => ‖u τ - u t‖ := (hc.sub continuous_const).norm
    have h2 := h1.tendsto t
    rw [sub_self, norm_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h1 := (mild_coeff hl ((continuous_cub hs).comp hc) hu n ht).div_const (wt s n : ℂ)
    refine h1.congr_deriv ?_
    rw [hsy, nonl_cubic, ← co_cub hs]
    simp only [co, Function.comp_apply]; ring
  · show co s (u 0) = a
    have h0 : u 0 = toE ha := by
      rw [hu 0, duh, max_self, intervalIntegral.integral_same, sub_zero]
      ext n; rw [Sg_apply, max_self, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [h0, co_toE]

/-! ### A priori bound for every solution -/

include hs hl in
/-- On an interval where the solution stays in the ball of radius `2η`, it stays in the ball of radius `√2 η`. -/
theorem bootstrap {l : List (RatCode × List ℕ)} (hsy : ∀ n : Fin d → ℤ, symb (l, cubicTerm) n = lam n)
    {u : ℝ → (Fin d → ℤ) → ℂ} (hu : IsSol (l, cubicTerm) s u) {η : ℝ} (hη : 0 < η)
    (hη2 : 128 * (Cs d s ^ 2 * η ^ 2) ^ 2 ≤ 1) (h0 : nrm s (u 0) ≤ η) {T : ℝ} (hT : 0 ≤ T)
    (hb : ∀ t ∈ Icc 0 T, nrm s (u t) ≤ 2 * η) : nrm s (u T) ^ 2 ≤ 2 * η ^ 2 := by
  -- bound for the nonlinear term
  have hN : ∀ t ∈ Icc 0 T, ∀ A : Finset (Fin d → ℤ),
      ∑ n ∈ A, wt s n ^ 2 * ‖nonl (l, cubicTerm) (u t) n‖ ^ 2 ≤ η ^ 2 / 2 := by
    intro t ht A
    have hm := hu.mem t ht.1
    have h1 := norm_cub_le hs (toE hm)
    rw [norm_toE] at h1
    have h2 := hb t ht
    have h3 : ‖cub hs (toE hm)‖ ≤ Cs d s ^ 2 * (2 * η) ^ 3 :=
      h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nrm_nonneg _ _) h2 3) (sq_nonneg _))
    have h4 : ∑ n ∈ A, wt s n ^ 2 * ‖nonl (l, cubicTerm) (u t) n‖ ^ 2 ≤ ‖cub hs (toE hm)‖ ^ 2 := by
      rw [norm_sq_E]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
        ((summable_E (cub hs (toE hm))).sum_le_tsum A fun _ _ => sq_nonneg _)
      rw [nonl_cubic, norm_neg, apply_eq_co s, co_cub, co_toE, wt_norm_sq, wt_sq]
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h6 : (Cs d s ^ 2 * (2 * η) ^ 3) ^ 2 = 64 * (Cs d s ^ 2 * η ^ 2) ^ 2 * η ^ 2 := by ring
    rw [h6] at h5
    nlinarith [sq_nonneg η]
  -- truncated energies
  have hA : ∀ A : Finset (Fin d → ℤ), ∑ n ∈ A, wt s n ^ 2 * ‖u T n‖ ^ 2 ≤ 2 * η ^ 2 := by
    intro A
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun t => ∑ n ∈ A, wt s n ^ 2 * ‖u t n‖ ^ 2 := ⟨_, rfl⟩
    have hd : ∀ t, 0 ≤ t → HasDerivWithinAt φ (∑ n ∈ A, wt s n ^ 2 *
        (2 * (conj (u t n) * ((lam n : ℂ) * u t n + nonl (l, cubicTerm) (u t) n)).re)) (Ici 0) t := by
      intro t ht
      rw [hφ]
      refine HasDerivWithinAt.fun_sum fun n _ => (HasDerivWithinAt.const_mul _ ?_)
      have h1 := hu.eqn t ht n
      rw [hsy] at h1
      have h2 := h1.norm_sq
      refine h2.congr_deriv ?_
      rw [Complex.inner, mul_comm (conj (u t n))]
    have hdle : ∀ t ∈ Icc 0 T, ∑ n ∈ A, wt s n ^ 2 *
        (2 * (conj (u t n) * ((lam n : ℂ) * u t n + nonl (l, cubicTerm) (u t) n)).re) ≤ -(φ t / 2) + η ^ 2 := by
      intro t ht
      have h1 : ∀ n ∈ A, wt s n ^ 2 * (2 * (conj (u t n) * ((lam n : ℂ) * u t n + nonl (l, cubicTerm) (u t) n)).re) ≤
          -(wt s n ^ 2 * ‖u t n‖ ^ 2 / 2) + 2 * (wt s n ^ 2 * ‖nonl (l, cubicTerm) (u t) n‖ ^ 2) := by
        intro n _
        have h2 : (conj (u t n) * ((lam n : ℂ) * u t n + nonl (l, cubicTerm) (u t) n)).re =
            lam n * ‖u t n‖ ^ 2 + (conj (u t n) * nonl (l, cubicTerm) (u t) n).re := by
          rw [mul_add, Complex.add_re]
          congr 1
          rw [show conj (u t n) * ((lam n : ℂ) * u t n) = (lam n : ℂ) * (u t n * conj (u t n)) by ring,
            Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have h3 : (conj (u t n) * nonl (l, cubicTerm) (u t) n).re ≤ ‖u t n‖ * ‖nonl (l, cubicTerm) (u t) n‖ := by
          refine (Complex.re_le_norm _).trans (le_of_eq ?_)
          rw [norm_mul, RCLike.norm_conj]
        have h4 : lam n * ‖u t n‖ ^ 2 ≤ -(1 / 2) * ‖u t n‖ ^ 2 := mul_le_mul_of_nonneg_right (hl n) (sq_nonneg _)
        rw [h2]
        have h5 : 2 * (lam n * ‖u t n‖ ^ 2 + (conj (u t n) * nonl (l, cubicTerm) (u t) n).re) ≤
            -(‖u t n‖ ^ 2 / 2) + 2 * ‖nonl (l, cubicTerm) (u t) n‖ ^ 2 := by
          nlinarith [sq_nonneg (‖u t n‖ - 2 * ‖nonl (l, cubicTerm) (u t) n‖)]
        have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (wt s n))
        linarith
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, hφ]
      have := hN t ht A
      linarith
    -- integrate
    have hanti : AntitoneOn (fun t => Real.exp (t / 2) * (φ t - 2 * η ^ 2)) (Icc 0 T) := by
      have hder : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => Real.exp (t / 2) * (φ t - 2 * η ^ 2))
          (Real.exp (t / 2) * (1 / 2) * (φ t - 2 * η ^ 2) + Real.exp (t / 2) * (∑ n ∈ A, wt s n ^ 2 *
            (2 * (conj (u t n) * ((lam n : ℂ) * u t n + nonl (l, cubicTerm) (u t) n)).re))) (Ici 0) t := fun t ht =>
        (((hasDerivAt_id t).div_const 2).exp.hasDerivWithinAt).mul ((hd t ht).sub_const _)
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun t ht => ((hder t ht.1).continuousWithinAt).mono fun x hx => hx.1)
        (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Icc] at ht ⊢
        exact ((hder t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        rw [((hder t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).deriv]
        have h1 := hdle t ⟨ht.1.le, ht.2.le⟩
        have h2 := Real.exp_pos (t / 2)
        have h3 := mul_le_mul_of_nonneg_left h1 h2.le
        nlinarith
    have h1 := hanti (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
    have h2 : φ 0 ≤ η ^ 2 := by
      have h3 : φ 0 ≤ nrm s (u 0) ^ 2 := by
        rw [hφ, nrm, Real.sq_sqrt (tsum_nonneg fun n => by have := nsq_nonneg n; positivity)]
        beta_reduce; simp_rw [wt_sq]
        exact (hu.mem 0 le_rfl).sum_le_tsum A fun n _ => by have := nsq_nonneg n; positivity
      exact h3.trans (pow_le_pow_left₀ (nrm_nonneg _ _) h0 2)
    simp only [zero_div, Real.exp_zero, one_mul] at h1
    have h3 : Real.exp (T / 2) * (φ T - 2 * η ^ 2) ≤ 0 := by nlinarith [sq_nonneg η]
    have h4 : φ T - 2 * η ^ 2 ≤ 0 := by
      by_contra hcon; push_neg at hcon
      exact absurd h3 (not_le.2 (mul_pos (Real.exp_pos _) hcon))
    rw [hφ] at h4; linarith
  rw [nrm, Real.sq_sqrt (tsum_nonneg fun n => by have := nsq_nonneg n; positivity)]
  refine (hu.mem T hT).tsum_le_of_sum_le fun A => ?_
  have := hA A
  simp_rw [wt_sq] at this; exact this

theorem nrm_tri {a b : (Fin d → ℤ) → ℂ} (ha : InHs s a) (hb : InHs s b) :
    |nrm s a - nrm s b| ≤ nrm s (a - b) := by
  rw [← co_toE ha, ← co_toE hb, nrm_co, nrm_co]
  have : co s (toE ha) - co s (toE hb) = co s (toE ha - toE hb) := by funext n; rw [co_sub]; rfl
  rw [this, nrm_co]; exact abs_norm_sub_norm_le _ _

theorem continuousOn_nrm {e : PDE} {u : ℝ → (Fin d → ℤ) → ℂ} (hu : IsSol e s u) :
    ContinuousOn (fun t => nrm s (u t)) (Ici 0) := fun t ht => by
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (hu.cont t ht)
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [Real.dist_eq]; exact nrm_tri (hu.mem τ hτ) (hu.mem t ht)

include hs hl in
/-- **A priori bound.** -/
theorem apriori {l : List (RatCode × List ℕ)} (hsy : ∀ n : Fin d → ℤ, symb (l, cubicTerm) n = lam n)
    {u : ℝ → (Fin d → ℤ) → ℂ} (hu : IsSol (l, cubicTerm) s u) {η : ℝ} (hη : 0 < η)
    (hη2 : 128 * (Cs d s ^ 2 * η ^ 2) ^ 2 ≤ 1) (h0 : nrm s (u 0) ≤ η) {T : ℝ} (hT : 0 ≤ T) :
    nrm s (u T) ≤ 2 * η := by
  have hc := continuousOn_nrm hu
  have hclosed : IsClosed ({t | nrm s (u t) ≤ 2 * η} ∩ Icc 0 T) := by
    have := (hc.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0)).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic (a := 2 * η))
    rwa [inter_comm] at this
  have hsub : Icc 0 T ⊆ {t | nrm s (u t) ≤ 2 * η} := by
    refine hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (by show nrm s (u 0) ≤ _; linarith) fun t ht hsub => ?_
    have h1 := bootstrap hs hl hsy hu hη hη2 h0 ht.1 fun τ hτ => hsub hτ
    have h2 : nrm s (u t) < 2 * η := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by nlinarith [sq_nonneg η, mul_pos hη hη])
    have h3 := ((hc t ht.1).eventually_lt_const h2).filter_mono
      (nhdsWithin_mono t (fun x (hx : t < x) => (ht.1.trans hx.le : (0 : ℝ) ≤ x)))
    filter_upwards [h3] with τ hτ using hτ.le
  exact hsub (right_mem_Icc.2 hT)

include hs hl in
/-- **Stability.** -/
theorem stable {l : List (RatCode × List ℕ)} (hsy : ∀ n : Fin d → ℤ, symb (l, cubicTerm) n = lam n) :
    OrbStable (d := d) (l, cubicTerm) s 0 := by
  intro ε hε
  have hC := Cs_nonneg (d := d) s
  obtain ⟨C, hCe⟩ : ∃ C, C = Cs d s := ⟨_, rfl⟩
  rw [← hCe] at hC
  -- `η ≤ ε/4`, `η ≤ 1/(4(C+1))`
  obtain ⟨η, hη⟩ : ∃ η, η = min (ε / 4) (1 / (8 * (C + 1))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have h1 : η ≤ ε / 4 := by rw [hη]; exact min_le_left _ _
  have h2 : η ≤ 1 / (8 * (C + 1)) := by rw [hη]; exact min_le_right _ _
  have h3 : C * η ≤ 1 / 8 := by
    have h4 : C * η ≤ C * (1 / (8 * (C + 1))) := mul_le_mul_of_nonneg_left h2 hC
    refine h4.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h4 : (C * η) ^ 2 ≤ 1 / 64 := by
    have h5 := pow_le_pow_left₀ (mul_nonneg hC hη0.le) h3 2
    norm_num at h5 ⊢; exact h5
  refine ⟨η, hη0, fun a ha ha2 => ?_⟩
  rw [orbDist_zero] at ha2
  refine ⟨exists_sol hs hl hsy (r := 2 * η) (by linarith) ?_ ha (by linarith), fun u hu hu0 t ht => ?_⟩
  · rw [← hCe]; nlinarith
  · rw [orbDist_zero]
    have h6 := apriori hs hl hsy hu hη0 (by
      rw [← hCe, ← mul_pow]
      have h7 := pow_le_pow_left₀ (sq_nonneg _) h4 2
      norm_num at h7 ⊢; linarith) (by rw [hu0]; exact ha2.le) ht
    linarith

end ReyesMath.GC41
