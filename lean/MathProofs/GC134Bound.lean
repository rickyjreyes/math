import MathProofs.GC134Local
import MathProofs.GC18StrongShell

/-!
# GC134: bounds for minimizers that do not depend on the mass

* `local_bound`: `∫_{B(y,6)} (|ΔU|² + |U|²) ≤ C(k)` for every minimizer `U` of every mass and every `y`;
* `sup_bound`: `‖U‖_∞² ≤ C(k)`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC134
open Sobolev Sobolev.H2 StrictBinding GC47 GC18 GC37 GC16EulerLagrange GC06SpectralMerging

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {k : ℝ}

/-- `ΔU + k²U`. -/
def LU (k : ℝ) (U : H2 2) : L2 2 := U.lap + ((k ^ 2 : ℝ) : ℂ) • U.val

theorem T_eq_LU (k : ℝ) (U : H2 2) : T k U = ‖LU k U‖ ^ 2 := rfl

theorem quartic_le {U : H2 2} (hU : IsMinimizer 1 1 k U) : Q U ≤ 3 / 2 * M U ∧ S U ≤ 9 / 4 * M U ∧ T k U ≤ M U := by
  have h1 := T_add_P_le hU
  have h2 := P_eq U
  have h3 := P_nonneg U
  have h4 := T_nonneg k U
  have h5 := sextic_quartic_mass_nonneg (β := 4) (γ := 1) one_pos U
  have hM := hU.1
  norm_num at h5
  refine ⟨by linarith, by linarith, by linarith⟩

theorem abs_multiplier_le {U : H2 2} (hU : IsMinimizer 1 1 k U) : |multiplier 1 1 k U| ≤ 4 := by
  obtain ⟨h1, h2, h3⟩ := quartic_le hU
  have hM := hU.1
  have h4 := T_nonneg k U
  have h5 := Q_nonneg U
  have h6 := S_nonneg U
  unfold multiplier
  rw [abs_div, abs_of_pos hM, div_le_iff₀ hM, abs_le]
  constructor <;> linarith

theorem re_inner_Fnl_mul (g : TestFun 2) (U : H2 2) :
    (inner ℂ (vl (Fnl 1 1 (toSp U))) (g.mul U.val) : ℂ).re = ∫ x, g.f x * (‖U.val x‖ ^ 6 - ‖U.val x‖ ^ 4) := by
  rw [L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [vl_Fnl_ae 1 1 (toSp U), g.coeFn_mul U.val] with x h1 h2
  have hv : vl (toSp U) x = U.val x := rfl
  simp only [RCLike.inner_apply, RCLike.re_to_complex]
  rw [h1, h2, fnl_eq, hv, map_mul, Complex.conj_ofReal]
  rw [show (g.f x : ℂ) * U.val x * (((-1 * ‖U.val x‖ ^ 2 + 1 * ‖U.val x‖ ^ 4 : ℝ) : ℂ) * (starRingEnd ℂ) (U.val x)) =
    ((g.f x * (-1 * ‖U.val x‖ ^ 2 + 1 * ‖U.val x‖ ^ 4) : ℝ) : ℂ) * (U.val x * (starRingEnd ℂ) (U.val x)) by
      push_cast; ring,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem re_inner_mul_self (g : TestFun 2) (v : L2 2) : (inner ℂ v (g.mul v) : ℂ).re = ∫ x, g.f x * ‖v x‖ ^ 2 := by
  rw [L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [g.coeFn_mul v] with x h1
  simp only [RCLike.inner_apply, RCLike.re_to_complex]
  rw [h1, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Inner products against a localized function only see the support of the localization. -/
theorem abs_inner_mul_le (g : TestFun 2) {c R : ℝ} (hc : ∀ x, |g.f x| ≤ c) (hR : ∀ x, R < ‖x‖ → g.f x = 0) (v w : L2 2) :
    |(inner ℂ v (g.mul w) : ℂ).re| ≤ c / 2 * (BI R v + BI R w) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [L2.inner_def]
  have hi : Integrable fun x => c / 2 * (Metric.closedBall (0 : R2) R).indicator (fun x => ‖v x‖ ^ 2 + ‖w x‖ ^ 2) x :=
    (((int_sq v).add (int_sq w)).indicator Metric.isClosed_closedBall.measurableSet).const_mul _
  refine (norm_integral_le_of_norm_le hi ?_).trans (le_of_eq ?_)
  · filter_upwards [g.coeFn_mul w] with x h1
    rw [h1]
    by_cases hx : x ∈ Metric.closedBall (0 : R2) R
    · rw [indicator_of_mem hx]
      refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 := hc x
      have h3 : ‖v x‖ * (|g.f x| * ‖w x‖) ≤ c * (‖v x‖ * ‖w x‖) := by
        calc ‖v x‖ * (|g.f x| * ‖w x‖) = |g.f x| * (‖v x‖ * ‖w x‖) := by ring
          _ ≤ _ := by gcongr
      have h4 : c * (‖v x‖ * ‖w x‖) ≤ c * ((‖v x‖ ^ 2 + ‖w x‖ ^ 2) / 2) := by
        gcongr; nlinarith [sq_nonneg (‖v x‖ - ‖w x‖)]
      linarith
    · rw [indicator_of_notMem hx]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      rw [hR x hx]; simp
  · rw [integral_const_mul, integral_indicator Metric.isClosed_closedBall.measurableSet,
      integral_add (int_sq v).integrableOn (int_sq w).integrableOn, BI, BI]

/-- The commutator `L(gU) - g LU`. -/
def comm (g : TestFun 2) (U : H2 2) : L2 2 :=
  ∑ i, ((2 : ℂ) • (g.pd i).mul (U.grad i) + ((g.pd i).pd i).mul U.val)

theorem Asp_mulH (g : TestFun 2) (U : H2 2) : Asp k (toSp (g.mulH U)) = g.mul (LU k U) + comm g U := by
  have h : Asp k (toSp (g.mulH U)) = (g.mulH U).lap + ((k ^ 2 : ℝ) : ℂ) • (g.mulH U).val := rfl
  rw [h, mulH_lap, mulH_val, LU, map_add, map_smul, comm]
  abel

/-- **The Euler–Lagrange equation tested with `gU`.** -/
theorem EL_cut {U : H2 2} (hU : IsMinimizer 1 1 k U) (g : TestFun 2) :
    (∫ x, g.f x * ‖LU k U x‖ ^ 2) + (inner ℂ (LU k U) (comm g U) : ℂ).re +
      ∫ x, g.f x * (‖U.val x‖ ^ 6 - ‖U.val x‖ ^ 4) = multiplier 1 1 k U * ∫ x, g.f x * ‖U.val x‖ ^ 2 := by
  have h := congrArg Complex.re (euler_lagrange (β := 1) (γ := 1) (k := k) one_pos U hU.1 hU.2 (toSp (g.mulH U)))
  have e1 : Asp k (toSp U) = LU k U := rfl
  have e2 : vl (toSp (g.mulH U)) = g.mul U.val := rfl
  have e3 : vl (toSp U) = U.val := rfl
  rw [Asp_mulH, e1, e2, e3, Complex.add_re, inner_add_right, Complex.add_re, re_inner_mul_self, re_inner_Fnl_mul,
    Complex.re_ofReal_mul, re_inner_mul_self] at h
  exact h

theorem abs_comm_le (g : TestFun 2) {c R : ℝ} (h1 : ∀ i x, |(g.pd i).f x| ≤ c) (h2 : ∀ i x, |((g.pd i).pd i).f x| ≤ c)
    (hR : ∀ x, R < ‖x‖ → g.f x = 0) (U : H2 2) (v : L2 2) :
    |(inner ℂ v (comm g U) : ℂ).re| ≤ c * (3 * BI R v + BI R (U.grad 0) + BI R (U.grad 1) + BI R U.val) := by
  have e : (inner ℂ v (comm g U) : ℂ).re = 2 * (inner ℂ v ((g.pd 0).mul (U.grad 0)) : ℂ).re +
      (inner ℂ v (((g.pd 0).pd 0).mul U.val) : ℂ).re + (2 * (inner ℂ v ((g.pd 1).mul (U.grad 1)) : ℂ).re +
      (inner ℂ v (((g.pd 1).pd 1).mul U.val) : ℂ).re) := by
    rw [comm, Fin.sum_univ_two, inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    simp
  have a0 := abs_le.1 (abs_inner_mul_le (g.pd 0) (h1 0) (pd_eq_zero hR 0) v (U.grad 0))
  have a1 := abs_le.1 (abs_inner_mul_le (g.pd 1) (h1 1) (pd_eq_zero hR 1) v (U.grad 1))
  have b0 := abs_le.1 (abs_inner_mul_le _ (h2 0) (pd_eq_zero (pd_eq_zero hR 0) 0) v U.val)
  have b1 := abs_le.1 (abs_inner_mul_le _ (h2 1) (pd_eq_zero (pd_eq_zero hR 1) 1) v U.val)
  rw [e, abs_le]
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, b0.1, b0.2, b1.1, b1.2]

/-- `∫_{|x| ≤ R} (|ΔU|² + |U|²)`. -/
def F (R : ℝ) (U : H2 2) : ℝ := BI R U.lap + BI R U.val

theorem F_nonneg (R : ℝ) (U : H2 2) : 0 ≤ F R U := add_nonneg (BI_nonneg _ _) (BI_nonneg _ _)

theorem F_mono {R R' : ℝ} (h : R ≤ R') (U : H2 2) : F R U ≤ F R' U := add_le_add (BI_mono h _) (BI_mono h _)

theorem BI_add_smul_le (R : ℝ) (c : ℂ) (v w : L2 2) : BI R (v + c • w) ≤ 2 * BI R v + 2 * ‖c‖ ^ 2 * BI R w := by
  unfold BI
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((int_sq v).integrableOn.const_mul _) ((int_sq w).integrableOn.const_mul _)]
  refine integral_mono_ae (int_sq _).integrableOn
    (((int_sq v).integrableOn.const_mul _).add ((int_sq w).integrableOn.const_mul _)) ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_add v (c • w)), ae_restrict_of_ae (Lp.coeFn_smul c w)] with x h1 h2
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  have h3 := norm_add_le (v x) (c * w x)
  rw [norm_mul] at h3
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [sq_nonneg (‖v x‖ - ‖c‖ * ‖w x‖)]

theorem BI_LU_le (k R : ℝ) (U : H2 2) : BI R (LU k U) ≤ (2 + 2 * k ^ 4) * F R U := by
  have h := BI_add_smul_le R (((k ^ 2 : ℝ) : ℂ)) U.lap U.val
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)] at h
  have h1 := BI_nonneg R U.lap
  have h2 := BI_nonneg R U.val
  have h3 : 0 ≤ k ^ 4 * BI R U.lap := by positivity
  unfold F LU
  nlinarith

theorem F_le_LU (k R : ℝ) (U : H2 2) : F R U ≤ 2 * BI R (LU k U) + (2 * k ^ 4 + 1) * BI R U.val := by
  have h := BI_add_smul_le R (-((k ^ 2 : ℝ) : ℂ)) (LU k U) U.val
  have e : LU k U + (-((k ^ 2 : ℝ) : ℂ)) • U.val = U.lap := by rw [LU, neg_smul, add_neg_cancel_right]
  rw [e, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)] at h
  unfold F
  nlinarith

/-- The gradient on a ball. -/
theorem grad_ball : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : H2 2) (i : Fin 2),
    BI (n + 1) (U.grad i) ≤ C * F (2 * (n + 2)) U := by
  obtain ⟨C, hC, h⟩ := grad_cut
  refine ⟨C, hC, fun n U i => ?_⟩
  have h1 := h (n + 1) U
  have e : (((n + 1 : ℕ) : ℝ) + 1) = n + 2 := by push_cast; ring
  rw [e] at h1
  refine le_trans ?_ (h1.trans (le_of_eq (by rw [F])))
  obtain ⟨V, hV⟩ : ∃ V, V = (chi (n + 1)).mulH U := ⟨_, rfl⟩
  have h2 : BI (n + 1) (U.grad i) ≤ ‖V.grad i‖ ^ 2 := by
    rw [normSq_eq_integral, BI, ← integral_indicator Metric.isClosed_closedBall.measurableSet]
    refine integral_mono_ae ((int_sq _).indicator Metric.isClosed_closedBall.measurableSet) (int_sq _) ?_
    rw [hV, mulH_grad]
    filter_upwards [(chi (n + 1)).coeFn_mul (U.grad i), ((chi (n + 1)).pd i).coeFn_mul U.val,
      Lp.coeFn_add ((chi (n + 1)).mul (U.grad i)) (((chi (n + 1)).pd i).mul U.val)] with x h3 h4 h5
    by_cases hx : x ∈ Metric.closedBall (0 : R2) (n + 1)
    · rw [indicator_of_mem hx, h5, Pi.add_apply, h3, h4]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have g1 : (chi (n + 1)).f x = 1 := chi_eq_one (by rw [e]; linarith)
      have g2 : ((chi (n + 1)).pd i).f x = 0 := by
        have h : (chi (n + 1) : TestFun 2).f =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (by linarith : ‖x‖ < n + 2)] with y hy
          exact chi_eq_one (by rw [e]; exact le_of_lt hy)
        show fderiv ℝ (chi (n + 1) : TestFun 2).f x (ev i) = 0
        rw [h.fderiv_eq]; simp
      rw [g1, g2]; simp
    · rw [indicator_of_notMem hx]; positivity
  rw [← hV, K, Fin.sum_univ_two]
  fin_cases i
  · exact h2.trans (by simpa using sq_nonneg ‖V.grad 1‖)
  · exact h2.trans (by simpa using sq_nonneg ‖V.grad 0‖)

theorem cubic_lower {q s : ℝ} (hq : 2 ≤ q) (hs : 0 ≤ s) : q * s ≤ s ^ 3 / 2 + q ^ 2 := by
  rcases le_total (2 * q) (s ^ 2) with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hs, sq_nonneg q]
  · have : s ≤ q := by nlinarith
    have h3 : 0 ≤ s ^ 3 := by positivity
    nlinarith

theorem nonlin_lower {A w s : ℝ} (hA : 0 ≤ A) (hw : |w| ≤ 4) (hs : 0 ≤ s) :
    A * s ≤ s ^ 3 - s ^ 2 - w * s + (A + 5) ^ 2 := by
  have h1 := cubic_lower (q := A + 5) (by linarith) hs
  have h2 := (abs_le.1 hw).2
  nlinarith [mul_nonneg hs (sq_nonneg (s - 1)), mul_le_mul_of_nonneg_right h2 hs]

theorem integrable_chi (n : ℕ) : Integrable (chi n : TestFun 2).f :=
  (chi n).smooth.continuous.integrable_of_hasCompactSupport (chi n).supp

theorem integral_chi_le (n : ℕ) : ∫ x, (chi n : TestFun 2).f x ≤ 16 * ((n : ℝ) + 1) ^ 2 := by
  have h1 : ∫ x, (chi n : TestFun 2).f x ≤ ∫ x, (Metric.closedBall (0 : R2) (2 * (n + 1))).indicator (fun _ => (1 : ℝ)) x := by
    refine integral_mono (integrable_chi n) ?_ fun x => ?_
    · exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator Metric.isClosed_closedBall.measurableSet
    · by_cases hx : x ∈ Metric.closedBall (0 : R2) (2 * (n + 1))
      · rw [indicator_of_mem hx]; exact chi_le_one n x
      · rw [indicator_of_notMem hx]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact (chi_zero n x hx).le
  refine h1.trans ?_
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    EuclideanSpace.volume_closedBall_fin_two]
  have hp : (0 : ℝ) ≤ 2 * (n + 1) := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hp]
  rw [ENNReal.toReal_ofReal Real.pi_pos.le]
  nlinarith [Real.pi_lt_four, sq_nonneg ((n : ℝ) + 1)]

theorem integrable_cut (n : ℕ) {f : R2 → ℝ} (hf : Integrable f) : Integrable fun x => (chi n : TestFun 2).f x * f x :=
  hf.bdd_mul (chi n).smooth.continuous.aestronglyMeasurable ⟨1, fun x => by rw [Real.norm_eq_abs]; exact abs_chi_le n x⟩

theorem BI_le_cut (n : ℕ) (v : L2 2) : BI (n + 1) v ≤ ∫ x, (chi n : TestFun 2).f x * ‖v x‖ ^ 2 := by
  rw [BI, ← integral_indicator Metric.isClosed_closedBall.measurableSet]
  refine integral_mono ((int_sq _).indicator Metric.isClosed_closedBall.measurableSet) (integrable_cut n (int_sq v)) fun x => ?_
  by_cases hx : x ∈ Metric.closedBall (0 : R2) (n + 1)
  · rw [indicator_of_mem hx]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    simp [chi_eq_one hx]
  · rw [indicator_of_notMem hx]; exact mul_nonneg (chi_nonneg n x) (sq_nonneg _)

/-- One step of the local estimate: from the scale `n + 1` to the scale `6(n + 1)`. -/
theorem step (k : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (U : H2 2), IsMinimizer 1 1 k U →
    F (n + 1) U ≤ C * ((n : ℝ) + 1) ^ 2 + C / (n + 1) * F (6 * (n + 1)) U := by
  obtain ⟨C₁, hC₁, hb⟩ := chi_bounds
  obtain ⟨C₂, hC₂, hg⟩ := grad_ball
  refine ⟨32 * (2 * k ^ 4 + 6) ^ 2 + 2 * C₁ * (3 * (2 + 2 * k ^ 4) + 2 * C₂ + 1), by positivity, fun n U hU => ?_⟩
  have hp : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = F (6 * (n + 1)) U := ⟨_, rfl⟩
  have hΦ0 : 0 ≤ Φ := hΦ ▸ F_nonneg _ _
  have h1 := EL_cut hU (chi n)
  have h2 := (abs_le.1 (abs_comm_le (chi n) (fun i => (hb n i).1) (fun i => (hb n i).2) (chi_zero n) U (LU k U))).1
  have h3 := BI_le_cut n (LU k U)
  have h4 := BI_le_cut n U.val
  have h5 := integral_chi_le n
  obtain ⟨w, hw⟩ : ∃ w, w = multiplier 1 1 k U := ⟨_, rfl⟩
  have hw4 : |w| ≤ 4 := by rw [hw]; exact abs_multiplier_le hU
  rw [← hw] at h1
  have i2 := integrable_cut n (integrable_sq_val U)
  have i64 : Integrable fun x => (chi n : TestFun 2).f x * (‖U.val x‖ ^ 6 - ‖U.val x‖ ^ 4) :=
    integrable_cut n ((integrable_S U).sub (integrable_Q U))
  have h6 : (2 * k ^ 4 + 1) * ∫ x, (chi n : TestFun 2).f x * ‖U.val x‖ ^ 2 ≤
      (∫ x, (chi n : TestFun 2).f x * (‖U.val x‖ ^ 6 - ‖U.val x‖ ^ 4)) -
        w * (∫ x, (chi n : TestFun 2).f x * ‖U.val x‖ ^ 2) + (2 * k ^ 4 + 1 + 5) ^ 2 * ∫ x, (chi n : TestFun 2).f x := by
    have j1 : Integrable fun x => w * ((chi n : TestFun 2).f x * ‖U.val x‖ ^ 2) := i2.const_mul _
    have j2 : Integrable fun x => (chi n : TestFun 2).f x * (‖U.val x‖ ^ 6 - ‖U.val x‖ ^ 4) -
        w * ((chi n : TestFun 2).f x * ‖U.val x‖ ^ 2) := i64.sub j1
    have j3 : Integrable fun x => (2 * k ^ 4 + 1 + 5) ^ 2 * (chi n : TestFun 2).f x := (integrable_chi n).const_mul _
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub i64 j1, ← integral_add j2 j3]
    refine integral_mono (i2.const_mul _) (j2.add j3) fun x => ?_
    have h := mul_le_mul_of_nonneg_left (nonlin_lower (A := 2 * k ^ 4 + 1) (w := w) (s := ‖U.val x‖ ^ 2) (by positivity) hw4
      (sq_nonneg _)) (chi_nonneg n x)
    simp only [Pi.add_apply]
    nlinarith
  have R1 : 2 * ((n : ℝ) + 1) ≤ 6 * (n + 1) := by linarith
  have c1 : BI (2 * (n + 1)) (LU k U) ≤ (2 + 2 * k ^ 4) * Φ :=
    (BI_LU_le k _ U).trans (mul_le_mul_of_nonneg_left (hΦ ▸ F_mono R1 U) (by positivity))
  have c2 : ∀ i, BI (2 * (n + 1)) (U.grad i) ≤ C₂ * Φ := fun i => by
    have h := hg (2 * n + 1) U i
    have e1 : (((2 * n + 1 : ℕ) : ℝ) + 1) = 2 * (n + 1) := by push_cast; ring
    have e2 : 2 * (((2 * n + 1 : ℕ) : ℝ) + 2) ≤ 6 * (n + 1) := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [e1] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hΦ ▸ F_mono e2 U) hC₂.le)
  have c3 : BI (2 * (n + 1)) U.val ≤ Φ := by
    have := hΦ ▸ F_mono R1 U
    have := BI_nonneg (2 * (n + 1)) U.lap
    unfold F at *; linarith
  have c4 : C₁ / (n + 1) * (3 * BI (2 * (n + 1)) (LU k U) + BI (2 * (n + 1)) (U.grad 0) + BI (2 * (n + 1)) (U.grad 1) +
      BI (2 * (n + 1)) U.val) ≤ C₁ / (n + 1) * ((3 * (2 + 2 * k ^ 4) + 2 * C₂ + 1) * Φ) := by
    gcongr
    linarith [c2 0, c2 1]
  have h7 := F_le_LU k (n + 1) U
  have h8 : (2 * k ^ 4 + 1) * BI (n + 1) U.val ≤ (2 * k ^ 4 + 1) * ∫ x, (chi n : TestFun 2).f x * ‖U.val x‖ ^ 2 := by gcongr
  have h9 : (2 * k ^ 4 + 1 + 5) ^ 2 * ∫ x, (chi n : TestFun 2).f x ≤ (2 * k ^ 4 + 6) ^ 2 * (16 * ((n : ℝ) + 1) ^ 2) := by
    rw [show 2 * k ^ 4 + 1 + 5 = 2 * k ^ 4 + 6 by ring]; gcongr
  have h10 : 0 ≤ (2 * k ^ 4 + 1) * ∫ x, (chi n : TestFun 2).f x * ‖U.val x‖ ^ 2 :=
    mul_nonneg (by positivity) (integral_nonneg fun x => mul_nonneg (chi_nonneg n x) (sq_nonneg _))
  rw [← hΦ]
  have h11 : F (n + 1) U ≤ 2 * ((2 * k ^ 4 + 6) ^ 2 * (16 * ((n : ℝ) + 1) ^ 2)) +
      2 * (C₁ / (n + 1) * ((3 * (2 + 2 * k ^ 4) + 2 * C₂ + 1) * Φ)) := by linarith
  refine h11.trans ?_
  have h12 : 0 ≤ 2 * C₁ * (3 * (2 + 2 * k ^ 4) + 2 * C₂ + 1) * ((n : ℝ) + 1) ^ 2 := by positivity
  have h13 : 0 ≤ 32 * (2 * k ^ 4 + 6) ^ 2 / (n + 1) * Φ := by positivity
  have e : 2 * (C₁ / (n + 1) * ((3 * (2 + 2 * k ^ 4) + 2 * C₂ + 1) * Φ)) + 32 * (2 * k ^ 4 + 6) ^ 2 / (n + 1) * Φ =
      (32 * (2 * k ^ 4 + 6) ^ 2 + 2 * C₁ * (3 * (2 + 2 * k ^ 4) + 2 * C₂ + 1)) / (n + 1) * Φ := by
    field_simp; ring
  rw [← e]
  linarith

end ReyesMath.GC134
