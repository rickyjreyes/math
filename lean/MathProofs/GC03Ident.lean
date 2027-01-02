import MathProofs.GC03Dist

/-!
# The renormalized identity

For a distributional solution with a homogeneous `H^σ` bound, `2p-1 ≤ σ`, and a test function `W`
that is constant along the flow of `i z' = γ|z|^{s-1}z`, the quantity `∫ W(t,x,u(t,x)) dx` changes by
at most `C T (δ + |β|)`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The rate of change of `∫ W(t,x,mo n f)` under the equation. -/
def Jn (W : ℝ × Rd × ℂ → ℝ) (p : ℕ) (δ β γ r s t : ℝ) (f : L2 d) (n : ℕ) : ℝ :=
  ∫ x, fderiv ℝ W (t, x, mo n f x) (1, 0, rhs p δ β γ r s f (toL2 (rx n x)))

theorem cont_cs_int {k : Rd → ℂ} (hk : Continuous k) {R : ℝ} (h0 : ∀ x : Rd, R ≤ ‖x‖ → k x = 0) :
    Integrable k := by
  refine hk.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Rd) R) fun x hx => h0 x ?_)
  rw [mem_closedBall_zero_iff] at hx; exact (not_le.1 hx).le

theorem cont_cs_int' {k : Rd → ℝ} (hk : Continuous k) {R : ℝ} (h0 : ∀ x : Rd, R ≤ ‖x‖ → k x = 0) :
    Integrable k := by
  refine hk.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Rd) R) fun x hx => h0 x ?_)
  rw [mem_closedBall_zero_iff] at hx; exact (not_le.1 hx).le

theorem Jn_eq [NeZero d] {W : ℝ × Rd × ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W)
    {p : ℕ} {σ M : ℝ} (hp : 2 * (p : ℝ) - 1 ≤ σ) (hσ : 2 * σ < d) {δ β γ r s : ℝ} (hr : 1 < r)
    (hrs : r < s) (t : ℝ) {f : L2 d} (hf : Hom σ M f)
    (hloc : ∀ R : ℝ, IntegrableOn (fun x => ‖f x‖ ^ s) (Metric.ball (0 : Rd) R)) (n : ℕ) :
    Jn W p δ β γ r s t f n = (-I * ((δ : ℂ) * ∫ x, conj (aW W (t, x, mo n f x)) *
        form p f (toL2 (rx n x)))).re +
      ((∫ x, fderiv ℝ W (t, x, mo n f x) (1, 0, 0)) +
        (-I * ∫ x, conj (aW W (t, x, mo n f x)) * mo n (fun y => Fnl β γ r s (f y)) x).re) := by
  obtain ⟨R, hR0, hR⟩ := W_radius hWc
  have hFloc : LocallyIntegrable (fun y => Fnl β γ r s (f y)) volume :=
    locInt_of_balls fun R => (Fnl_intOn hr hrs (hloc R)).1
  have hv := (mo_smooth n (locInt_L2 f)).continuous
  have hF := (mo_smooth n hFloc).continuous
  have hfo := continuous_form_rx n f (form_hom hp hσ hf (r0 n)).1
  have hDc : Continuous (fderiv ℝ W) := hW.continuous_fderiv (by simp)
  have hP : Continuous fun x : Rd => ((t, x, mo n f x) : ℝ × Rd × ℂ) :=
    continuous_const.prodMk (continuous_id.prodMk hv)
  have ha : Continuous fun x : Rd => conj (aW W (t, x, mo n f x)) :=
    Complex.continuous_conj.comp ((aW_smooth hW).continuous.comp hP)
  have ha0 : ∀ x : Rd, R ≤ ‖x‖ → conj (aW W (t, x, mo n f x)) = 0 := fun x hx => by
    simp [aW, (hR (t, x, mo n f x) hx).2]
  have i1 : Integrable fun x : Rd => conj (aW W (t, x, mo n f x)) * form p f (toL2 (rx n x)) :=
    cont_cs_int (ha.mul hfo) fun x hx => by rw [ha0 x hx, zero_mul]
  have i2 : Integrable fun x : Rd => conj (aW W (t, x, mo n f x)) * mo n (fun y => Fnl β γ r s (f y)) x :=
    cont_cs_int (ha.mul hF) fun x hx => by rw [ha0 x hx, zero_mul]
  have i3 : Integrable fun x : Rd => fderiv ℝ W (t, x, mo n f x) (1, 0, 0) :=
    cont_cs_int' ((hDc.comp hP).clm_apply continuous_const) fun x hx => by
      rw [(hR (t, x, mo n f x) hx).2]; rfl
  have i4 := (i1.const_mul (δ : ℂ)).const_mul (-I)
  have i5 := i2.const_mul (-I)
  have e : ∀ x : Rd, fderiv ℝ W (t, x, mo n f x) (1, 0, rhs p δ β γ r s f (toL2 (rx n x))) =
      (-I * ((δ : ℂ) * (conj (aW W (t, x, mo n f x)) * form p f (toL2 (rx n x))))).re +
      (fderiv ℝ W (t, x, mo n f x) (1, 0, 0) +
        (-I * (conj (aW W (t, x, mo n f x)) * mo n (fun y => Fnl β γ r s (f y)) x)).re) := by
    intro x
    have h2 : ((1 : ℝ), (0 : Rd), rhs p δ β γ r s f (toL2 (rx n x))) =
        ((1 : ℝ), (0 : Rd), (0 : ℂ)) + ((0 : ℝ), (0 : Rd), rhs p δ β γ r s f (toL2 (rx n x))) := by
      simp [Prod.mk_add_mk]
    rw [h2, map_add, ← aW_re, rhs_rx, add_left_comm, ← Complex.add_re]
    congr 2; ring
  have i6 : Integrable fun x : Rd => fderiv ℝ W (t, x, mo n f x) (1, 0, 0) +
      (-I * (conj (aW W (t, x, mo n f x)) * mo n (fun y => Fnl β γ r s (f y)) x)).re := i3.add i5.re
  have i7 : Integrable fun x : Rd =>
      (-I * ((δ : ℂ) * (conj (aW W (t, x, mo n f x)) * form p f (toL2 (rx n x))))).re := i4.re
  rw [Jn, integral_congr_ae (Eventually.of_forall e), integral_add i7 i6]
  have e4 : ∫ x : Rd, (-I * ((δ : ℂ) * (conj (aW W (t, x, mo n f x)) * form p f (toL2 (rx n x))))).re =
      (-I * ((δ : ℂ) * ∫ x, conj (aW W (t, x, mo n f x)) * form p f (toL2 (rx n x)))).re := by
    rw [← integral_const_mul, ← integral_const_mul]; exact integral_re i4
  have e5 : ∫ x : Rd, (-I * (conj (aW W (t, x, mo n f x)) * mo n (fun y => Fnl β γ r s (f y)) x)).re =
      (-I * ∫ x, conj (aW W (t, x, mo n f x)) * mo n (fun y => Fnl β γ r s (f y)) x).re := by
    rw [← integral_const_mul]; exact integral_re i5
  have e6 : ∫ x : Rd, (fderiv ℝ W (t, x, mo n f x) (1, 0, 0) +
      (-I * (conj (aW W (t, x, mo n f x)) * mo n (fun y => Fnl β γ r s (f y)) x)).re) =
      (∫ x : Rd, fderiv ℝ W (t, x, mo n f x) (1, 0, 0)) +
        ∫ x : Rd, (-I * (conj (aW W (t, x, mo n f x)) * mo n (fun y => Fnl β γ r s (f y)) x)).re :=
    integral_add i3 i5.re
  rw [← e5, ← e6, ← e4]

/-- Uniform bound and limit of the rate of change. -/
theorem Jn_bound [NeZero d] {W : ℝ × Rd × ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W)
    {p : ℕ} {σ M : ℝ} (hM : 0 ≤ M) (hp : 2 * (p : ℝ) - 1 ≤ σ) (h1σ : 1 ≤ σ) (hσ : 2 * σ < d)
    {γ r s : ℝ} (hr : 1 < r) (hrs : r < s) :
    ∃ C R C' : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ ∀ δ β t : ℝ, 0 ≤ δ → δ ≤ 1 → |β| ≤ 1 →
      (∀ x z, fderiv ℝ W (t, x, z) (1, 0, -I * Fnl 0 γ r s z) = 0) → ∀ f : L2 d, Hom σ M f →
      (∀ R : ℝ, IntegrableOn (fun x => ‖f x‖ ^ s) (Metric.ball (0 : Rd) R)) →
      (∀ n, |Jn W p δ β γ r s t f n| ≤ C' * (1 + ∫ x in Metric.ball (0 : Rd) R, ‖f x‖ ^ s)) ∧
      Tendsto (fun n => max (|Jn W p δ β γ r s t f n| - C * (δ + |β|)) 0) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, h1⟩ := dispersive hW hWc hM hp h1σ hσ
  obtain ⟨C₂, hC₂, h2⟩ := nonlinear_limit hW hWc (γ := γ) hr hrs
  obtain ⟨R, hR0, hR⟩ := W_radius hWc
  obtain ⟨K, hK0, hK1, hK2, -, -⟩ := W_const hW hWc r hr
  obtain ⟨V, hV⟩ : ∃ V, V = volume.real (Metric.ball (0 : Rd) R) := ⟨_, rfl⟩
  obtain ⟨V', hV'⟩ : ∃ V', V' = volume.real (Metric.ball (0 : Rd) (R + 1)) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ ENNReal.toReal_nonneg
  have hV0' : 0 ≤ V' := hV' ▸ ENNReal.toReal_nonneg
  refine ⟨C₁ + C₂, R + 1, C₁ + K * V + K * ((|γ| + 1) * (V' + 1)), by positivity, by positivity,
    fun δ β t hδ hδ1 hβ hODE f hf hloc => ?_⟩
  have hA : ∀ n, |(-I * ((δ : ℂ) * ∫ x, conj (aW W (t, x, mo n f x)) * form p f (toL2 (rx n x)))).re| ≤
      C₁ * δ := fun n => by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hδ, mul_comm]
    exact mul_le_mul_of_nonneg_right (h1 t f hf n) hδ
  have hJ := Jn_eq hW hWc hp hσ (δ := δ) (β := β) (γ := γ) hr hrs t hf hloc
  constructor
  · intro n
    have hN0 : 0 ≤ ∫ x in Metric.ball (0 : Rd) (R + 1), ‖f x‖ ^ s :=
      integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
    obtain ⟨j1, j2⟩ := Fnl_intOn (β := β) (γ := γ) hr hrs (hloc (R + 1))
    rw [← hV'] at j2
    have b1 : |∫ x, fderiv ℝ W (t, x, mo n f x) (1, 0, 0)| ≤ K * V := by
      have hi : Integrable ((Metric.ball (0 : Rd) R).indicator fun _ => K) :=
        locInt_indicator (integrableOn_const measure_ball_lt_top.ne)
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
      · by_cases hx : x ∈ Metric.ball (0 : Rd) R
        · rw [indicator_of_mem hx]
          refine ((fderiv ℝ W _).le_opNorm _).trans ?_
          have : ‖((1 : ℝ), (0 : Rd), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
          rw [this, mul_one]; exact hK2 _
        · rw [indicator_of_notMem hx, (hR (t, x, mo n f x) (by
            rw [mem_ball_zero_iff] at hx; exact not_lt.1 hx)).2]; simp
      · rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, ← hV, mul_comm]
    have b2 : |(-I * ∫ x, conj (aW W (t, x, mo n f x)) * mo n (fun y => Fnl β γ r s (f y)) x).re| ≤
        K * ((|γ| + |β|) * (V' + ∫ x in Metric.ball (0 : Rd) (R + 1), ‖f x‖ ^ s)) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      obtain ⟨k, hk⟩ : ∃ k : Rd → ℝ, k = (Metric.ball (0 : Rd) (R + 1)).indicator
        fun x => ‖Fnl β γ r s (f x)‖ := ⟨_, rfl⟩
      have hki : Integrable k := hk ▸ locInt_indicator j1.norm
      have hk0 : ∀ x, 0 ≤ k x := fun x => hk ▸ indicator_nonneg (fun _ _ => norm_nonneg _) x
      obtain ⟨m1, m2⟩ := mo_integrable n hki
      refine (norm_integral_le_of_norm_le (m1.const_mul K) (Eventually.of_forall fun x => ?_)).trans ?_
      · rw [norm_mul, RCLike.norm_conj]
        by_cases hx : x ∈ Metric.ball (0 : Rd) R
        · refine mul_le_mul (hK1 _) ?_ (norm_nonneg _) hK0
          refine (norm_mo_le n _ x).trans (le_of_eq (mo_congr_ball n (fun y hy => ?_) hx))
          rw [hk, indicator_of_mem hy]
        · have : aW W (t, x, mo n f x) = 0 := by
            simp [aW, (hR (t, x, mo n f x) (by rw [mem_ball_zero_iff] at hx; exact not_lt.1 hx)).2]
          rw [this, norm_zero, zero_mul]
          exact mul_nonneg hK0 (integral_nonneg fun y => mul_nonneg (rn_nonneg n _) (hk0 y))
      · rw [integral_const_mul, m2, hk, integral_indicator measurableSet_ball]
        exact mul_le_mul_of_nonneg_left j2 hK0
    rw [hJ n]
    obtain ⟨N, hN⟩ : ∃ N, N = ∫ x in Metric.ball (0 : Rd) (R + 1), ‖f x‖ ^ s := ⟨_, rfl⟩
    rw [← hN] at b2 hN0 ⊢
    have a0 := abs_nonneg γ
    have b3 : K * ((|γ| + |β|) * (V' + N)) ≤ K * ((|γ| + 1) * ((V' + 1) * (1 + N))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) ?_ (by positivity) (by positivity)) hK0
      nlinarith
    have b4 : C₁ * δ ≤ C₁ := mul_le_of_le_one_right hC₁ hδ1
    refine (abs_add_le _ _).trans ?_
    have b5 := abs_add_le (∫ x, fderiv ℝ W (t, x, mo n f x) (1, 0, 0))
      (-I * ∫ x, conj (aW W (t, x, mo n f x)) * mo n (fun y => Fnl β γ r s (f y)) x).re
    have b6 := hA n
    have b7 : 0 ≤ C₁ * N := by positivity
    have b8 : 0 ≤ K * V * N := by positivity
    nlinarith
  · obtain ⟨ℓ, hℓ, hlim⟩ := h2 β t hODE f hloc
    have h3 : Tendsto (fun n => max (|(∫ x, fderiv ℝ W (t, x, mo n f x) (1, 0, 0)) +
        (-I * ∫ x, conj (aW W (t, x, mo n f x)) * mo n (fun y => Fnl β γ r s (f y)) x).re| - |ℓ|) 0)
        atTop (𝓝 0) := by
      have := (hlim.abs.sub_const |ℓ|).max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using this
    refine squeeze_zero (fun n => le_max_right _ _) (fun n => ?_) h3
    refine max_le_max ?_ le_rfl
    rw [hJ n]
    have b1 := abs_add_le (-I * ((δ : ℂ) * ∫ x, conj (aW W (t, x, mo n f x)) *
      form p f (toL2 (rx n x)))).re ((∫ x, fderiv ℝ W (t, x, mo n f x) (1, 0, 0)) +
        (-I * ∫ x, conj (aW W (t, x, mo n f x)) * mo n (fun y => Fnl β γ r s (f y)) x).re)
    have b2 := hA n
    have b3 : 0 ≤ C₂ * δ := by positivity
    have b4 : 0 ≤ C₁ * |β| := by positivity
    nlinarith

end ReyesMath.GC03
