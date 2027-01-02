import MathProofs.GC03Test

/-!
# The stage theorem

For large `T` and small `δ`, `β` no distributional solution starting close to `1 + x₀/8` on the ball of
radius two keeps a homogeneous `H^σ` bound `M` on `[0,T]`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The constant `2^{|s-2|}`. -/
def ℓs (s : ℝ) : ℝ := (2 : ℝ) ^ |s - 2|

theorem ℓs_ge (s : ℝ) : 1 ≤ ℓs s := Real.one_le_rpow one_le_two (abs_nonneg _)

theorem phase_lip {s : ℝ} (hs : 1 < s) {a b : ℝ} (ha : a ∈ Icc (1 / 2 : ℝ) 2) (hb : b ∈ Icc (1 / 2 : ℝ) 2) :
    |b ^ (s - 1) - a ^ (s - 1)| ≤ (s - 1) * ℓs s * |b - a| := by
  rcases le_total a b with h | h
  · obtain ⟨h1, h2⟩ := rpow_bilip hs ha.1 h hb.2
    have h0 : 0 ≤ (s - 1) * (2 : ℝ) ^ (-|s - 2|) * (b - a) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
    rw [abs_of_nonneg (h0.trans h1), abs_of_nonneg (by linarith : 0 ≤ b - a)]; exact h2
  · obtain ⟨h1, h2⟩ := rpow_bilip hs hb.1 h ha.2
    have h0 : 0 ≤ (s - 1) * (2 : ℝ) ^ (-|s - 2|) * (a - b) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
    rw [abs_sub_comm, abs_sub_comm b a, abs_of_nonneg (h0.trans h1),
      abs_of_nonneg (by linarith : 0 ≤ a - b)]; exact h2

/-- At a point where the flow factor is positive, the solution is close to the explicit one. -/
theorem close_point [NeZero d] {γ s : ℝ} (hs : 1 < s) {θ : ContDiffBump (0 : ℂ)} (hθ : θ.rOut ≤ 1 / 16)
    {T t : ℝ} (ht : t ∈ Icc 0 T) {x : Rd} (hx : ‖x‖ ≤ 1) {z : ℂ} (h : gg γ s θ t x z ≠ 0) :
    ‖z - Complex.exp ((-(γ * t * aff x ^ (s - 1)) : ℝ) * I) * (aff x : ℂ)‖ ≤
      θ.rOut * (1 + 2 * (|γ| * T * ((s - 1) * ℓs s))) := by
  obtain ⟨a1, a2, a3, a4⟩ := gg_pos hθ (by linarith) h
  obtain ⟨b1, b2⟩ := aff_mem (by linarith : ‖x‖ ≤ 2)
  rw [mm_eq a2] at a1
  have hL := ℓs_ge s
  obtain ⟨E, hE⟩ : ∃ E, E = Complex.exp ((γ * t * ‖z‖ ^ (s - 1) : ℝ) * I) := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = Complex.exp ((-(γ * t * ‖z‖ ^ (s - 1)) : ℝ) * I) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Complex.exp ((-(γ * t * aff x ^ (s - 1)) : ℝ) * I) := ⟨_, rfl⟩
  rw [← hE] at a1
  rw [← hF]
  have h1 : E' * E = 1 := by
    rw [hE, hE', ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  have n1 : ‖E'‖ = 1 := by rw [hE', Complex.norm_exp_ofReal_mul_I]
  have n2 : ‖F‖ = 1 := by rw [hF, Complex.norm_exp_ofReal_mul_I]
  have e1 : z - F * (aff x : ℂ) = E' * (E * z - (aff x : ℂ)) + (E' - F) * (aff x : ℂ) := by
    linear_combination (-z) * h1
  have h2 : ‖E' - F‖ ≤ |γ| * T * ((s - 1) * ℓs s) * θ.rOut := by
    have e2 : E' - F = F * (Complex.exp (((γ * t * (aff x ^ (s - 1) - ‖z‖ ^ (s - 1)) : ℝ) : ℂ) * I) - 1) := by
      rw [mul_sub, mul_one, hE', hF, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [e2, norm_mul, n2, one_mul]
    refine (norm_cexp_sub_one_le _).trans ?_
    have h3 := phase_lip hs ⟨a2, a4⟩ (⟨by linarith, by linarith⟩ : aff x ∈ Icc (1 / 2 : ℝ) 2)
    rw [abs_mul, abs_mul, abs_of_nonneg ht.1]
    have h4 : |aff x - ‖z‖| ≤ θ.rOut := by rw [abs_sub_comm]; exact a3
    have h5 : 0 ≤ (s - 1) * ℓs s := mul_nonneg (by linarith) (by linarith)
    calc |γ| * t * |aff x ^ (s - 1) - ‖z‖ ^ (s - 1)| ≤ |γ| * T * ((s - 1) * ℓs s * θ.rOut) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg γ))
            (h3.trans (mul_le_mul_of_nonneg_left h4 h5)) (abs_nonneg _)
            (mul_nonneg (abs_nonneg γ) (ht.1.trans ht.2))
      _ = _ := by ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, n1, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ aff x)]
  have h6 : ‖E' - F‖ * aff x ≤ ‖E' - F‖ * 2 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  nlinarith [a1.le]

/-- Lower bound of the difference of the explicit solution at two points. -/
theorem explicit_gap [NeZero d] {γ s : ℝ} (hs : 1 < s) {T t h : ℝ} (hT : 0 < T) (ht : t ∈ Icc (T / 2) T)
    (hh : 0 < h) (hh1 : h ≤ 1 / 2) (hhT : |γ| * T * ((s - 1) * ℓs s) * (h / 8) = 1) {x y : Rd}
    (hx : ‖x‖ ≤ 1 / 2) (hxy : aff y = aff x + h / 8) (hy : ‖y‖ ≤ 1) :
    1 / (8 * ℓs s ^ 2) - h / 8 ≤
      ‖Complex.exp ((-(γ * t * aff y ^ (s - 1)) : ℝ) * I) * (aff y : ℂ) -
        Complex.exp ((-(γ * t * aff x ^ (s - 1)) : ℝ) * I) * (aff x : ℂ)‖ := by
  obtain ⟨b1, b2⟩ := aff_mem (by linarith : ‖x‖ ≤ 2)
  obtain ⟨c1, c2⟩ := aff_mem (by linarith : ‖y‖ ≤ 2)
  have hL := ℓs_ge s
  have hL0 : 0 < ℓs s := by linarith
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = -(γ * t * (aff y ^ (s - 1) - aff x ^ (s - 1))) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Complex.exp ((-(γ * t * aff x ^ (s - 1)) : ℝ) * I) := ⟨_, rfl⟩
  have n2 : ‖F‖ = 1 := by rw [hF, Complex.norm_exp_ofReal_mul_I]
  have e1 : Complex.exp ((-(γ * t * aff y ^ (s - 1)) : ℝ) * I) = F * Complex.exp ((ψ : ℂ) * I) := by
    rw [hF, hψ, ← Complex.exp_add]; congr 1; push_cast; ring
  obtain ⟨m1, m2⟩ := rpow_bilip hs (by linarith : 1 / 2 ≤ aff x) (by rw [hxy]; linarith : aff x ≤ aff y)
    (by linarith)
  have hdiff : aff y - aff x = h / 8 := by rw [hxy]; ring
  rw [hdiff] at m1 m2
  have h2L : (2 : ℝ) ^ (-|s - 2|) = (ℓs s)⁻¹ := by rw [ℓs, Real.rpow_neg two_pos.le]
  rw [h2L] at m1
  have hs0 : 0 < s - 1 := by linarith
  have hγ : 0 < |γ| * T := by
    rcases (mul_nonneg (abs_nonneg γ) hT.le).eq_or_lt with h0 | h0
    · rw [← h0] at hhT; simp at hhT
    · exact h0
  have hD0 : 0 ≤ aff y ^ (s - 1) - aff x ^ (s - 1) := le_trans (by positivity) m1
  have hψa : |ψ| = |γ| * t * (aff y ^ (s - 1) - aff x ^ (s - 1)) := by
    rw [hψ, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t), abs_of_nonneg hD0]
  have hψ1 : |ψ| ≤ 1 := by
    rw [hψa]
    refine le_of_le_of_eq (mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg γ)) m2 hD0 hγ.le) (Eq.trans ?_ hhT)
    simp only [ℓs]; ring
  have hψ2 : 1 / (2 * ℓs s ^ 2) ≤ |ψ| := by
    rw [hψa]
    calc 1 / (2 * ℓs s ^ 2) = (|γ| * T * ((s - 1) * ℓs s) * (h / 8)) / (2 * ℓs s ^ 2) := by rw [hhT]
      _ = |γ| * (T / 2) * ((s - 1) * (ℓs s)⁻¹ * (h / 8)) := by field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ht.1 (abs_nonneg γ)) m1 (by positivity)
          (mul_nonneg (abs_nonneg γ) (by linarith [ht.1]))
  have h3 := half_le_norm_exp_sub_one hψ1
  have e2 : F * Complex.exp ((ψ : ℂ) * I) * (aff y : ℂ) - F * (aff x : ℂ) =
      F * ((Complex.exp ((ψ : ℂ) * I) - 1) * (aff x : ℂ)) + F * Complex.exp ((ψ : ℂ) * I) * ((h / 8 : ℝ) : ℂ) := by
    rw [hxy]; push_cast; ring
  rw [e1, ← hF, e2]
  have h4 := norm_sub_le_norm_add (F * ((Complex.exp ((ψ : ℂ) * I) - 1) * (aff x : ℂ)))
    (F * Complex.exp ((ψ : ℂ) * I) * ((h / 8 : ℝ) : ℂ))
  refine le_trans ?_ h4
  rw [norm_mul, norm_mul, norm_mul, norm_mul, n2, one_mul, one_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ aff x),
    Real.norm_of_nonneg (by linarith : 0 ≤ h / 8)]
  have h5 : 1 / (4 * ℓs s ^ 2) ≤ ‖Complex.exp ((ψ : ℂ) * I) - 1‖ := by
    refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right hψ2 two_pos.le).trans h3)
    field_simp; norm_num
  have h6 : 1 / (8 * ℓs s ^ 2) = 1 / (4 * ℓs s ^ 2) * (1 / 2) := by field_simp; norm_num
  have h7 : 1 / (4 * ℓs s ^ 2) * (1 / 2) ≤ ‖Complex.exp ((ψ : ℂ) * I) - 1‖ * aff x :=
    mul_le_mul h5 (by linarith) (by norm_num) (norm_nonneg _)
  rw [h6]; linarith

/-- The defect of the flow factor, localized by `χ`. -/
def QQ [NeZero d] (γ s : ℝ) (χ : ContDiffBump (0 : Rd)) (θ : ContDiffBump (0 : ℂ)) (t : ℝ) (f : L2 d)
    (x : Rd) : ℝ := χ x * (1 - gg γ s θ t x (f x))

theorem QQ_nonneg [NeZero d] (γ s : ℝ) (χ : ContDiffBump (0 : Rd)) (θ : ContDiffBump (0 : ℂ)) (t : ℝ)
    (f : L2 d) (x : Rd) : 0 ≤ QQ γ s χ θ t f x :=
  mul_nonneg χ.nonneg (sub_nonneg.2 θ.le_one)

/-- Integrability, and the relation with the test function. -/
theorem QQ_int [NeZero d] {γ s : ℝ} {κ : ContDiffBump (0 : ℝ)} {χ : ContDiffBump (0 : Rd)}
    {θ : ContDiffBump (0 : ℂ)} {t : ℝ} (ht : |t| ≤ κ.rIn) (f : L2 d) :
    Integrable (QQ γ s χ θ t f) ∧
      ∫ x, WW γ s κ χ θ (t, x, f x) = (∫ x, χ x) - ∫ x, QQ γ s χ θ t f x := by
  have k1 : κ t = 1 := κ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact ht)
  have i1 : Integrable (fun x : Rd => χ x) := χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have e : ∀ x, WW γ s κ χ θ (t, x, f x) = χ x * gg γ s θ t x (f x) := fun x => by
    rw [WW]; simp only; rw [k1, one_mul]
  have i2 : Integrable fun x => WW γ s κ χ θ (t, x, f x) := by
    refine i1.mono' ((WW_smooth γ s κ χ θ).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk (aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable f))))
      (Eventually.of_forall fun x => ?_)
    have g0 : 0 ≤ gg γ s θ t x (f x) := θ.nonneg
    have g1 : gg γ s θ t x (f x) ≤ 1 := θ.le_one
    rw [e, norm_mul, Real.norm_of_nonneg χ.nonneg, Real.norm_of_nonneg g0]
    exact mul_le_of_le_one_right χ.nonneg g1
  have e2 : QQ γ s χ θ t f = fun x => χ x - WW γ s κ χ θ (t, x, f x) := by
    funext x; rw [e, QQ]; ring
  rw [e2]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2]; ring

/-- Local square integrability of the distance to the profile. -/
theorem aff_intOn [NeZero d] (f : L2 d) (R : ℝ) :
    IntegrableOn (fun x => ‖f x - (aff x : ℂ)‖ ^ 2) (Metric.ball (0 : Rd) R) := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hm : MemLp (fun x : Rd => (aff x : ℂ)) 2 (volume.restrict (Metric.ball (0 : Rd) R)) := by
    refine MemLp.of_bound (Complex.continuous_ofReal.comp aff_smooth.continuous).aestronglyMeasurable
      (1 + R / 8) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have h1 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
    rw [mem_ball_zero_iff] at hx
    rw [Real.norm_eq_abs] at h1
    have h2 := abs_le.1 (h1.trans hx.le)
    rw [Complex.norm_real, Real.norm_eq_abs, aff, abs_le]
    constructor <;> linarith [h2.1, h2.2]
  have h1 := ((Lp.memLp f).restrict (Metric.ball (0 : Rd) R)).sub hm
  exact (memLp_two_iff_integrable_sq_norm h1.1).1 h1

/-- The defect at the initial time. -/
theorem QQ_zero [NeZero d] {γ s : ℝ} {χ : ContDiffBump (0 : Rd)} {θ : ContDiffBump (0 : ℂ)}
    (hχ : χ.rOut = 2) (f : L2 d) (hi : Integrable (QQ γ s χ θ 0 f)) :
    ∫ x, QQ γ s χ θ 0 f x ≤ 1 / θ.rIn ^ 2 * ∫ x in Metric.ball (0 : Rd) 2, ‖f x - (aff x : ℂ)‖ ^ 2 := by
  have i1 := aff_intOn f 2
  have h0 : ∀ x, x ∉ Metric.ball (0 : Rd) 2 → QQ γ s χ θ 0 f x = 0 := fun x hx => by
    have : χ x = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right, hχ]; rw [mem_ball_zero_iff] at hx; exact not_lt.1 hx)
    rw [QQ, this, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← integral_const_mul]
  refine integral_mono hi.integrableOn (i1.const_mul _) fun x => ?_
  simp only
  have hr := θ.rIn_pos
  have e : gg γ s θ 0 x (f x) = θ (f x - (aff x : ℂ)) := by rw [gg]; simp
  rw [QQ, e]
  by_cases h : ‖f x - (aff x : ℂ)‖ ≤ θ.rIn
  · rw [θ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact h), sub_self, mul_zero]
    positivity
  · have h1 : 1 ≤ 1 / θ.rIn ^ 2 * ‖f x - (aff x : ℂ)‖ ^ 2 := by
      rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hr.le (not_le.1 h).le 2
    refine le_trans ?_ h1
    exact mul_le_one₀ χ.le_one (sub_nonneg.2 θ.le_one) (by linarith [θ.nonneg (x := f x - (aff x : ℂ))])

/-- **The gap.** -/
theorem stage_gap [NeZero d] {σ M : ℝ} (h1σ : 1 ≤ σ) (hσ : 2 * σ < d) {γ s : ℝ} (hs : 1 < s)
    {χ : ContDiffBump (0 : Rd)} {θ : ContDiffBump (0 : ℂ)} (hχ : χ.rIn = 1) (hθ : θ.rOut ≤ 1 / 16)
    {T t h : ℝ} (hT : 0 < T) (ht : t ∈ Icc (T / 2) T) (hh : 0 < h) (hh1 : h ≤ 1 / (4 * ℓs s ^ 2))
    (hhT : |γ| * T * ((s - 1) * ℓs s) * (h / 8) = 1)
    (hρ : θ.rOut * (1 + 2 * (|γ| * T * ((s - 1) * ℓs s))) ≤ 1 / (64 * ℓs s ^ 2)) {f : L2 d}
    (hf : Hom σ M f) (hi : Integrable (QQ γ s χ θ t f)) :
    (1 / (16 * ℓs s ^ 2)) ^ 2 * (volume.real (Metric.ball (0 : Rd) (1 / 2)) - 2 * ∫ x, QQ γ s χ θ t f x) ≤
      h ^ 2 * (2 * volume.real (Metric.ball (0 : Rd) (1 / 2)) * ((lowc d 1 σ + M) / 2) ^ 2 + 2 * M) := by
  obtain ⟨y, hy⟩ : ∃ y : Rd, y = EuclideanSpace.single 0 h := ⟨_, rfl⟩
  have hL := ℓs_ge s
  have hyn : ‖y‖ = h := by rw [hy, EuclideanSpace.norm_single, Real.norm_of_nonneg hh.le]
  have hL2 : 1 ≤ ℓs s ^ 2 := one_le_pow₀ hL
  have hh2 : h ≤ 1 / 4 := hh1.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have h1 := diff_hom h1σ hσ hf y (B := Metric.ball (0 : Rd) (1 / 2)) measure_ball_lt_top.ne
  rw [hyn] at h1
  refine le_trans ?_ h1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = QQ γ s χ θ t f := ⟨_, rfl⟩
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => hQ ▸ QQ_nonneg γ s χ θ t f x
  rw [← hQ] at hi ⊢
  have i2 : Integrable fun x => Q (x + y) := hi.comp_add_right y
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) (1 / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have i3 : Integrable fun x => ‖f (x + y) - f x‖ ^ 2 := by
    refine (integrable_norm_sq_L2 (transL2 y f - f)).congr ?_
    filter_upwards [Lp.coeFn_sub (transL2 y f) f, coeFn_transL2 y f] with x a1 a2
    rw [a1, Pi.sub_apply, a2]
  have hpt : ∀ x ∈ Metric.ball (0 : Rd) (1 / 2),
      (1 / (16 * ℓs s ^ 2)) ^ 2 * (1 - Q x - Q (x + y)) ≤ ‖f (x + y) - f x‖ ^ 2 := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    have hxy : ‖x + y‖ ≤ 1 := (norm_add_le _ _).trans (by rw [hyn]; linarith)
    have hχ1 : ∀ w : Rd, ‖w‖ ≤ 1 → χ w = 1 := fun w hw =>
      χ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, hχ]; exact hw)
    have hQe : ∀ w : Rd, ‖w‖ ≤ 1 → Q w = 1 - gg γ s θ t w (f w) := fun w hw => by
      rw [hQ, QQ, hχ1 w hw, one_mul]
    by_cases g1 : gg γ s θ t x (f x) = 0
    · have : Q x = 1 := by rw [hQe x (by linarith), g1, sub_zero]
      rw [this]
      have := hQ0 (x + y)
      have h3 : (1 / (16 * ℓs s ^ 2)) ^ 2 * (1 - 1 - Q (x + y)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      exact h3.trans (by positivity)
    by_cases g2 : gg γ s θ t (x + y) (f (x + y)) = 0
    · have : Q (x + y) = 1 := by rw [hQe _ hxy, g2, sub_zero]
      rw [this]
      have := hQ0 x
      have h3 : (1 / (16 * ℓs s ^ 2)) ^ 2 * (1 - Q x - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      exact h3.trans (by positivity)
    have ht0 : t ∈ Icc 0 T := ⟨by linarith [ht.1], ht.2⟩
    have c1 := (close_point hs hθ ht0 (by linarith) g1).trans hρ
    have c2 := (close_point hs hθ ht0 hxy g2).trans hρ
    have hax : aff (x + y) = aff x + h / 8 := by
      have : (x + y) 0 = x 0 + h := by rw [PiLp.add_apply, hy, EuclideanSpace.single_apply, if_pos rfl]
      rw [aff, aff, this]; ring
    have c3 := explicit_gap hs hT ht hh (by linarith) hhT hx.le hax hxy
    obtain ⟨A, hA⟩ : ∃ A, A = Complex.exp ((-(γ * t * aff (x + y) ^ (s - 1)) : ℝ) * I) * (aff (x + y) : ℂ) :=
      ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = Complex.exp ((-(γ * t * aff x ^ (s - 1)) : ℝ) * I) * (aff x : ℂ) := ⟨_, rfl⟩
    rw [← hB] at c1 c3
    rw [← hA] at c2 c3
    have c4 : ‖A - B‖ ≤ ‖f (x + y) - f x‖ + ‖f (x + y) - A‖ + ‖f x - B‖ := by
      have : A - B = (f (x + y) - f x) - (f (x + y) - A) + (f x - B) := by ring
      rw [this]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    have c5 : 1 / (16 * ℓs s ^ 2) ≤ ‖f (x + y) - f x‖ := by
      have e1 : 1 / (8 * ℓs s ^ 2) = 2 * (1 / (16 * ℓs s ^ 2)) := by field_simp; norm_num
      have e2 : 1 / (64 * ℓs s ^ 2) = 1 / (16 * ℓs s ^ 2) / 4 := by field_simp; norm_num
      have e3 : 1 / (4 * ℓs s ^ 2) = 4 * (1 / (16 * ℓs s ^ 2)) := by field_simp; norm_num
      rw [e1] at c3; rw [e2] at c1 c2; rw [e3] at hh1
      linarith
    have c6 := pow_le_pow_left₀ (by positivity) c5 2
    refine le_trans (mul_le_of_le_one_right (by positivity) ?_) c6
    linarith [hQ0 x, hQ0 (x + y)]
  have j1 : IntegrableOn (fun x => 1 - Q x - Q (x + y)) (Metric.ball (0 : Rd) (1 / 2)) :=
    ((integrable_const 1).sub hi.integrableOn).sub i2.integrableOn
  have h2 := setIntegral_mono_on (j1.const_mul ((1 / (16 * ℓs s ^ 2)) ^ 2)) i3.integrableOn measurableSet_ball hpt
  rw [integral_const_mul] at h2
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h2
  have j2 : ∫ x in Metric.ball (0 : Rd) (1 / 2), (1 - Q x - Q (x + y)) =
      volume.real (Metric.ball (0 : Rd) (1 / 2)) - (∫ x in Metric.ball (0 : Rd) (1 / 2), Q x) -
        ∫ x in Metric.ball (0 : Rd) (1 / 2), Q (x + y) := by
    have k1 : IntegrableOn (fun x => 1 - Q x) (Metric.ball (0 : Rd) (1 / 2)) :=
      (integrable_const 1).sub hi.integrableOn
    have k2 : IntegrableOn (fun x => Q (x + y)) (Metric.ball (0 : Rd) (1 / 2)) := i2.integrableOn
    have k3 : IntegrableOn (fun _ => (1 : ℝ)) (Metric.ball (0 : Rd) (1 / 2)) := integrable_const 1
    rw [integral_sub k1 k2, integral_sub k3 hi.integrableOn, setIntegral_const, smul_eq_mul, mul_one]
  have j3 := setIntegral_le_integral (s := Metric.ball (0 : Rd) (1 / 2)) hi (Eventually.of_forall hQ0)
  have j4 := setIntegral_le_integral (s := Metric.ball (0 : Rd) (1 / 2)) i2
    (Eventually.of_forall fun x => hQ0 (x + y))
  have e3 : ∫ x, Q (x + y) = ∫ x, Q x := integral_add_right_eq_self Q y
  rw [e3] at j4
  rw [j2]; linarith

end ReyesMath.GC03
