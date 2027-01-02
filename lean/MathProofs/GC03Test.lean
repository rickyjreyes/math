import MathProofs.GC03Renormalized

/-!
# The test function following the flow of the ordinary differential equation

`WW γ s κ χ θ (t,x,z) = κ(t) χ(x) θ(e^{iγ t |z|^{s-1}} z - (1 + x₀/8))` is smooth and compactly
supported, and it is constant along the solutions of `i z' = γ |z|^{s-1} z`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The affine profile `1 + x₀/8`. -/
def aff [NeZero d] (x : Rd) : ℝ := 1 + x 0 / 8

theorem aff_smooth [NeZero d] : ContDiff ℝ ∞ (aff : Rd → ℝ) :=
  contDiff_const.add (((EuclideanSpace.proj (0 : Fin d) : Rd →L[ℝ] ℝ).contDiff).div_const 8)

theorem aff_mem [NeZero d] {x : Rd} (hx : ‖x‖ ≤ 2) : 3 / 4 ≤ aff x ∧ aff x ≤ 5 / 4 := by
  have h1 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
  rw [Real.norm_eq_abs] at h1
  have h2 := abs_le.1 (h1.trans hx)
  rw [aff]; constructor <;> linarith [h2.1, h2.2]

/-- A smooth function equal to `|z|^{s-1}` for `|z| ≥ 1/2`. -/
def mm (s : ℝ) (z : ℂ) : ℝ := Real.smoothTransition (8 * ‖z‖ ^ 2 - 1) * (‖z‖ ^ 2) ^ ((s - 1) / 2)

theorem mm_smooth (s : ℝ) : ContDiff ℝ ∞ (mm s) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ ^ 2 < 1 / 8
  · have h1 : mm s =ᶠ[𝓝 z] fun _ => 0 := by
      have h2 : ∀ᶠ w : ℂ in 𝓝 z, ‖w‖ ^ 2 < 1 / 8 :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds hz
      filter_upwards [h2] with w hw
      rw [mm, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h1
  · have h1 : ‖z‖ ^ 2 ≠ 0 := by intro h; apply hz; rw [h]; norm_num
    have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun w : ℂ => Real.smoothTransition (8 * ‖w‖ ^ 2 - 1)) z :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp z
        ((contDiffAt_const.mul h2).sub contDiffAt_const)
    exact h3.mul (h2.rpow_const_of_ne h1)

theorem mm_eq {s : ℝ} {z : ℂ} (h : 1 / 2 ≤ ‖z‖) : mm s z = ‖z‖ ^ (s - 1) := by
  rw [mm, Real.smoothTransition.one_of_one_le (by nlinarith), one_mul, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg z)]
  congr 1; push_cast; ring

theorem mm_norm {s : ℝ} {z w : ℂ} (h : ‖z‖ = ‖w‖) : mm s z = mm s w := by rw [mm, mm, h]

/-- The flow factor. -/
def gg [NeZero d] (γ s : ℝ) (θ : ContDiffBump (0 : ℂ)) (t : ℝ) (x : Rd) (z : ℂ) : ℝ :=
  θ (Complex.exp ((γ * t * mm s z : ℝ) * I) * z - (aff x : ℂ))

/-- The test function. -/
def WW [NeZero d] (γ s : ℝ) (κ : ContDiffBump (0 : ℝ)) (χ : ContDiffBump (0 : Rd))
    (θ : ContDiffBump (0 : ℂ)) : ℝ × Rd × ℂ → ℝ := fun P => κ P.1 * (χ P.2.1 * gg γ s θ P.1 P.2.1 P.2.2)

/-- Where the flow factor does not vanish. -/
theorem gg_pos [NeZero d] {γ s : ℝ} {θ : ContDiffBump (0 : ℂ)} (hθ : θ.rOut ≤ 1 / 16) {t : ℝ} {x : Rd}
    {z : ℂ} (hx : ‖x‖ ≤ 2) (h : gg γ s θ t x z ≠ 0) :
    ‖Complex.exp ((γ * t * mm s z : ℝ) * I) * z - (aff x : ℂ)‖ < θ.rOut ∧ 1 / 2 ≤ ‖z‖ ∧
      |‖z‖ - aff x| ≤ θ.rOut ∧ ‖z‖ ≤ 2 := by
  have h1 : Complex.exp ((γ * t * mm s z : ℝ) * I) * z - (aff x : ℂ) ∈ Function.support θ := h
  rw [θ.support_eq, mem_ball_zero_iff] at h1
  obtain ⟨a1, a2⟩ := aff_mem hx
  have h2 := abs_norm_sub_norm_le (Complex.exp ((γ * t * mm s z : ℝ) * I) * z) (aff x : ℂ)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)] at h2
  have h3 := abs_le.1 (h2.trans h1.le)
  exact ⟨h1, by linarith [h3.1], h2.trans h1.le, by linarith [h3.2]⟩

theorem WW_smooth [NeZero d] (γ s : ℝ) (κ : ContDiffBump (0 : ℝ)) (χ : ContDiffBump (0 : Rd))
    (θ : ContDiffBump (0 : ℂ)) : ContDiff ℝ ∞ (WW γ s κ χ θ) := by
  have h1 : ContDiff ℝ ∞ fun P : ℝ × Rd × ℂ => P.1 := contDiff_fst
  have h2 : ContDiff ℝ ∞ fun P : ℝ × Rd × ℂ => P.2.1 := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun P : ℝ × Rd × ℂ => P.2.2 := contDiff_snd.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun P : ℝ × Rd × ℂ => ((γ * P.1 * mm s P.2.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul h1).mul ((mm_smooth s).comp h3))
  have h5 : ContDiff ℝ ∞ fun P : ℝ × Rd × ℂ => Complex.exp ((γ * P.1 * mm s P.2.2 : ℝ) * I) :=
    Complex.contDiff_exp.comp (h4.mul contDiff_const)
  have h6 : ContDiff ℝ ∞ fun P : ℝ × Rd × ℂ => ((aff P.2.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (aff_smooth.comp h2)
  exact (κ.contDiff.comp h1).mul ((χ.contDiff.comp h2).mul (θ.contDiff.comp ((h5.mul h3).sub h6)))

theorem WW_cs [NeZero d] (γ s : ℝ) (κ : ContDiffBump (0 : ℝ)) (χ : ContDiffBump (0 : Rd))
    (θ : ContDiffBump (0 : ℂ)) (hχ : χ.rOut = 2) (hθ : θ.rOut ≤ 1 / 16) :
    HasCompactSupport (WW γ s κ χ θ) := by
  refine HasCompactSupport.intro ((isCompact_closedBall (0 : ℝ) κ.rOut).prod
    ((isCompact_closedBall (0 : Rd) 2).prod (isCompact_closedBall (0 : ℂ) 2))) ?_
  rintro ⟨t, x, z⟩ h
  by_contra h0
  rw [WW] at h0
  simp only [mul_ne_zero_iff] at h0
  obtain ⟨a1, a2, a3⟩ := h0
  have b1 : t ∈ Function.support κ := a1
  have b2 : x ∈ Function.support χ := a2
  rw [κ.support_eq] at b1
  rw [χ.support_eq, hχ] at b2
  have b3 := (gg_pos hθ (mem_ball_zero_iff.1 b2).le a3).2.2.2
  exact h ⟨Metric.ball_subset_closedBall b1, Metric.ball_subset_closedBall b2,
    mem_closedBall_zero_iff.2 b3⟩

/-- **The test function is constant along the flow.** -/
theorem WW_ode [NeZero d] {γ r s : ℝ} {κ : ContDiffBump (0 : ℝ)} {χ : ContDiffBump (0 : Rd)}
    {θ : ContDiffBump (0 : ℂ)} (hχ : χ.rOut = 2) (hθ : θ.rOut ≤ 1 / 16) {t : ℝ} (ht : |t| < κ.rIn)
    (x : Rd) (z : ℂ) : fderiv ℝ (WW γ s κ χ θ) (t, x, z) (1, 0, -I * Fnl 0 γ r s z) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ‖z‖ ^ (s - 1) := ⟨_, rfl⟩
  have hF : -I * Fnl 0 γ r s z = ((-(γ * a) : ℝ) * I) * z := by
    rw [Fnl, ha]; push_cast; ring
  rw [hF]
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ × Rd × ℂ, c = fun τ => (t + τ, x, Complex.exp ((-(γ * a * τ) : ℝ) * I) * z) :=
    ⟨_, rfl⟩
  have hc0 : c 0 = (t, x, z) := by rw [hc]; simp
  have hcd : HasDerivAt c (1, 0, ((-(γ * a) : ℝ) * I) * z) 0 := by
    have k1 : HasDerivAt (fun τ : ℝ => t + τ) 1 0 := (hasDerivAt_id 0).const_add t
    have k2 : HasDerivAt (fun τ : ℝ => ((-(γ * a * τ) : ℝ) : ℂ) * I) ((-(γ * a) : ℝ) * I) 0 := by
      have : HasDerivAt (fun τ : ℝ => -(γ * a * τ)) (-(γ * a)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (γ * a)).neg
      exact this.ofReal_comp.mul_const I
    have k3 : HasDerivAt (fun τ : ℝ => Complex.exp (((-(γ * a * τ) : ℝ) : ℂ) * I) * z)
        (((-(γ * a) : ℝ) * I) * z) 0 := by
      have := k2.cexp.mul_const z
      simpa using this
    rw [hc]
    exact k1.prodMk ((hasDerivAt_const 0 x).prodMk k3)
  have h1 : HasDerivAt (WW γ s κ χ θ ∘ c) (fderiv ℝ (WW γ s κ χ θ) (c 0) (1, 0, ((-(γ * a) : ℝ) * I) * z)) 0 :=
    (((WW_smooth γ s κ χ θ).differentiable (by simp)) (c 0)).hasFDerivAt.comp_hasDerivAt 0 hcd
  have h2 : (WW γ s κ χ θ ∘ c) =ᶠ[𝓝 0] fun _ => WW γ s κ χ θ (t, x, z) := by
    have h3 : ∀ᶠ τ : ℝ in 𝓝 0, |t + τ| < κ.rIn := by
      have : ContinuousAt (fun τ : ℝ => |t + τ|) 0 := by fun_prop
      exact this.eventually_lt continuousAt_const (by simpa using ht)
    filter_upwards [h3] with τ hτ
    have k1 : κ (t + τ) = 1 := κ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hτ.le)
    have k2 : κ t = 1 := κ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact ht.le)
    have hn : ‖Complex.exp ((-(γ * a * τ) : ℝ) * I) * z‖ = ‖z‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [Function.comp, hc]
    simp only [WW]
    rw [k1, k2]
    by_cases hx : ‖x‖ ≤ 2
    · by_cases hz : 1 / 2 ≤ ‖z‖
      · congr 2
        rw [gg, gg, mm_norm hn, mm_eq hz, ← ha, ← mul_assoc, ← Complex.exp_add]
        congr 4
        push_cast; ring
      · have e1 : gg γ s θ (t + τ) x (Complex.exp ((-(γ * a * τ) : ℝ) * I) * z) = 0 := by
          by_contra h0
          have := (gg_pos hθ hx h0).2.1
          rw [hn] at this; exact hz this
        have e2 : gg γ s θ t x z = 0 := by
          by_contra h0
          exact hz (gg_pos hθ hx h0).2.1
        rw [e1, e2]
    · have : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right, hχ]; exact (not_le.1 hx).le)
      rw [this]; ring
  have h3 := (h2.hasDerivAt_iff.1 h1).unique (hasDerivAt_const 0 _)
  rw [hc0] at h3
  exact h3

/-! ### Elementary inequalities -/

/-- Two-sided Lipschitz bound of `a ↦ a^{s-1}` on `[1/2,2]`. -/
theorem rpow_bilip {s : ℝ} (hs : 1 < s) {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    (s - 1) * (2 : ℝ) ^ (-|s - 2|) * (b - a) ≤ b ^ (s - 1) - a ^ (s - 1) ∧
      b ^ (s - 1) - a ^ (s - 1) ≤ (s - 1) * (2 : ℝ) ^ |s - 2| * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hd : ∀ x ∈ Ioo a b, HasDerivAt (fun y : ℝ => y ^ (s - 1)) ((s - 1) * x ^ (s - 1 - 1)) x := fun x hx =>
    Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
  obtain ⟨c, hc, h1⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ (s - 1)) _ hlt
    (continuousOn_id.rpow_const fun x hx => Or.inl (by simp only [id]; linarith [hx.1])) hd
  have h2 : b ^ (s - 1) - a ^ (s - 1) = (s - 1) * c ^ (s - 1 - 1) * (b - a) := by
    rw [h1, div_mul_cancel₀ _ (by linarith)]
  have hc0 : 0 < c := by linarith [hc.1]
  have hc1 : 1 / 2 ≤ c := by linarith [hc.1]
  have hc2 : c ≤ 2 := by linarith [hc.2]
  have hlog : |Real.log c| ≤ Real.log 2 := by
    rw [abs_le]
    constructor
    · rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)
    · exact Real.log_le_log hc0 hc2
  have he : ∀ y : ℝ, (2 : ℝ) ^ y = Real.exp (Real.log 2 * y) := fun y => Real.rpow_def_of_pos two_pos y
  have h3 : |Real.log c * (s - 1 - 1)| ≤ Real.log 2 * |s - 2| := by
    rw [abs_mul, show s - 1 - 1 = s - 2 by ring]
    exact mul_le_mul_of_nonneg_right hlog (abs_nonneg _)
  have h4 : (2 : ℝ) ^ (-|s - 2|) ≤ c ^ (s - 1 - 1) := by
    rw [he, Real.rpow_def_of_pos hc0]
    exact Real.exp_le_exp.2 (by rw [mul_neg]; exact (abs_le.1 h3).1)
  have h5 : c ^ (s - 1 - 1) ≤ (2 : ℝ) ^ |s - 2| := by
    rw [he, Real.rpow_def_of_pos hc0]
    exact Real.exp_le_exp.2 (abs_le.1 h3).2
  have h6 : 0 ≤ b - a := by linarith
  have h7 : 0 ≤ s - 1 := by linarith
  rw [h2]
  constructor <;> gcongr

/-- `|e^{iψ} - 1| ≥ |ψ|/2` for `|ψ| ≤ 1`. -/
theorem half_le_norm_exp_sub_one {ψ : ℝ} (h : |ψ| ≤ 1) : |ψ| / 2 ≤ ‖Complex.exp ((ψ : ℂ) * I) - 1‖ := by
  have h1 : (Complex.exp ((ψ : ℂ) * I) - 1).im = Real.sin ψ := by
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im]; simp
  have h2 := Complex.abs_im_le_norm (Complex.exp ((ψ : ℂ) * I) - 1)
  rw [h1] at h2
  refine le_trans ?_ h2
  have h3 : |Real.sin ψ| = abs (Real.sin |ψ|) := by
    rcases abs_cases ψ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    rw [Real.sin_neg, abs_neg]
  rw [h3]
  have h4 := Real.mul_le_sin (abs_nonneg ψ) (by linarith [Real.pi_gt_three])
  have h5 : |ψ| / 2 ≤ 2 / Real.pi * |ψ| := by
    have : 1 / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith [abs_nonneg ψ]
  exact (h5.trans h4).trans (le_abs_self _)

end ReyesMath.GC03
