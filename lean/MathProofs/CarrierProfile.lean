import MathProofs.NegativeEnergy

/-!
# Carrier trials with a general profile

`u(x) = A g(x₀/a) g(x₁/b) e^{ikx₀}` for an arbitrary nonnegative compactly supported smooth profile `g`, with the exact
value of every term of the energy (`energy_trialH`).  `NegativeEnergy` does this for one fixed bump; droplets need
plateaus of growing length.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff
namespace ReyesMath.Carrier
open NegativeEnergy (ecar norm_ecar hasDerivAt_ecar hasDerivAt_scaled deriv2_shift integral_scale integral_scaled_prod
  integrable_scaled_prod integrable_of_cs cs_pow one_le_infty)
open Sobolev Sobolev.H2

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- A nonnegative smooth profile vanishing outside `[-R, R]`. -/
structure Profile where
  g : ℝ → ℝ
  contDiff_g : ContDiff ℝ ∞ g
  g_nonneg : ∀ s, 0 ≤ g s
  R : ℝ
  hR : ∀ s, R < |s| → g s = 0

namespace Profile
variable (p : Profile)

noncomputable def g1 : ℝ → ℝ := deriv p.g
noncomputable def g2 : ℝ → ℝ := deriv p.g1

theorem contDiff_g1 : ContDiff ℝ ∞ p.g1 := by
  have := p.contDiff_g.iterate_deriv 1
  simpa [g1] using this

theorem contDiff_g2 : ContDiff ℝ ∞ p.g2 := by
  have := p.contDiff_g.iterate_deriv 2
  simpa [g2, g1] using this

theorem hasDerivAt_g (s : ℝ) : HasDerivAt p.g (p.g1 s) s :=
  ((p.contDiff_g.differentiable one_le_infty) s).hasDerivAt

theorem hasDerivAt_g1 (s : ℝ) : HasDerivAt p.g1 (p.g2 s) s :=
  ((p.contDiff_g1.differentiable one_le_infty) s).hasDerivAt

theorem hasCompactSupport_g : HasCompactSupport p.g := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) p.R) fun s hs => p.hR s ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at hs
  exact hs

theorem hasCompactSupport_g1 : HasCompactSupport p.g1 := p.hasCompactSupport_g.deriv
theorem hasCompactSupport_g2 : HasCompactSupport p.g2 := p.hasCompactSupport_g1.deriv
theorem continuous_g : Continuous p.g := p.contDiff_g.continuous
theorem continuous_g1 : Continuous p.g1 := p.contDiff_g1.continuous
theorem continuous_g2 : Continuous p.g2 := p.contDiff_g2.continuous

noncomputable def I0 : ℝ := ∫ s, p.g s ^ 2
noncomputable def I1 : ℝ := ∫ s, p.g1 s ^ 2
noncomputable def I2 : ℝ := ∫ s, p.g2 s ^ 2
noncomputable def I20 : ℝ := ∫ s, p.g2 s * p.g s
noncomputable def I4 : ℝ := ∫ s, p.g s ^ 4
noncomputable def I6 : ℝ := ∫ s, p.g s ^ 6
end Profile

variable (p : Profile)

/-- `G(s) = p.g(s/a) e^{iks}`. -/
noncomputable def Gc (a k s : ℝ) : ℂ := ((p.g (s / a) : ℝ) : ℂ) * ecar k s

/-- `G'`. -/
noncomputable def Gc1 (a k s : ℝ) : ℂ :=
  ((p.g1 (s / a) / a : ℝ) : ℂ) * ecar k s + ((p.g (s / a) : ℝ) : ℂ) * ((k : ℂ) * Complex.I) * ecar k s

/-- `G''`. -/
noncomputable def Gc2 (a k s : ℝ) : ℂ :=
  ((p.g2 (s / a) / a / a : ℝ) : ℂ) * ecar k s +
    2 * ((p.g1 (s / a) / a : ℝ) : ℂ) * ((k : ℂ) * Complex.I) * ecar k s +
    ((p.g (s / a) : ℝ) : ℂ) * ((k : ℂ) * Complex.I) ^ 2 * ecar k s

theorem hasDerivAt_Gc (a k s : ℝ) : HasDerivAt (Gc p a k) (Gc1 p a k s) s := by
  have h := (hasDerivAt_scaled p.g p.g1 p.hasDerivAt_g (a := a) s).mul (hasDerivAt_ecar k s)
  convert h using 1
  unfold Gc1
  ring

theorem hasDerivAt_Gc1 (a k s : ℝ) : HasDerivAt (Gc1 p a k) (Gc2 p a k s) s := by
  have h1 := (hasDerivAt_scaled (fun s => p.g1 s / a) (fun s => p.g2 s / a)
    (fun s => (p.hasDerivAt_g1 s).div_const a) (a := a) s).mul (hasDerivAt_ecar k s)
  have h2 := ((hasDerivAt_scaled p.g p.g1 p.hasDerivAt_g (a := a) s).mul_const
    ((k : ℂ) * Complex.I)).mul (hasDerivAt_ecar k s)
  have h := h1.add h2
  have hfun : Gc1 p a k = fun s => ((p.g1 (s / a) / a : ℝ) : ℂ) * ecar k s +
      ((p.g (s / a) : ℝ) : ℂ) * ((k : ℂ) * Complex.I) * ecar k s := by
    funext s
    rfl
  rw [hfun]
  convert h using 1
  unfold Gc2
  push_cast
  ring

/-- `(d²/dτ²) [C F(x₀ + τ)]_{τ=0} = C F''(x₀)`. -/
theorem deriv2_shift {F F1 F2 : ℝ → ℂ} (h1 : ∀ s, HasDerivAt F (F1 s) s)
    (h2 : ∀ s, HasDerivAt F1 (F2 s) s) (C : ℂ) (x₀ : ℝ) :
    deriv (deriv fun τ : ℝ => C * F (x₀ + τ)) 0 = C * F2 x₀ := by
  have hd : deriv (fun τ : ℝ => C * F (x₀ + τ)) = fun τ => C * F1 (x₀ + τ) := by
    funext τ
    exact (((h1 (x₀ + τ)).comp_const_add x₀ τ).const_mul C).deriv
  rw [hd]
  have := (((h2 (x₀ + 0)).comp_const_add x₀ 0).const_mul C).deriv
  rw [this, add_zero]

/-! ### The anisotropic carrier trial p -/

/-- The trial p `u(x) = A p.g(x₀/a) p.g(x₁/b) e^{ikx₀}`. -/
noncomputable def trial (A a b k : ℝ) (x : R2) : ℂ :=
  (A : ℂ) * ((p.g (x 1 / b) : ℝ) : ℂ) * Gc p a k (x 0)

theorem contDiff_trial (A a b k : ℝ) : ContDiff ℝ ∞ (trial p A a b k) := by
  have hc0 : ContDiff ℝ ∞ fun x : R2 => x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hc1 : ContDiff ℝ ∞ fun x : R2 => x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hg0 : ContDiff ℝ ∞ fun x : R2 => ((p.g (x 0 / a) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (p.contDiff_g.comp (hc0.div_const a))
  have hg1 : ContDiff ℝ ∞ fun x : R2 => ((p.g (x 1 / b) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (p.contDiff_g.comp (hc1.div_const b))
  have he : ContDiff ℝ ∞ fun x : R2 => ecar k (x 0) := by
    unfold ecar
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul hc0)).mul contDiff_const)
  unfold trial Gc
  exact (contDiff_const.mul hg1).mul (hg0.mul he)

theorem trial_shift0 (A a b k : ℝ) (x : R2) (τ : ℝ) :
    trial p A a b k (x + τ • EuclideanSpace.single 0 (1 : ℝ)) =
      ((A : ℂ) * ((p.g (x 1 / b) : ℝ) : ℂ)) * Gc p a k (x 0 + τ) := by
  simp [trial, EuclideanSpace.single_apply]

theorem trial_shift1 (A a b k : ℝ) (x : R2) (τ : ℝ) :
    trial p A a b k (x + τ • EuclideanSpace.single 1 (1 : ℝ)) =
      ((A : ℂ) * Gc p a k (x 0)) * ((p.g ((x 1 + τ) / b) : ℝ) : ℂ) := by
  simp [trial, EuclideanSpace.single_apply]
  ring

theorem laplacian_trial (A a b k : ℝ) (x : R2) :
    Δ (trial p A a b k) x = (A : ℂ) * ((p.g (x 1 / b) : ℝ) : ℂ) * Gc2 p a k (x 0) +
      (A : ℂ) * Gc p a k (x 0) * ((p.g2 (x 1 / b) / b / b : ℝ) : ℂ) := by
  rw [UVIllPosed.laplacian_eq_sum_second_deriv ((contDiff_trial p A a b k).of_le
    (WithTop.coe_le_coe.2 le_top)) x, Fin.sum_univ_two]
  congr 1
  · simp_rw [trial_shift0 p]
    exact deriv2_shift (hasDerivAt_Gc p a k) (hasDerivAt_Gc1 p a k) _ (x 0)
  · simp_rw [trial_shift1 p]
    have h1 : ∀ s, HasDerivAt (fun s => ((p.g (s / b) : ℝ) : ℂ)) (((p.g1 (s / b) / b : ℝ)) : ℂ) s :=
      fun s => hasDerivAt_scaled p.g p.g1 p.hasDerivAt_g s
    have h2 : ∀ s, HasDerivAt (fun s => ((p.g1 (s / b) / b : ℝ) : ℂ))
        (((p.g2 (s / b) / b / b : ℝ)) : ℂ) s :=
      fun s => hasDerivAt_scaled (fun s => p.g1 s / b) (fun s => p.g2 s / b)
        (fun s => (p.hasDerivAt_g1 s).div_const b) s
    have := deriv2_shift h1 h2 ((A : ℂ) * Gc p a k (x 0)) (x 1)
    simpa [add_div] using this

/-- `(Δ + k²)u = A e^{ikx₀} (P + iQ)` with real `P, Q`. -/
noncomputable def Pt (a b : ℝ) (x : R2) : ℝ :=
  p.g2 (x 0 / a) / a / a * p.g (x 1 / b) + p.g (x 0 / a) * (p.g2 (x 1 / b) / b / b)

noncomputable def Qt (a b k : ℝ) (x : R2) : ℝ := 2 * k * (p.g1 (x 0 / a) / a) * p.g (x 1 / b)

theorem shift_trial (A a b k : ℝ) (x : R2) :
    Δ (trial p A a b k) x + ((k ^ 2 : ℝ) : ℂ) * trial p A a b k x =
      (A : ℂ) * ecar k (x 0) * ((Pt p a b x : ℂ) + (Qt p a b k x : ℂ) * Complex.I) := by
  rw [laplacian_trial p]
  unfold trial Gc Gc2 Pt Qt
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  linear_combination ((A : ℂ) * (p.g (x 1 / b) : ℂ) * (p.g (x 0 / a) : ℂ) * (k : ℂ) ^ 2 *
    ecar k (x 0)) * hI

theorem norm_shift_trial_sq (A a b k : ℝ) (x : R2) :
    ‖Δ (trial p A a b k) x + ((k ^ 2 : ℝ) : ℂ) * trial p A a b k x‖ ^ 2 =
      A ^ 2 * (Pt p a b x ^ 2 + Qt p a b k x ^ 2) := by
  rw [shift_trial p, norm_mul, norm_mul, norm_ecar, Complex.norm_real, Real.norm_eq_abs, mul_one,
    mul_pow, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

theorem norm_trial (A a b k : ℝ) (x : R2) :
    ‖trial p A a b k x‖ = |A| * (p.g (x 0 / a) * p.g (x 1 / b)) := by
  unfold trial Gc
  rw [norm_mul, norm_mul, norm_mul, norm_ecar, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (p.g_nonneg _), abs_of_nonneg (p.g_nonneg _)]
  ring

/-- `∫ ‖(Δ + k²)u‖² = A² ab [I₂I₀/a⁴ + 2I₂₀²/(a²b²) + I₀I₂/b⁴ + 4k²I₁I₀/a²]`. -/
theorem integral_shift_trial (A k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, ‖Δ (trial p A a b k) x + ((k ^ 2 : ℝ) : ℂ) * trial p A a b k x‖ ^ 2 =
      A ^ 2 * (a * b) * (p.I2 * p.I0 / a ^ 4 + 2 * p.I20 ^ 2 / (a ^ 2 * b ^ 2) + p.I0 * p.I2 / b ^ 4 +
        4 * k ^ 2 * p.I1 * p.I0 / a ^ 2) := by
  simp_rw [norm_shift_trial_sq p]
  have hint : ∀ {f h : ℝ → ℝ}, Continuous f → HasCompactSupport f → Continuous h →
      HasCompactSupport h → Integrable fun x : R2 => f (x 0 / a) * h (x 1 / b) :=
    fun hf hfc hh hhc => integrable_scaled_prod (integrable_of_cs hf hfc) (integrable_of_cs hh hhc)
      ha hb
  have hpt : ∀ x : R2, Pt p a b x ^ 2 + Qt p a b k x ^ 2 =
      (fun s => p.g2 s ^ 2 / a ^ 4) (x 0 / a) * (fun t => p.g t ^ 2) (x 1 / b) +
      (fun s => 2 * (p.g2 s * p.g s) / (a ^ 2 * b ^ 2)) (x 0 / a) * (fun t => p.g t * p.g2 t) (x 1 / b) +
      (fun s => p.g s ^ 2) (x 0 / a) * (fun t => p.g2 t ^ 2 / b ^ 4) (x 1 / b) +
      (fun s => 4 * k ^ 2 * p.g1 s ^ 2 / a ^ 2) (x 0 / a) * (fun t => p.g t ^ 2) (x 1 / b) := by
    intro x
    unfold Pt Qt
    field_simp
    ring
  simp_rw [hpt]
  have c2 : Continuous fun s => p.g2 s ^ 2 / a ^ 4 := (p.continuous_g2.pow 2).div_const _
  have c0 : Continuous fun t => p.g t ^ 2 := p.continuous_g.pow 2
  have c20 : Continuous fun s => 2 * (p.g2 s * p.g s) / (a ^ 2 * b ^ 2) :=
    (continuous_const.mul (p.continuous_g2.mul p.continuous_g)).div_const _
  have c02 : Continuous fun t => p.g t * p.g2 t := p.continuous_g.mul p.continuous_g2
  have c2b : Continuous fun t => p.g2 t ^ 2 / b ^ 4 := (p.continuous_g2.pow 2).div_const _
  have c1 : Continuous fun s => 4 * k ^ 2 * p.g1 s ^ 2 / a ^ 2 :=
    (continuous_const.mul (p.continuous_g1.pow 2)).div_const _
  have s2 : HasCompactSupport fun s => p.g2 s ^ 2 / a ^ 4 :=
    p.hasCompactSupport_g2.comp_left (g := fun x : ℝ => x ^ 2 / a ^ 4) (by simp)
  have s0 : HasCompactSupport fun t => p.g t ^ 2 :=
    p.hasCompactSupport_g.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have s20 : HasCompactSupport fun s => 2 * (p.g2 s * p.g s) / (a ^ 2 * b ^ 2) := by
    have : HasCompactSupport fun s => p.g2 s * p.g s := p.hasCompactSupport_g.mul_left
    exact this.comp_left (g := fun x : ℝ => 2 * x / (a ^ 2 * b ^ 2)) (by simp)
  have s02 : HasCompactSupport fun t => p.g t * p.g2 t := p.hasCompactSupport_g2.mul_left
  have s2b : HasCompactSupport fun t => p.g2 t ^ 2 / b ^ 4 :=
    p.hasCompactSupport_g2.comp_left (g := fun x : ℝ => x ^ 2 / b ^ 4) (by simp)
  have s1 : HasCompactSupport fun s => 4 * k ^ 2 * p.g1 s ^ 2 / a ^ 2 :=
    p.hasCompactSupport_g1.comp_left (g := fun x : ℝ => 4 * k ^ 2 * x ^ 2 / a ^ 2) (by simp)
  have h1 := hint c2 s2 c0 s0
  have h2 := hint c20 s20 c02 s02
  have h3 := hint c0 s0 c2b s2b
  have h4 := hint c1 s1 c0 s0
  have h12 : Integrable fun x : R2 =>
      p.g2 (x 0 / a) ^ 2 / a ^ 4 * p.g (x 1 / b) ^ 2 +
        2 * (p.g2 (x 0 / a) * p.g (x 0 / a)) / (a ^ 2 * b ^ 2) * (p.g (x 1 / b) * p.g2 (x 1 / b)) :=
    h1.add h2
  have h123 : Integrable fun x : R2 =>
      p.g2 (x 0 / a) ^ 2 / a ^ 4 * p.g (x 1 / b) ^ 2 +
        2 * (p.g2 (x 0 / a) * p.g (x 0 / a)) / (a ^ 2 * b ^ 2) * (p.g (x 1 / b) * p.g2 (x 1 / b)) +
        p.g (x 0 / a) ^ 2 * (p.g2 (x 1 / b) ^ 2 / b ^ 4) :=
    h12.add h3
  rw [integral_const_mul, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_scaled_prod (f := fun s => p.g2 s ^ 2 / a ^ 4) (h := fun t => p.g t ^ 2) ha hb,
    integral_scaled_prod (f := fun s => 2 * (p.g2 s * p.g s) / (a ^ 2 * b ^ 2))
      (h := fun t => p.g t * p.g2 t) ha hb,
    integral_scaled_prod (f := fun s => p.g s ^ 2) (h := fun t => p.g2 t ^ 2 / b ^ 4) ha hb,
    integral_scaled_prod (f := fun s => 4 * k ^ 2 * p.g1 s ^ 2 / a ^ 2) (h := fun t => p.g t ^ 2)
      ha hb]
  unfold Profile.I0 Profile.I1 Profile.I2 Profile.I20
  simp only [integral_div, integral_const_mul]
  have hI20 : ∫ t, p.g t * p.g2 t = ∫ s, p.g2 s * p.g s := by
    congr 1
    funext t
    ring
  rw [hI20]
  field_simp

theorem integral_trial_pow (A k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∫ x, ‖trial p A a b k x‖ ^ n = |A| ^ n * ((a * ∫ s, p.g s ^ n) * (b * ∫ t, p.g t ^ n)) := by
  simp_rw [norm_trial p, mul_pow]
  rw [integral_const_mul, integral_scaled_prod (f := fun s => p.g s ^ n) (h := fun t => p.g t ^ n) ha hb]

theorem integral_trial_sq (A k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, ‖trial p A a b k x‖ ^ 2 = A ^ 2 * (a * b) * p.I0 ^ 2 := by
  rw [integral_trial_pow p A k ha hb 2, sq_abs, Profile.I0]
  ring

theorem integral_trial_four (A k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, ‖trial p A a b k x‖ ^ 4 = A ^ 4 * (a * b) * p.I4 ^ 2 := by
  rw [integral_trial_pow p A k ha hb 4, Profile.I4,
    show |A| ^ 4 = A ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
  ring

theorem integral_trial_six (A k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, ‖trial p A a b k x‖ ^ 6 = A ^ 6 * (a * b) * p.I6 ^ 2 := by
  rw [integral_trial_pow p A k ha hb 6, Profile.I6,
    show |A| ^ 6 = A ^ 6 by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]]
  ring

theorem hasCompactSupport_trial (A k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasCompactSupport (trial p A a b k) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) (p.R * a + p.R * b)) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hnorm : ‖x‖ ≤ |x 0| + |x 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rw [Real.sqrt_le_left (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)), sq_abs (x 0), sq_abs (x 1)]
  by_cases h0 : p.R * a < |x 0|
  · have : p.g (x 0 / a) = 0 := p.hR _ (by
      rw [abs_div, abs_of_pos ha, lt_div_iff₀ ha]
      linarith)
    simp [trial, Gc, this]
  · have h1 : p.R * b < |x 1| := by
      push_neg at h0
      linarith
    have : p.g (x 1 / b) = 0 := p.hR _ (by
      rw [abs_div, abs_of_pos hb, lt_div_iff₀ hb]
      linarith)
    simp [trial, this]

/-- The trial as a Schwartz function. -/
noncomputable def trialS (A a b k : ℝ) (ha : 0 < a) (hb : 0 < b) : SchwartzMap R2 ℂ :=
  Sobolev.schwartzOfCompact (trial p A a b k) (contDiff_trial p A a b k)
    (hasCompactSupport_trial p A k ha hb)

/-- The trial as an element of `H²(ℝ²)`. -/
noncomputable def trialH (A a b k : ℝ) (ha : 0 < a) (hb : 0 < b) : Sobolev.H2 2 :=
  Sobolev.H2.ofSchwartz (trialS p A a b k ha hb)

theorem coe_trialS (A a b k : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ⇑(trialS p A a b k ha hb) = trial p A a b k := rfl

theorem integral_val_pow (A a b k : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∫ x, ‖(trialH p A a b k ha hb).val x‖ ^ n = ∫ x, ‖trial p A a b k x‖ ^ n := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 (trialS p A a b k ha hb)] with x hx
  simp only [trialH, ofSchwartz]
  rw [hx, coe_trialS p]

theorem M_trialH (A a b k : ℝ) (ha : 0 < a) (hb : 0 < b) :
    M (trialH p A a b k ha hb) = A ^ 2 * (a * b) * p.I0 ^ 2 := by
  rw [M_eq_integral, integral_val_pow p, integral_trial_sq p A k ha hb]

theorem kinetic_trialH (A a b k : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ‖(trialH p A a b k ha hb).lap + ((k ^ 2 : ℝ) : ℂ) • (trialH p A a b k ha hb).val‖ ^ 2 =
      A ^ 2 * (a * b) * (p.I2 * p.I0 / a ^ 4 + 2 * p.I20 ^ 2 / (a ^ 2 * b ^ 2) + p.I0 * p.I2 / b ^ 4 +
        4 * k ^ 2 * p.I1 * p.I0 / a ^ 2) := by
  simp only [trialH, ofSchwartz]
  rw [← map_smul, ← map_add, norm_toL2_sq, ← integral_shift_trial p A k ha hb]
  congr 1
  funext x
  rw [SchwartzMap.add_apply, SchwartzMap.smul_apply, lapS_apply, coe_trialS p, smul_eq_mul]

theorem energy_trialH (β γ A a b k : ℝ) (ha : 0 < a) (hb : 0 < b) :
    energy β γ k (trialH p A a b k ha hb) =
      A ^ 2 * (a * b) * (p.I2 * p.I0 / a ^ 4 + 2 * p.I20 ^ 2 / (a ^ 2 * b ^ 2) + p.I0 * p.I2 / b ^ 4 +
        4 * k ^ 2 * p.I1 * p.I0 / a ^ 2) - β / 2 * (A ^ 4 * (a * b) * p.I4 ^ 2) +
        γ / 3 * (A ^ 6 * (a * b) * p.I6 ^ 2) := by
  rw [energy, kinetic_trialH p, Q, S, integral_val_pow p, integral_val_pow p,
    integral_trial_four p A k ha hb, integral_trial_six p A k ha hb]


end ReyesMath.Carrier
