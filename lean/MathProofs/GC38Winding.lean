import MathProofs.FourierLeakageWellPosed

/-!
# GC38: winding numbers of nonvanishing solutions

For classical solutions of the cubic–quintic fourth-order Schrödinger equation on `𝕋^d` the winding
number along each fundamental cycle is an integer and is conserved on every time interval on which
the solution does not vanish (`winding_conserved`).  It is not conserved through zeros: for all
`κ, β, γ` there is a classical solution that is nonvanishing at two times with different winding
numbers, so it vanishes in between (`winding_changes`).
-/

open Filter Topology Set MeasureTheory
namespace ReyesMath.GC38
open FourierLeakage

/-! ### Winding numbers of loops -/

/-- The winding number `(2πi)⁻¹ ∫₀^{2π} f'/f` of a loop. -/
noncomputable def windC (f : ℝ → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), deriv f s / f s

theorem two_pi_pos' : (0 : ℝ) < 2 * Real.pi := by positivity

theorem two_pi_I_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [this]

theorem cont_logDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hne : ∀ s, f s ≠ 0) :
    Continuous fun s => deriv f s / f s :=
  (hf.continuous_deriv le_rfl).div hf.continuous hne

/-- The winding number of a nonvanishing `C¹` loop is an integer. -/
theorem windC_int {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hper : f (2 * Real.pi) = f 0)
    (hne : ∀ s, f s ≠ 0) : ∃ n : ℤ, windC f = n := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℂ, Φ = fun x => ∫ s in (0 : ℝ)..x, deriv f s / f s := ⟨_, rfl⟩
  have hc := cont_logDeriv hf hne
  have hd : ∀ x, HasDerivAt Φ (deriv f x / f x) x := fun x => by
    rw [hΦ]
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hfd : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    (hf.differentiable le_rfl x).hasDerivAt
  have hconst : ∀ x, f x * Complex.exp (-Φ x) = f 0 * Complex.exp (-Φ 0) := by
    intro x
    refine is_const_of_deriv_eq_zero (f := fun x => f x * Complex.exp (-Φ x)) (𝕜 := ℝ)
      (fun y => ((hfd y).mul (hd y).neg.cexp).differentiableAt) (fun y => ?_) x 0
    have h1 : HasDerivAt (fun x => f x * Complex.exp (-Φ x))
        (deriv f y * Complex.exp (-Φ y) + f y * (Complex.exp (-Φ y) * -(deriv f y / f y))) y :=
      (hfd y).mul (hd y).neg.cexp
    rw [h1.deriv]
    have := hne y
    field_simp
    ring
  have h0 : Φ 0 = 0 := by rw [hΦ]; simp
  have h1 := hconst (2 * Real.pi)
  rw [hper, h0, neg_zero, Complex.exp_zero, mul_one] at h1
  have h2 : Complex.exp (-Φ (2 * Real.pi)) = 1 := by
    have := hne 0
    exact mul_left_cancel₀ this (by rw [h1, mul_one])
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
  refine ⟨-n, ?_⟩
  have h3 : windC f = (2 * Real.pi * Complex.I)⁻¹ * Φ (2 * Real.pi) := by rw [hΦ]; rfl
  rw [h3, show Φ (2 * Real.pi) = -((n : ℂ) * (2 * Real.pi * Complex.I)) by rw [← hn, neg_neg]]
  have := two_pi_I_ne
  push_cast
  field_simp

/-- Two loops with `Re (f/g) > 0` have the same winding number. -/
theorem windC_eq_of_re_pos {f g : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hpf : f (2 * Real.pi) = f 0) (hpg : g (2 * Real.pi) = g 0) (hnf : ∀ s, f s ≠ 0)
    (hng : ∀ s, g s ≠ 0) (h : ∀ s ∈ Icc 0 (2 * Real.pi), 0 < (f s / g s).re) :
    windC f = windC g := by
  have hcf := cont_logDeriv hf hnf
  have hcg := cont_logDeriv hg hng
  have hd : ∀ s ∈ uIcc 0 (2 * Real.pi), HasDerivAt (fun s => Complex.log (f s / g s))
      (deriv f s / f s - deriv g s / g s) s := by
    intro s hs
    rw [uIcc_of_le two_pi_pos'.le] at hs
    have h1 := ((hf.differentiable le_rfl s).hasDerivAt).div ((hg.differentiable le_rfl s).hasDerivAt)
      (hng s)
    have h2 := h1.clog_real (Or.inl (h s hs))
    have e : deriv f s / f s - deriv g s / g s =
        (deriv f s * g s - f s * deriv g s) / g s ^ 2 / (f s / g s) := by
      have := hnf s
      have := hng s
      field_simp
    rw [e]
    exact h2
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hcf.sub hcg).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _),
    hpf, hpg, sub_self, sub_eq_zero] at h3
  rw [windC, windC, h3]

theorem re_div_pos_of_close {z w : ℂ} (h : ‖z - w‖ < ‖w‖) : 0 < (z / w).re := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    linarith [norm_nonneg (z - 0)]
  have h1 : ‖z / w - 1‖ < 1 := by
    rw [show z / w - 1 = (z - w) / w by field_simp, norm_div, div_lt_one (norm_pos_iff.2 hw)]
    exact h
  have h2 := (abs_le.1 ((Complex.abs_re_le_norm (z / w - 1)))).1
  rw [Complex.sub_re, Complex.one_re] at h2
  linarith

theorem windC_const (c : ℂ) : windC (fun _ => c) = 0 := by simp [windC]

theorem windC_mode (A : ℂ) (hA : A ≠ 0) (j : ℤ) :
    windC (fun s => A * Complex.exp ((((j : ℝ) * s : ℝ) : ℂ) * Complex.I)) = j := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => A * Complex.exp ((((j : ℝ) * s : ℝ) : ℂ) * Complex.I))
      (A * Complex.exp ((((j : ℝ) * s : ℝ) : ℂ) * Complex.I) * ((j : ℂ) * Complex.I)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (((j : ℝ) * s : ℝ) : ℂ) * Complex.I) ((j : ℂ) * Complex.I) s := by
      have h2 : HasDerivAt (fun s : ℝ => (((j : ℝ) * s : ℝ) : ℂ)) ((j : ℂ)) s := by
        have := ((hasDerivAt_id s).const_mul (j : ℝ)).ofReal_comp
        simpa using this
      exact h2.mul_const _
    have := (h1.cexp).const_mul A
    rw [mul_assoc]
    exact this
  have h2 : ∀ s : ℝ, deriv (fun s : ℝ => A * Complex.exp ((((j : ℝ) * s : ℝ) : ℂ) * Complex.I)) s /
      (A * Complex.exp ((((j : ℝ) * s : ℝ) : ℂ) * Complex.I)) = (j : ℂ) * Complex.I := fun s => by
    rw [(hd s).deriv, mul_div_assoc, mul_comm, div_mul_cancel₀]
    exact mul_ne_zero hA (Complex.exp_ne_zero _)
  rw [windC]
  simp_rw [h2]
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have := two_pi_I_ne
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [Complex.I_ne_zero]

/-! ### Winding numbers of fields -/

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The `i`-th fundamental cycle through `x`. -/
noncomputable def cyc (i : Fin d) (x : Rd) (s : ℝ) : Rd := x + s • EuclideanSpace.single i 1

/-- The winding number of `f` along the `i`-th fundamental cycle through `x`. -/
noncomputable def wind (i : Fin d) (f : Rd → ℂ) (x : Rd) : ℂ := windC fun s => f (cyc i x s)

theorem contDiff_cyc (i : Fin d) (x : Rd) : ContDiff ℝ ⊤ (cyc i x) := by unfold cyc; fun_prop

theorem contDiff_loop {f : Rd → ℂ} (hf : ContDiff ℝ 1 f) (i : Fin d) (x : Rd) :
    ContDiff ℝ 1 fun s => f (cyc i x s) := hf.comp ((contDiff_cyc i x).of_le le_top)

theorem loop_per {f : Rd → ℂ} (hp : IsPeriodic f) (i : Fin d) (x : Rd) :
    f (cyc i x (2 * Real.pi)) = f (cyc i x 0) := by
  simp only [cyc, zero_smul, add_zero]
  exact hp x i

/-- The winding number of a nonvanishing periodic `C¹` field is an integer. -/
theorem wind_int {f : Rd → ℂ} (hf : ContDiff ℝ 1 f) (hp : IsPeriodic f) (hne : ∀ x, f x ≠ 0)
    (i : Fin d) (x : Rd) : ∃ n : ℤ, wind i f x = n :=
  windC_int (contDiff_loop hf i x) (loop_per hp i x) fun _ => hne _

/-- **GC38 (conservation).** On every time interval on which a classical solution does not vanish,
the winding numbers along the fundamental cycles are constant. -/
theorem winding_conserved {κ β γ τ : ℝ} {u : ℝ → Rd → ℂ} (hu : IsClassicalSolution κ β γ τ u)
    {t₀ t₁ : ℝ} (h0 : -τ < t₀) (h1 : t₁ < τ) (hne : ∀ t ∈ Icc t₀ t₁, ∀ x, u t x ≠ 0) (i : Fin d)
    (x : Rd) {t : ℝ} (ht : t ∈ Icc t₀ t₁) : wind i (u t) x = wind i (u t₀) x := by
  have hsub : ∀ t ∈ Icc t₀ t₁, t ∈ Ioo (-τ) τ := fun t ht => ⟨h0.trans_le ht.1, ht.2.trans_lt h1⟩
  have hsm : ∀ t ∈ Icc t₀ t₁, ContDiff ℝ 1 (u t) := fun t ht =>
    (hu.smooth t (hsub t ht)).of_le (by norm_num)
  have hlc : IsLocallyConstant fun t : Icc t₀ t₁ => wind i (u t) x := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have hev : ∀ᶠ t' in 𝓝 (t : ℝ), ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖u t' (cyc i x s) - u t (cyc i x s)‖ < ‖u t (cyc i x s)‖ := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
      have h2 : ContinuousAt (fun p : ℝ × Rd => u p.1 p.2) ((t : ℝ), cyc i x s) :=
        hu.cont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hsub t t.2, mem_univ _⟩)
      have h3 : Continuous fun p : ℝ × ℝ => (p.1, cyc i x p.2) :=
        continuous_fst.prodMk ((contDiff_cyc i x).continuous.comp continuous_snd)
      have h6 : ContinuousAt (fun p : ℝ × ℝ => u p.1 (cyc i x p.2)) ((t : ℝ), s) :=
        ContinuousAt.comp_of_eq (f := fun p : ℝ × ℝ => (p.1, cyc i x p.2)) h2 h3.continuousAt rfl
      have h4 : ContinuousAt (fun p : ℝ × ℝ => u t (cyc i x p.2)) ((t : ℝ), s) :=
        ((hsm t t.2).continuous.comp ((contDiff_cyc i x).continuous.comp continuous_snd)).continuousAt
      refine (h6.sub h4).norm.eventually_lt h4.norm ?_
      simp only [sub_self, norm_zero]
      exact norm_pos_iff.2 (hne t t.2 _)
    filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with t' ht'
    exact windC_eq_of_re_pos (contDiff_loop (hsm t' t'.2) i x) (contDiff_loop (hsm t t.2) i x)
      (loop_per (hu.isPeriodic t') i x) (loop_per (hu.isPeriodic t) i x) (fun _ => hne t' t'.2 _)
      (fun _ => hne t t.2 _) fun s hs => re_div_pos_of_close (ht' s hs)
  haveI : PreconnectedSpace (Icc t₀ t₁) := Subtype.preconnectedSpace isPreconnected_Icc
  have hle : t₀ ≤ t₁ := ht.1.trans ht.2
  exact hlc.apply_eq_of_isPreconnected isPreconnected_univ (x := ⟨t, ht⟩)
    (y := ⟨t₀, left_mem_Icc.2 hle⟩) (mem_univ _) (mem_univ _)

/-! ### Small solutions on long time intervals -/

/-- Small data exist for a prescribed time and stay close to their initial value in the interaction
picture. -/
theorem exists_small_solution (κ β γ : ℝ) {S a : ℝ} (hS : 0 < S) (ha : 0 < a) (b₀ : Xs d)
    (hsmall : (|β| * (‖b₀‖ + a) ^ 3 + |γ| * (‖b₀‖ + a) ^ 5) * S ≤ a) :
    ∃ α : ℝ → Xs d, α 0 = b₀ ∧ (∀ t ∈ Ioo (-S) S, HasDerivAt α (vf κ β γ t (α t)) t) ∧
      ∀ t, ‖α t - b₀‖ ≤ a := by
  obtain ⟨R, hR⟩ : ∃ R, R = ‖b₀‖ + a := ⟨_, rfl⟩
  rw [← hR] at hsmall
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨Lc, hLc⟩ : ∃ Lc, Lc = 3 * |β| * R ^ 2 + 5 * |γ| * R ^ 4 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = |β| * R ^ 3 + |γ| * R ^ 5 := ⟨_, rfl⟩
  have hLc0 : 0 ≤ Lc := by rw [hLc]; positivity
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hball : ∀ b ∈ Metric.closedBall b₀ a, ‖b‖ ≤ R := fun b hb => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hb
    linarith [norm_sub_norm_le b b₀]
  have ht0 : (0 : ℝ) ∈ Icc (-S) S := ⟨by linarith, hS.le⟩
  have hPL : IsPicardLindelof (vf κ β γ) (tmin := -S) (tmax := S) ⟨0, ht0⟩ b₀ a.toNNReal 0
      M.toNNReal Lc.toNNReal := by
    have hac : ((a.toNNReal : NNReal) : ℝ) = a := Real.coe_toNNReal _ ha.le
    refine ⟨fun t _ => ?_, fun b _ => (continuous_vf κ β γ b).continuousOn, fun t _ b hb => ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [hac] at hx hy
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLc0, hLc]
      exact dist_vf_le κ β γ t (hball x hx) (hball y hy)
    · rw [hac] at hb
      rw [Real.coe_toNNReal _ hM0]
      have hb := hball b hb
      have hb0 := norm_nonneg b
      calc ‖vf κ β γ t b‖ ≤ |β| * ‖b‖ ^ 3 + |γ| * ‖b‖ ^ 5 := norm_vf_le κ β γ t b
        _ ≤ M := by rw [hM]; gcongr
    · rw [Real.coe_toNNReal _ hM0, hac]
      simp only [NNReal.coe_zero, sub_zero, sub_neg_eq_add, zero_add, max_self]
      rw [hM]; exact hsmall
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self le_rfl)
  have hmem : ∀ t, ‖α.compProj t - b₀‖ ≤ a := fun t => by
    have := α.compProj_mem_closedBall hPL.mul_max_le (t := t)
    rwa [Metric.mem_closedBall, dist_eq_norm, Real.coe_toNNReal _ ha.le] at this
  have hderiv : ∀ t ∈ Icc (-S) S, HasDerivWithinAt α.compProj (vf κ β γ t (α.compProj t))
      (Icc (-S) S) t := by
    intro t ht
    apply (ODE.hasDerivWithinAt_picard_Icc ht0 hPL.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ ht' => α.compProj_mem_closedBall hPL.mul_max_le)
      b₀ ht).congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  refine ⟨α.compProj, ?_, fun t ht => ?_, hmem⟩
  · have h1 := ODE.FunSpace.compProj_of_mem (α := α) ht0
    rw [h1, ← hα, ODE.FunSpace.next_apply]
    simp [ODE.picard]
  · exact (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-! ### A solution whose winding number changes -/

theorem key1 {z : ℂ} (hz : ‖z‖ = 1) :
    3 / 8 ≤ ((1 + 3 / 2 * z + (starRingEnd ℂ) z) / z).re := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at this
    linarith
  have h2 : (1 + 3 / 2 * z + (starRingEnd ℂ) z) / z =
      (1 + 3 / 2 * z + (starRingEnd ℂ) z) * (starRingEnd ℂ) z := by
    rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
    simp
  have h3 : ((1 + 3 / 2 * z + (starRingEnd ℂ) z) * (starRingEnd ℂ) z).re =
      z.re + 3 / 2 * (z.re ^ 2 + z.im ^ 2) + z.re ^ 2 - z.im ^ 2 := by
    simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im]
    ring
  rw [h2, h3, h1]
  nlinarith [sq_nonneg (z.re + 1 / 4)]

theorem key2 {z σ : ℂ} (hz : ‖z‖ = 1) (hσ : σ = Complex.I ∨ σ = -Complex.I) :
    1 / 2 ≤ ((σ + 3 / 2 * z + (starRingEnd ℂ) z) / σ).re := by
  have h1 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz.le)
  rcases hσ with rfl | rfl
  · have : ((Complex.I + 3 / 2 * z + (starRingEnd ℂ) z) / Complex.I).re = 1 + z.im / 2 := by
      rw [div_eq_mul_inv, Complex.inv_I]
      simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im]
      ring
    rw [this]; linarith [h1.1]
  · have : ((-Complex.I + 3 / 2 * z + (starRingEnd ℂ) z) / -Complex.I).re = 1 - z.im / 2 := by
      rw [div_eq_mul_inv, inv_neg, Complex.inv_I]
      simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im]
      ring
    rw [this]; linarith [h1.2]

theorem nsq_single (i : Fin d) (j : ℤ) : nsq (Pi.single i j : Fin d → ℤ) = (j : ℝ) ^ 2 := by
  rw [nsq, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

theorem nsq_neg' (n : Fin d → ℤ) : nsq (-n) = nsq n := by simp [nsq]

theorem E_single_cyc (i : Fin d) (j : ℤ) (s : ℝ) :
    E (Pi.single i j : Fin d → ℤ) (cyc i 0 s) =
      Complex.exp ((((j : ℝ) * s : ℝ) : ℂ) * Complex.I) := by
  have h1 : inner ℝ (freq (Pi.single i j : Fin d → ℤ)) (cyc i 0 s) = (j : ℝ) * s := by
    rw [cyc, zero_add, inner_smul_right, real_inner_comm, EuclideanSpace.inner_single_left]
    simp
    ring
  rw [E, h1]

/-- The three-mode datum. -/
noncomputable def c3 (n m : Fin d → ℤ) : ℂ := if m = 0 then 1 else if m = n then 3 / 2 else 1

theorem ser_ph_three (κ t : ℝ) (ε : ℂ) {n : Fin d → ℤ} (hn : n ≠ 0) (x : Rd) :
    ser (ph κ t (ε • trigCoeff {0, n, -n} (c3 n))) x =
      ε * (Complex.exp (-((omg κ (0 : Fin d → ℤ) * t : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-((omg κ n * t : ℝ) : ℂ) * Complex.I) *
          (3 / 2 * E n x + (starRingEnd ℂ) (E n x))) := by
  have hnn : n ≠ -n := fun h => hn (by
    funext j
    have := congrFun h j
    simp only [Pi.neg_apply] at this
    simp only [Pi.zero_apply]
    omega)
  have hn' : -n ≠ 0 := neg_ne_zero.2 hn
  have h1 : ph κ t (trigCoeff {0, n, -n} (c3 n)) = trigCoeff {0, n, -n}
      (fun m => Complex.exp (-((omg κ m * t : ℝ) : ℂ) * Complex.I) * c3 n m) := by
    funext m
    simp only [ph, trigCoeff]
    split_ifs <;> simp
  have hom : omg κ (-n) = omg κ n := by rw [omg, omg, nsq_neg']
  rw [ph_smul, ser_smul, h1, ser_trigCoeff, trig, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · simp only [c3, if_true, if_neg hn, if_neg hn', if_neg hnn.symm, hom, E_zero_freq, E_neg]
    ring
  · simpa using hnn
  · simp [Ne.symm hn, hn]

/-- **GC38 (change through a zero).** For all `κ, β, γ` and every fundamental cycle there is a
classical solution that does not vanish at the times `0` and `T`, has different winding numbers
there, and therefore vanishes at some intermediate time. -/
theorem winding_changes (κ β γ : ℝ) (i : Fin d) :
    ∃ (τ T : ℝ) (u : ℝ → Rd → ℂ), 0 < T ∧ T < τ ∧ IsClassicalSolution κ β γ τ u ∧
      (∀ x, u 0 x ≠ 0) ∧ (∀ x, u T x ≠ 0) ∧ wind i (u T) 0 = 0 ∧ wind i (u 0) 0 ≠ 0 ∧
      ∃ t ∈ Ioo 0 T, ∃ x, u t x = 0 := by
  obtain ⟨j, hj0, hj⟩ : ∃ j : ℤ, 0 < j ∧ (j : ℝ) ^ 2 ≠ 2 * κ ^ 2 := by
    by_cases h : (1 : ℝ) = 2 * κ ^ 2
    · refine ⟨2, by norm_num, ?_⟩
      rw [← h]; norm_num
    · exact ⟨1, one_pos, by simpa using h⟩
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  obtain ⟨n, hn⟩ : ∃ n : Fin d → ℤ, n = Pi.single i j := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := by
    rw [hn]
    intro h
    have := congrFun h i
    simp at this
    omega
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = omg κ n - omg κ (0 : Fin d → ℤ) := ⟨_, rfl⟩
  have hδ0 : δ ≠ 0 := by
    have e : δ = (j : ℝ) ^ 2 * ((j : ℝ) ^ 2 - 2 * κ ^ 2) := by
      rw [hδ, omg, omg, hn, nsq_single]
      have : nsq (0 : Fin d → ℤ) = 0 := by simp [nsq]
      rw [this]; ring
    rw [e]
    exact mul_ne_zero (by positivity) (sub_ne_zero.2 hj)
  obtain ⟨T, hT⟩ : ∃ T, T = Real.pi / (2 * |δ|) := ⟨_, rfl⟩
  have hδa : 0 < |δ| := abs_pos.2 hδ0
  have hTpos : 0 < T := by rw [hT]; positivity
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = trigCoeff {0, n, -n} (c3 n) := ⟨_, rfl⟩
  have hW0 : WS a0 := by rw [ha0]; exact WS_trigCoeff _ _
  obtain ⟨W, hW⟩ : ∃ W, W = wn a0 := ⟨_, rfl⟩
  have hWn : 0 ≤ W := hW ▸ wn_nonneg _
  obtain ⟨K, hK⟩ : ∃ K, K = (|β| * (W + 1 / 8) ^ 3 + |γ| * (W + 1 / 8) ^ 5) * (2 * T) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (1 + 8 * K) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have hεK : ε * K ≤ 1 / 8 := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Xs d, b₀ = enc ((ε : ℂ) • a0) (hW0.smul _) := ⟨_, rfl⟩
  have hnb : ‖b₀‖ = ε * W := by
    rw [hb₀, norm_enc, wn_smul, Complex.norm_real, Real.norm_of_nonneg hεpos.le, hW]
  have hdb : dec b₀ = (ε : ℂ) • a0 := by rw [hb₀, dec_enc]
  have hsm : (|β| * (‖b₀‖ + ε / 8) ^ 3 + |γ| * (‖b₀‖ + ε / 8) ^ 5) * (2 * T) ≤ ε / 8 := by
    have e : ‖b₀‖ + ε / 8 = ε * (W + 1 / 8) := by rw [hnb]; ring
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hε5 : ε ^ 5 ≤ ε ^ 2 := pow_le_pow_of_le_one hεpos.le hε1 (by norm_num)
    have hε3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hεpos.le hε1 (by norm_num)
    rw [e, mul_pow, mul_pow]
    calc (|β| * (ε ^ 3 * (W + 1 / 8) ^ 3) + |γ| * (ε ^ 5 * (W + 1 / 8) ^ 5)) * (2 * T)
        ≤ (|β| * (ε ^ 2 * (W + 1 / 8) ^ 3) + |γ| * (ε ^ 2 * (W + 1 / 8) ^ 5)) * (2 * T) := by
          gcongr
      _ = ε * (ε * K) := by rw [hK]; ring
      _ ≤ ε * (1 / 8) := by gcongr
      _ = ε / 8 := by ring
  obtain ⟨α, hα0, hα, hαb⟩ := exists_small_solution κ β γ (S := 2 * T) (a := ε / 8)
    (by positivity) (by positivity) b₀ hsm
  have hu := isClassicalSolution_of_ode κ β γ (by positivity : 0 < 2 * T) hα
  obtain ⟨u, hudef⟩ : ∃ u : ℝ → Rd → ℂ, u = fun t x => ser (uhat κ α t) x := ⟨_, rfl⟩
  rw [← hudef] at hu
  have hz1 : ∀ x, ‖E n x‖ = 1 := norm_E n
  obtain ⟨e1, he1⟩ : ∃ e1, e1 = Complex.exp (-((omg κ n * T : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have he1n : ‖e1‖ = 1 := by rw [he1]; exact norm_cexp_neg_real_mul_I _
  have he10 : e1 ≠ 0 := by rw [he1]; exact Complex.exp_ne_zero _
  have hεC : (ε : ℂ) ≠ 0 := by exact_mod_cast hεpos.ne'
  -- the datum
  have hu0 : ∀ x, u 0 x = ε * (1 + 3 / 2 * E n x + (starRingEnd ℂ) (E n x)) := by
    intro x
    rw [hudef]
    simp only [uhat, hα0, hdb]
    rw [ha0, ser_ph_three κ 0 _ hn0]
    simp only [mul_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul]
    ring
  -- the phase at time `T`
  obtain ⟨σ, hσ, hσe⟩ : ∃ σ : ℂ, (σ = Complex.I ∨ σ = -Complex.I) ∧
      Complex.exp (-((omg κ (0 : Fin d → ℤ) * T : ℝ) : ℂ) * Complex.I) = e1 * σ := by
    have hexp : Complex.exp (-((omg κ (0 : Fin d → ℤ) * T : ℝ) : ℂ) * Complex.I) =
        e1 * Complex.exp (((δ * T : ℝ) : ℂ) * Complex.I) := by
      rw [he1, ← Complex.exp_add, hδ]
      congr 1
      push_cast
      ring
    rcases lt_or_gt_of_ne hδ0 with h | h
    · refine ⟨-Complex.I, Or.inr rfl, ?_⟩
      have : δ * T = -(Real.pi / 2) := by
        rw [hT, abs_of_neg h]; field_simp
      rw [hexp, this]
      push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    · refine ⟨Complex.I, Or.inl rfl, ?_⟩
      have : δ * T = Real.pi / 2 := by
        rw [hT, abs_of_pos h]; field_simp
      rw [hexp, this]
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> simp [h]
  have hσn : ‖σ‖ = 1 := by rcases hσ with h | h <;> simp [h]
  have huT : ∀ x, 0 < (u T x / (ε * e1 * σ)).re := by
    intro x
    have h1 : ‖u T x - ε * (e1 * (σ + 3 / 2 * E n x + (starRingEnd ℂ) (E n x)))‖ ≤ ε / 8 := by
      have h2 := ser_ph_three κ T (ε : ℂ) hn0 x
      rw [hσe, ← he1, ← ha0, ← hdb] at h2
      have h3 : ε * (e1 * (σ + 3 / 2 * E n x + (starRingEnd ℂ) (E n x))) =
          ser (ph κ T (dec b₀)) x := by rw [h2]; ring
      rw [h3, hudef]
      simp only [uhat]
      rw [ser_sub (WS_ph (WS_dec _) κ T) (WS_ph (WS_dec _) κ T), ph_sub]
      refine (norm_ser_le (WS_ph ((WS_dec _).sub (WS_dec _)) κ T) x).trans ?_
      rw [wn_ph, ← dec_sub, wn_dec]
      exact hαb T
    have h4 : u T x / (ε * e1 * σ) = (σ + 3 / 2 * E n x + (starRingEnd ℂ) (E n x)) / σ +
        (u T x - ε * (e1 * (σ + 3 / 2 * E n x + (starRingEnd ℂ) (E n x)))) / (ε * e1 * σ) := by
      field_simp; ring
    have h5 := key2 (hz1 x) hσ
    have h6 : ‖(u T x - ε * (e1 * (σ + 3 / 2 * E n x + (starRingEnd ℂ) (E n x)))) /
        (ε * e1 * σ)‖ ≤ 1 / 8 := by
      rw [norm_div, norm_mul, norm_mul, he1n, hσn, Complex.norm_real,
        Real.norm_of_nonneg hεpos.le, mul_one, mul_one, div_le_iff₀ hεpos]
      linarith
    have h7 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h6)).1
    rw [h4, Complex.add_re]
    linarith
  have hneT : ∀ x, u T x ≠ 0 := fun x h => by
    have := huT x
    rw [h, zero_div] at this
    simp at this
  have hre0 : ∀ x, 0 < (u 0 x / (ε * E n x)).re := by
    intro x
    have hE : E n x ≠ 0 := fun h => by
      have := hz1 x
      rw [h, norm_zero] at this
      norm_num at this
    rw [hu0, mul_div_mul_left _ _ hεC]
    linarith [key1 (hz1 x)]
  have hne0 : ∀ x, u 0 x ≠ 0 := fun x h => by
    have := hre0 x
    rw [h, zero_div] at this
    simp at this
  have hmem0 : (0 : ℝ) ∈ Ioo (-(2 * T)) (2 * T) := ⟨by linarith, by linarith⟩
  have hmemT : T ∈ Ioo (-(2 * T)) (2 * T) := ⟨by linarith, by linarith⟩
  have hs0 : ContDiff ℝ 1 (u 0) := (hu.smooth 0 hmem0).of_le (by norm_num)
  have hsT : ContDiff ℝ 1 (u T) := (hu.smooth T hmemT).of_le (by norm_num)
  have hwT : wind i (u T) 0 = 0 := by
    rw [wind, ← windC_const (ε * e1 * σ)]
    exact windC_eq_of_re_pos (contDiff_loop hsT i 0) contDiff_const
      (loop_per (hu.isPeriodic T) i 0) rfl (fun _ => hneT _)
      (fun _ => mul_ne_zero (mul_ne_zero hεC he10) hσ0) fun s _ => huT _
  have hw0 : wind i (u 0) 0 = (j : ℂ) := by
    rw [wind, ← windC_mode (ε : ℂ) hεC j]
    have hexp2 : Complex.exp ((((j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨j, by push_cast; ring⟩
    refine windC_eq_of_re_pos (contDiff_loop hs0 i 0) ?_
      (loop_per (hu.isPeriodic 0) i 0) ?_ (fun _ => hne0 _)
      (fun _ => mul_ne_zero hεC (Complex.exp_ne_zero _)) fun s _ => ?_
    · refine contDiff_const.mul (Complex.contDiff_exp.comp ?_)
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
    · simp only [hexp2]; simp
    · have := hre0 (cyc i 0 s)
      rwa [hn, E_single_cyc] at this
  have hw0' : wind i (u 0) 0 ≠ 0 := by
    rw [hw0]; exact_mod_cast hj0.ne'
  refine ⟨2 * T, T, u, hTpos, by linarith, hu, hne0, hneT, hwT, hw0', ?_⟩
  by_contra hcon
  push_neg at hcon
  apply hw0'
  rw [← hwT]
  refine (winding_conserved hu (t₀ := 0) (t₁ := T) (by linarith) (by linarith) ?_ i 0
    (right_mem_Icc.2 hTpos.le)).symm
  intro t ht x
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; exact hne0 x
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · rw [h']; exact hneT x
  · exact hcon t ⟨h, h'⟩ x

end ReyesMath.GC38
