import MathProofs.GC03Scaling

/-!
# Loss of regularity for every weak energy solution

Main results, for `i u_t = (-Δ)^p u - β|u|^{r-1}u + γ|u|^{s-1}u` on `ℝ^d` with `1 < r < s`,
`γ > 0`, and any `β`:

* `loss_of_regularity`: below the critical index `s_c = d/2 - 2p/(s-1)`, arbitrarily small data
  in `H^{s₀}` have all weak energy solutions large in `H^σ` at arbitrarily short times, for an
  explicit range of `σ`, which contains some `σ < s₀`;
* `no_energy_space_bound`: for `s > 1 + 4p/(d-2p)` this holds for the energy regularity
  `σ = s₀ = p` itself.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The square of the `H^σ` norm, possibly infinite. -/
def Hs (σ : ℝ) (f : L2 d) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ σ * ‖fourierL2 f ξ‖ ^ 2)

/-! ### A bump profile -/

/-- The bump `exp(-1/(1-|x|²)_+)`, and its powers. -/
def bump (q : ℝ) (x : Rd) : ℝ := expNegInvGlue ((1 - ‖x‖ ^ 2) / q)

theorem bump_zero {q : ℝ} (hq : 0 < q) {x : Rd} (hx : 1 ≤ ‖x‖) : bump q x = 0 := by
  refine expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hq.le)
  nlinarith

theorem bump_pos {q : ℝ} (hq : 0 < q) {x : Rd} (hx : ‖x‖ < 1) : 0 < bump q x := by
  refine expNegInvGlue.pos_of_pos (div_pos ?_ hq)
  nlinarith [norm_nonneg x]

theorem contDiff_bump (q : ℝ) : ContDiff ℝ ∞ fun x : Rd => ((bump q x : ℝ) : ℂ) := by
  have h1 : ContDiff ℝ ∞ fun x : Rd => (1 - ‖x‖ ^ 2) / q :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const q
  exact Complex.ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp h1)

theorem cs_bump {q : ℝ} (hq : 0 < q) : HasCompactSupport fun x : Rd => ((bump q x : ℝ) : ℂ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Rd) 1) fun x hx => ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  rw [bump_zero hq hx.le, Complex.ofReal_zero]

/-- The bump and its power `s-1` form a profile. -/
def bumpProf {s : ℝ} (hs : 1 < s) : Prof d s where
  a := bump 1
  φ := schwartzOfCompact _ (contDiff_bump 1) (cs_bump one_pos)
  ψ := schwartzOfCompact _ (contDiff_bump (s - 1)) (cs_bump (by linarith))
  a0 x := expNegInvGlue.nonneg _
  hφ x := rfl
  hψ x := by
    rw [coe_schwartzOfCompact]
    congr 1
    rw [bump, bump, expNegInvGlue, expNegInvGlue, div_one]
    have h0 : 0 < s - 1 := by linarith
    by_cases h : 1 - ‖x‖ ^ 2 ≤ 0
    · rw [if_pos h, if_pos (div_nonpos_of_nonpos_of_nonneg h h0.le), Real.zero_rpow h0.ne']
    · have h1 := not_le.1 h
      rw [if_neg h, if_neg (not_le.2 (div_pos h1 h0)), ← Real.exp_mul, inv_div]
      congr 1; ring
  cφ := cs_bump one_pos
  cψ := cs_bump (by linarith)

theorem bumpProf_ne {s : ℝ} (hs : 1 < s) (i : Fin d) :
    toL2 (mulT (dS i (bumpProf (d := d) hs).ψ) (bumpProf hs).φ (bumpProf hs).cφ) ≠ 0 := by
  intro h
  have h0 : 0 < s - 1 := by linarith
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (bumpProf (d := d) hs).ψ := ⟨_, rfl⟩
  have h1 : ∀ x : Rd, dS i ψ x * (bumpProf hs).φ x = 0 := by
    have h2 := coeFn_toL2 (mulT (dS i (bumpProf (d := d) hs).ψ) (bumpProf hs).φ (bumpProf hs).cφ)
    rw [h] at h2
    have h3 := (Lp.coeFn_zero ℂ 2 (volume : Measure Rd)).symm.trans h2
    have h4 := Measure.eq_of_ae_eq h3 continuous_zero (SchwartzMap.continuous _)
    intro x
    rw [hψ]; exact (congrFun h4 x).symm
  have h2 : ∀ x : Rd, ‖x‖ < 1 → fderiv ℝ ψ x (ev i) = 0 := by
    intro x hx
    have h3 := (mul_eq_zero.1 (h1 x)).resolve_right (by
      have : (bumpProf hs).φ x = ((bump 1 x : ℝ) : ℂ) := rfl
      rw [this]
      exact Complex.ofReal_ne_zero.2 (bump_pos one_pos hx).ne')
    exact h3
  have hn : ∀ t : ℝ, ‖t • (ev i : Rd)‖ = |t| := fun t => by
    rw [norm_smul, ev, EuclideanSpace.norm_single]; simp
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, ψ (t • ev i) = ψ ((0 : ℝ) • ev i) := by
    refine constant_of_has_deriv_right_zero (f := fun t : ℝ => ψ (t • ev i)) ?_ ?_
    · exact (ψ.continuous.comp (by fun_prop)).continuousOn
    · intro t ht
      have h4 := ((ψ.differentiable (t • ev i)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const (ev i : Rd))
      rw [one_smul, h2 _ (by rw [hn, abs_of_nonneg ht.1]; exact ht.2)] at h4
      exact h4.hasDerivWithinAt
  have h4 := h3 1 ⟨zero_le_one, le_rfl⟩
  have e : ∀ x, ψ x = ((bump (s - 1) x : ℝ) : ℂ) := fun x => by rw [hψ]; rfl
  rw [e, e, bump_zero h0 (by rw [hn]; simp), Complex.ofReal_inj] at h4
  exact (bump_pos h0 (by rw [hn]; simp)).ne h4

/-! ### Sobolev norms -/

theorem Hs_ge {σ k : ℝ} (hσ : 0 ≤ σ) (hk : 0 < k) (f : L2 d) :
    ENNReal.ofReal ((k / (2 * Real.pi)) ^ (2 * σ) * Hi k f) ≤ Hs σ f := by
  rw [Hi, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((hi_int k f).const_mul _)
    (Eventually.of_forall fun ξ => by simp only [Pi.zero_apply]; split_ifs <;> positivity), Hs]
  refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
  split_ifs with h
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hp := Real.pi_pos
    have h1 : k / (2 * Real.pi) ≤ ‖ξ‖ := by
      rw [div_le_iff₀ (by positivity), mul_comm]; exact h.le
    rw [Real.rpow_mul (by positivity), Real.rpow_two]
    refine Real.rpow_le_rpow (by positivity) ?_ hσ
    have := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  · rw [mul_zero]; positivity

theorem Hs_int (σ : ℝ) (φ : SchwartzMap Rd ℂ) :
    Integrable fun ξ => (1 + ‖ξ‖ ^ 2) ^ σ * ‖fourierL2 (toL2 φ) ξ‖ ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_ge σ
  have h2 := (integrable_freq_pow (fS φ) (2 * n)).const_mul (SchwartzMap.seminorm ℂ 0 0 (fS φ))
  refine h2.mono' ?_ ?_
  · refine ((Continuous.rpow_const (by fun_prop) fun ξ => Or.inl (by positivity)).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)
  · rw [fourierL2_toL2]
    filter_upwards [coeFn_toL2 (fS φ)] with ξ hξ
    have h4 := freq_nonneg ξ
    have h5 := (fS φ).norm_le_seminorm ℂ ξ
    have h6 : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ σ := by positivity
    rw [hξ, Real.norm_of_nonneg (by positivity)]
    have h7 : (1 + ‖ξ‖ ^ 2) ^ σ ≤ (1 + freq ξ) ^ (2 * n) := by
      have h8 : ‖ξ‖ ≤ freq ξ := by
        rw [freq]; nlinarith [norm_nonneg ξ, Real.pi_gt_three]
      calc (1 + ‖ξ‖ ^ 2) ^ σ ≤ (1 + ‖ξ‖ ^ 2) ^ (n : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖]) hn
        _ = (1 + ‖ξ‖ ^ 2) ^ n := Real.rpow_natCast _ _
        _ ≤ ((1 + freq ξ) ^ 2) ^ n := by
            refine pow_le_pow_left₀ (by positivity) ?_ n
            nlinarith [pow_le_pow_left₀ (norm_nonneg ξ) h8 2]
        _ = _ := by rw [← pow_mul]
    calc (1 + ‖ξ‖ ^ 2) ^ σ * ‖fS φ ξ‖ ^ 2 = ‖fS φ ξ‖ * ((1 + ‖ξ‖ ^ 2) ^ σ * ‖fS φ ξ‖) := by ring
      _ ≤ SchwartzMap.seminorm ℂ 0 0 (fS φ) * ((1 + freq ξ) ^ (2 * n) * ‖fS φ ξ‖) := by gcongr

/-- The rescaled datum `A φ(·/L)`. -/
def datum (A : ℝ) {L : ℝ} (hL : 0 < L) (φ : SchwartzMap Rd ℂ) : SchwartzMap Rd ℂ :=
  ((A * L ^ ((d : ℝ) / 2) : ℝ) : ℂ) • dilS (inv_pos.2 hL) φ

theorem cs_datum (A : ℝ) {L : ℝ} (hL : 0 < L) {φ : SchwartzMap Rd ℂ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (datum A hL φ) := by
  have h1 : HasCompactSupport fun x : Rd => φ (L⁻¹ • x) := hφ.comp_smul (inv_ne_zero hL.ne')
  have e : ⇑(datum A hL φ) = fun x => (((A * L ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      ((L⁻¹ ^ ((d : ℝ) / 2) : ℝ) : ℂ)) * φ (L⁻¹ • x) := by
    funext x
    rw [datum, SchwartzMap.smul_apply, dilS_apply, dilF, smul_eq_mul, mul_assoc]
  rw [e]
  exact h1.mul_left

theorem Sc_datum {A L : ℝ} (hA : 0 < A) (hL : 0 < L) (φ : SchwartzMap Rd ℂ) :
    Sc A hL (toL2 (datum A hL φ)) = toL2 φ := by
  rw [Sc, datum, map_smul, dilL2_smul, smul_smul, ← Complex.ofReal_mul, toL2_dilS]
  have h1 : dilL2 hL (dilL2 (inv_pos.2 hL) (toL2 φ)) = toL2 φ :=
    (dilLIE hL).apply_symm_apply (toL2 φ)
  have h2 : A⁻¹ * L⁻¹ ^ ((d : ℝ) / 2) * (A * L ^ ((d : ℝ) / 2)) = 1 := by
    have h3 : L⁻¹ ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.mul_rpow (by positivity) hL.le, inv_mul_cancel₀ hL.ne', Real.one_rpow]
    calc _ = A⁻¹ * A * (L⁻¹ ^ ((d : ℝ) / 2) * L ^ ((d : ℝ) / 2)) := by ring
      _ = 1 := by rw [h3, inv_mul_cancel₀ hA.ne', one_mul]
  rw [h1, h2, Complex.ofReal_one, one_smul]

theorem Hs_datum {A L σ : ℝ} (hA : 0 < A) (hL : 0 < L) (hL1 : L ≤ 1) (hσ : 0 ≤ σ)
    (φ : SchwartzMap Rd ℂ) : Hs σ (toL2 (datum A hL φ)) ≤
      ENNReal.ofReal (A ^ 2 * L ^ ((d : ℝ) - 2 * σ) *
        ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ σ * ‖fourierL2 (toL2 φ) ξ‖ ^ 2) := by
  have hL' := inv_pos.2 hL
  have i0 := Hs_int σ φ
  have hpt : ∀ ξ : Rd, (1 + ‖L⁻¹ • ξ‖ ^ 2) ^ σ ≤ L ^ (-2 * σ) * (1 + ‖ξ‖ ^ 2) ^ σ := by
    intro ξ
    have h1 : 1 ≤ L⁻¹ := (one_le_inv₀ hL).2 hL1
    have h2 : 1 + ‖L⁻¹ • ξ‖ ^ 2 ≤ L⁻¹ ^ 2 * (1 + ‖ξ‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg hL'.le, mul_pow]
      nlinarith [one_le_pow₀ h1 (n := 2)]
    have h3 : L ^ (-2 * σ) = (L⁻¹ ^ 2) ^ σ := by
      rw [← Real.rpow_two, Real.inv_rpow hL.le, ← Real.rpow_neg hL.le, ← Real.rpow_mul hL.le]
    rw [h3, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h2 hσ
  have i1 : Integrable fun ξ : Rd => (1 + ‖L⁻¹ • ξ‖ ^ 2) ^ σ * ‖fourierL2 (toL2 φ) ξ‖ ^ 2 := by
    refine (i0.const_mul (L ^ (-2 * σ))).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((Continuous.rpow_const (by fun_prop) fun ξ => Or.inl (by positivity)).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable _).norm.pow 2)
    · rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpt ξ) (sq_nonneg _)
  have i2 := weight_dil_int hL' (toL2 φ) (fun ξ => (1 + ‖ξ‖ ^ 2) ^ σ) i1
  have hc : ‖((A * L ^ ((d : ℝ) / 2) : ℝ) : ℂ)‖ ^ 2 = A ^ 2 * L ^ (d : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast (L ^ ((d : ℝ) / 2)), ← Real.rpow_mul hL.le]
    congr 2; push_cast; ring
  have e : (fun ξ => (1 + ‖ξ‖ ^ 2) ^ σ * ‖fourierL2 (toL2 (datum A hL φ)) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ => A ^ 2 * L ^ (d : ℝ) *
        ((1 + ‖ξ‖ ^ 2) ^ σ * ‖fourierL2 (dilL2 hL' (toL2 φ)) ξ‖ ^ 2) := by
    rw [datum, map_smul, toL2_dilS, map_smul]
    filter_upwards [Lp.coeFn_smul ((A * L ^ ((d : ℝ) / 2) : ℝ) : ℂ)
      (fourierL2 (dilL2 hL' (toL2 φ)))] with ξ hξ
    rw [hξ, Pi.smul_apply, norm_smul, mul_pow, hc]; ring
  have i3 : Integrable fun ξ => (1 + ‖ξ‖ ^ 2) ^ σ * ‖fourierL2 (toL2 (datum A hL φ)) ξ‖ ^ 2 :=
    (i2.const_mul _).congr e.symm
  rw [Hs, ← ofReal_integral_eq_lintegral_ofReal i3 (Eventually.of_forall fun ξ => by
    simp only [Pi.zero_apply]; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_congr_ae e, integral_const_mul, weight_dil hL' (toL2 φ) fun ξ => (1 + ‖ξ‖ ^ 2) ^ σ]
  have h4 : ∫ ξ : Rd, (1 + ‖L⁻¹ • ξ‖ ^ 2) ^ σ * ‖fourierL2 (toL2 φ) ξ‖ ^ 2 ≤
      L ^ (-2 * σ) * ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ σ * ‖fourierL2 (toL2 φ) ξ‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono i1 (i0.const_mul _) fun ξ => ?_
    simp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpt ξ) (sq_nonneg _)
  calc _ ≤ A ^ 2 * L ^ (d : ℝ) * (L ^ (-2 * σ) * ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ σ *
        ‖fourierL2 (toL2 φ) ξ‖ ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hL]; ring_nf

/-! ### The main theorem -/

theorem ev_small {e C η : ℝ} (he : 0 < e) (hη : 0 < η) : ∀ᶠ L : ℝ in 𝓝[>] 0, C * L ^ e < η := by
  have h1 : Tendsto (fun L : ℝ => C * L ^ e) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ e)) :=
    ((Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto).const_mul C
  rw [Real.zero_rpow he.ne', mul_zero] at h1
  exact (h1.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hη)

/-- **Loss of regularity for every weak energy solution.** -/
theorem loss_of_regularity {p : ℕ} (hp : 1 ≤ p) {β γ r s s₀ θ σ : ℝ} (hr : 1 < r) (hrs : r < s)
    (hγ : 0 < γ) (hs₀ : 0 < s₀) (hθ : 0 < θ)
    (h1 : (2 * p + 2) * θ < ((d : ℝ) / 2 - s₀) * (s - 1) - 2 * p)
    (h2 : 2 * θ < ((d : ℝ) / 2 - s₀) * (s - r)) (hσ : s₀ < σ * (1 + θ))
    {ρ τ₀ R : ℝ} (hρ : 0 < ρ) (hτ₀ : 0 < τ₀) :
    ∃ u₀ : SchwartzMap Rd ℂ, HasCompactSupport u₀ ∧ Hs s₀ (toL2 u₀) ≤ ENNReal.ofReal ρ ∧
      ∀ u : ℝ → L2 d, WeakSol p 1 β γ r s τ₀ u → u 0 = toL2 u₀ →
        ∃ t ∈ Icc 0 τ₀, ENNReal.ofReal R < Hs σ (u t) := by
  have hs : 1 < s := hr.trans hrs
  have hσ0 : 0 < σ := by
    by_contra h
    nlinarith [not_lt.1 h]
  obtain ⟨a, ha⟩ : ∃ a, a = (d : ℝ) / 2 - s₀ := ⟨_, rfl⟩
  rw [← ha] at h1 h2
  have ha0 : 0 < a := by
    by_contra h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h) (by linarith : r - s ≤ 0)]
  have hd : 0 < d := by
    by_contra h
    have h3 : d = 0 := by omega
    rw [ha, h3] at ha0
    norm_num at ha0
    linarith
  obtain ⟨P, hP⟩ : ∃ P : Prof d s, P = bumpProf hs := ⟨_, rfl⟩
  have hne : toL2 (mulT (dS ⟨0, hd⟩ P.ψ) P.φ P.cφ) ≠ 0 := hP ▸ bumpProf_ne hs ⟨0, hd⟩
  obtain ⟨c₁, c₀, T₀, ε₀, hc₁, hc₀, hT₀, hε₀, hmain⟩ := high_solution hp hr hrs hγ P hne
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s₀ * ‖fourierL2 (toL2 P.φ) ξ‖ ^ 2 := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := hJ ▸ integral_nonneg fun ξ => by simp only [Pi.zero_apply]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = √(ρ / (J + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε2 : ε ^ 2 * J ≤ ρ := by
    rw [hε, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have e1 : 0 < a * (s - 1) - 2 * p - (2 * p + 2) * θ := by linarith
  have e2 : 0 < a * (s - r) - 2 * θ := by linarith
  have e3 : 0 < a * (s - 1) - θ := by nlinarith
  have e4 : 0 < 2 * (σ * (1 + θ) - s₀) := by linarith
  have hpi := Real.pi_pos
  obtain ⟨K, hK⟩ : ∃ K, K = (c₁ / (2 * Real.pi)) ^ (2 * σ) * (c₀ * ε ^ 2) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  -- choice of the scale
  obtain ⟨L, hL, hL1, f0, f1, f2, f3, f4⟩ : ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ T₀ * L ^ θ < 1 ∧
      ε ^ (1 - s) * L ^ (a * (s - 1) - 2 * p - (2 * p + 2) * θ) < ε₀ / 2 ∧
      |β| * ε ^ (r - s) * L ^ (a * (s - r) - 2 * θ) < ε₀ / 2 ∧
      ε ^ (1 - s) * L ^ (a * (s - 1) - θ) < τ₀ ∧
      (|R| + 1) * L ^ (2 * (σ * (1 + θ) - s₀)) < K := by
    have h5 := (((ev_small (C := T₀) hθ one_pos).and (ev_small (C := ε ^ (1 - s)) e1
      (half_pos hε₀))).and ((ev_small (C := |β| * ε ^ (r - s)) e2 (half_pos hε₀)).and
      (ev_small (C := ε ^ (1 - s)) e3 hτ₀))).and (ev_small (C := |R| + 1) e4 hK0)
    have h6 : ∀ᶠ L : ℝ in 𝓝[>] 0, L ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
    obtain ⟨L, ⟨⟨⟨g1, g2⟩, g3, g4⟩, g5⟩, g6⟩ := (h5.and h6).exists
    exact ⟨L, g6.1, g6.2, g1, g2, g3, g4, g5⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ε * L ^ (-a) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = L ^ (-θ) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hAq : ∀ q : ℝ, A ^ q = ε ^ q * L ^ (-a * q) := fun q => by
    rw [hA, Real.mul_rpow hε0.le (by positivity), ← Real.rpow_mul hL.le]
  have hT₀T : T₀ ≤ T := by
    rw [hT, Real.rpow_neg hL.le, ← one_div, le_div_iff₀ (by positivity)]; exact f0.le
  have hAT : A ^ (1 - s) * T ≤ τ₀ := by
    have : A ^ (1 - s) * T = ε ^ (1 - s) * L ^ (a * (s - 1) - θ) := by
      rw [hAq, hT, mul_assoc, ← Real.rpow_add hL]; congr 2; ring
    rw [this]; exact f3.le
  have hδ : 0 < A ^ (1 - s) * (L ^ (2 * p))⁻¹ := by positivity
  have hTn : ∀ n : ℕ, T ^ n = L ^ (-θ * n) := fun n => by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  have hsmall : T ^ 2 * (A ^ (1 - s) * (L ^ (2 * p))⁻¹ * T ^ (2 * p) + |β * A ^ (r - s)|) ≤ ε₀ := by
    have g1 : T ^ 2 * (A ^ (1 - s) * (L ^ (2 * p))⁻¹ * T ^ (2 * p)) =
        ε ^ (1 - s) * L ^ (a * (s - 1) - 2 * p - (2 * p + 2) * θ) := by
      rw [hTn, hTn, hAq, ← Real.rpow_natCast L (2 * p), ← Real.rpow_neg hL.le]
      calc _ = ε ^ (1 - s) * (L ^ (-θ * (2 : ℕ)) * L ^ (-a * (1 - s)) * L ^ (-((2 * p : ℕ) : ℝ)) *
            L ^ (-θ * ((2 * p : ℕ) : ℝ))) := by ring
        _ = _ := by
            rw [← Real.rpow_add hL, ← Real.rpow_add hL, ← Real.rpow_add hL]
            congr 2; push_cast; ring
    have g2 : T ^ 2 * |β * A ^ (r - s)| = |β| * ε ^ (r - s) * L ^ (a * (s - r) - 2 * θ) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hA0 _), hTn, hAq]
      calc _ = |β| * ε ^ (r - s) * (L ^ (-θ * (2 : ℕ)) * L ^ (-a * (r - s))) := by ring
        _ = _ := by rw [← Real.rpow_add hL]; congr 2; push_cast; ring
    rw [mul_add, g1, g2]; linarith
  refine ⟨datum A hL P.φ, cs_datum A hL P.cφ, ?_, fun u hu hu0 => ?_⟩
  · refine (Hs_datum hA0 hL hL1 hs₀.le P.φ).trans (ENNReal.ofReal_le_ofReal ?_)
    have g1 : A ^ 2 * L ^ ((d : ℝ) - 2 * s₀) = ε ^ 2 := by
      rw [hA, mul_pow, ← Real.rpow_natCast (L ^ (-a)), ← Real.rpow_mul hL.le, mul_assoc,
        ← Real.rpow_add hL]
      have : -a * ((2 : ℕ) : ℝ) + ((d : ℝ) - 2 * s₀) = 0 := by rw [ha]; push_cast; ring
      rw [this, Real.rpow_zero, mul_one]
    rw [g1, ← hJ]; exact hε2
  · have hv := hu.scale hA0 hL hT0.le hAT
    have hv0 : Sc A hL (u (A ^ (1 - s) * 0)) = toL2 P.φ := by
      rw [mul_zero, hu0, Sc_datum hA0 hL]
    have g1 := hmain _ _ T _ hδ hT₀T hsmall hv hv0
    refine ⟨A ^ (1 - s) * T, ⟨by positivity, hAT⟩, ?_⟩
    have g2 : Hi (c₁ * T) (Sc A hL (u (A ^ (1 - s) * T))) =
        A⁻¹ ^ 2 * (L ^ d)⁻¹ * Hi (c₁ * T / L) (u (A ^ (1 - s) * T)) := by
      rw [Sc, Hi_smul, Hi_dil, coef_sq hA0 hL]
    rw [g2] at g1
    have g3 : c₀ * (A ^ 2 * L ^ d) ≤ Hi (c₁ * T / L) (u (A ^ (1 - s) * T)) := by
      have g4 := mul_le_mul_of_nonneg_right g1 (show 0 ≤ A ^ 2 * L ^ d by positivity)
      have g5 : A⁻¹ ^ 2 * (L ^ d)⁻¹ * Hi (c₁ * T / L) (u (A ^ (1 - s) * T)) * (A ^ 2 * L ^ d) =
          Hi (c₁ * T / L) (u (A ^ (1 - s) * T)) := by field_simp
      rwa [g5] at g4
    refine lt_of_lt_of_le ?_ (Hs_ge hσ0.le (show 0 < c₁ * T / L by positivity) _)
    have g6 : (c₁ * T / L / (2 * Real.pi)) ^ (2 * σ) * (c₀ * (A ^ 2 * L ^ d)) =
        K * L ^ (-(2 * (σ * (1 + θ) - s₀))) := by
      have g7 : c₁ * T / L / (2 * Real.pi) = c₁ / (2 * Real.pi) * L ^ (-(1 + θ)) := by
        rw [neg_add, Real.rpow_add hL, Real.rpow_neg_one, hT]; field_simp
      have g8 : A ^ 2 * L ^ d = ε ^ 2 * L ^ (2 * s₀) := by
        rw [hA, mul_pow, ← Real.rpow_natCast (L ^ (-a)), ← Real.rpow_mul hL.le, mul_assoc,
          ← Real.rpow_natCast L d, ← Real.rpow_add hL]
        congr 2; rw [ha]; push_cast; ring
      rw [g7, g8, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hL.le, hK]
      calc _ = (c₁ / (2 * Real.pi)) ^ (2 * σ) * (c₀ * ε ^ 2) *
            (L ^ (-(1 + θ) * (2 * σ)) * L ^ (2 * s₀)) := by ring
        _ = _ := by rw [← Real.rpow_add hL]; congr 2; ring
    have g9 : |R| + 1 < (c₁ * T / L / (2 * Real.pi)) ^ (2 * σ) * (c₀ * (A ^ 2 * L ^ d)) := by
      rw [g6, Real.rpow_neg hL.le, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]; exact f4
    have g10 := mul_le_mul_of_nonneg_left g3
      (show 0 ≤ (c₁ * T / L / (2 * Real.pi)) ^ (2 * σ) by positivity)
    have g11 : R < (c₁ * T / L / (2 * Real.pi)) ^ (2 * σ) *
        Hi (c₁ * T / L) (u (A ^ (1 - s) * T)) := by linarith [le_abs_self R]
    have g12 : 0 < (c₁ * T / L / (2 * Real.pi)) ^ (2 * σ) *
        Hi (c₁ * T / L) (u (A ^ (1 - s) * T)) := by linarith [abs_nonneg R]
    exact (ENNReal.ofReal_lt_ofReal_iff g12).2 g11

/-- **Norm inflation in the whole supercritical range.**  For `0 < s₀ < d/2 - 2p/(s-1)` there is
`σ₁ < s₀` such that, for every `σ > σ₁`, arbitrarily small data in `H^{s₀}` have all weak energy
solutions arbitrarily large in `H^σ` at arbitrarily short times. -/
theorem norm_inflation {p : ℕ} (hp : 1 ≤ p) {β γ r s s₀ : ℝ} (hr : 1 < r) (hrs : r < s)
    (hγ : 0 < γ) (hs₀ : 0 < s₀) (hsc : s₀ < (d : ℝ) / 2 - 2 * p / (s - 1)) :
    ∃ σ₁ < s₀, ∀ σ > σ₁, ∀ ρ τ₀ R : ℝ, 0 < ρ → 0 < τ₀ →
      ∃ u₀ : SchwartzMap Rd ℂ, HasCompactSupport u₀ ∧ Hs s₀ (toL2 u₀) ≤ ENNReal.ofReal ρ ∧
        ∀ u : ℝ → L2 d, WeakSol p 1 β γ r s τ₀ u → u 0 = toL2 u₀ →
          ∃ t ∈ Icc 0 τ₀, ENNReal.ofReal R < Hs σ (u t) := by
  have h0 : 0 < s - 1 := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨a, ha⟩ : ∃ a, a = (d : ℝ) / 2 - s₀ := ⟨_, rfl⟩
  have h1 : 2 * p < a * (s - 1) := by
    rw [← div_lt_iff₀ h0]; linarith
  have ha0 : 0 < a := by
    by_contra h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h) (by linarith : 1 - s ≤ 0)]
  obtain ⟨θ, hθ, h2, h3⟩ : ∃ θ : ℝ, 0 < θ ∧ (2 * p + 2) * θ < a * (s - 1) - 2 * p ∧
      2 * θ < a * (s - r) := by
    have h4 : 0 < a * (s - r) := mul_pos ha0 (by linarith)
    have h5 : 0 < (a * (s - 1) - 2 * p) / (2 * (2 * p + 2)) :=
      div_pos (by linarith) (by positivity)
    refine ⟨min ((a * (s - 1) - 2 * p) / (2 * (2 * p + 2))) (a * (s - r) / 4),
      lt_min h5 (by linarith), ?_, ?_⟩
    · have h6 := mul_le_mul_of_nonneg_left (min_le_left ((a * (s - 1) - 2 * p) / (2 * (2 * p + 2)))
        (a * (s - r) / 4)) (by positivity : 0 ≤ 2 * (p : ℝ) + 2)
      have h7 : (2 * (p : ℝ) + 2) * ((a * (s - 1) - 2 * p) / (2 * (2 * p + 2))) =
          (a * (s - 1) - 2 * p) / 2 := by field_simp
      linarith
    · have h6 := min_le_right ((a * (s - 1) - 2 * p) / (2 * (2 * p + 2))) (a * (s - r) / 4)
      linarith
  refine ⟨s₀ / (1 + θ), div_lt_self hs₀ (by linarith), fun σ hσ ρ τ₀ R hρ hτ₀ => ?_⟩
  rw [gt_iff_lt, div_lt_iff₀ (by linarith)] at hσ
  exact loss_of_regularity hp hr hrs hγ hs₀ hθ (ha ▸ h2) (ha ▸ h3) hσ hρ hτ₀

/-- **No local bound in the energy space above the energy-critical power.**  If `2p < d` and
`s > 1 + 4p/(d-2p)`, then no neighbourhood of `0` in `H^p` and no time interval admit a uniform
`H^p` bound for weak energy solutions. -/
theorem no_energy_space_bound {p : ℕ} (hp : 1 ≤ p) {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s)
    (hγ : 0 < γ) (hs : 4 * p < ((d : ℝ) - 2 * p) * (s - 1)) {ρ τ₀ R : ℝ} (hρ : 0 < ρ)
    (hτ₀ : 0 < τ₀) :
    ∃ u₀ : SchwartzMap Rd ℂ, HasCompactSupport u₀ ∧ Hs p (toL2 u₀) ≤ ENNReal.ofReal ρ ∧
      ∀ u : ℝ → L2 d, WeakSol p 1 β γ r s τ₀ u → u 0 = toL2 u₀ →
        ∃ t ∈ Icc 0 τ₀, ENNReal.ofReal R < Hs p (u t) := by
  have h0 : 0 < s - 1 := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨σ₁, h1, h2⟩ := norm_inflation (d := d) hp (β := β) hr hrs hγ hp0 (by
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ h0]; linarith)
  exact h2 p h1 ρ τ₀ R hρ hτ₀

end ReyesMath.GC03
