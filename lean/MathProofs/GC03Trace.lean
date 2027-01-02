import MathProofs.GC03Generic

/-!
# Data which do not belong to `L^s_loc`

If the nonlinearity of a distributional solution is bounded in time with values in `L¹_loc`, then the datum
belongs to `L^s_loc`. When `(d-2σ) s > 2d` this fails for a residual set of data of `H^σ`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- A weak form of `∫_{|x|<1} |f|^s ≤ m`, stable under weak limits. -/
def Tame (s m : ℝ) (f : L2 d) : Prop := ∀ L : ℝ, 0 < L → L ≤ 1 → ∀ l : ℝ, 0 < l → ∀ η : SchwartzMap Rd ℂ,
  (∀ x, ‖η x‖ ≤ 1) → (∀ x, L ≤ ‖x‖ → η x = 0) →
    ‖inner ℂ (toL2 η) f‖ ≤ l * (volume.real (Metric.ball (0 : Rd) 1) * L ^ d) + l ^ (1 - s) * m

theorem ball_vol {L : ℝ} (hL : 0 < L) : volume.real (Metric.ball (0 : Rd) L) =
    volume.real (Metric.ball (0 : Rd) 1) * L ^ d := by
  rw [Measure.real, Measure.real, Measure.addHaar_ball_of_pos _ _ hL, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace, Fintype.card_fin, mul_comm]

theorem inner_toL2 (η : SchwartzMap Rd ℂ) (f : L2 d) :
    inner ℂ (toL2 η) f = ∫ x, f x * conj (η x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 η] with x hx
  rw [hx, RCLike.inner_apply]

theorem le_split {s l x : ℝ} (hs : 1 < s) (hl : 0 < l) (hx : 0 ≤ x) : x ≤ l + l ^ (1 - s) * x ^ s := by
  have h0 : 0 ≤ l ^ (1 - s) * x ^ s := by positivity
  rcases le_total x l with h | h
  · linarith
  · have hx0 : 0 < x := hl.trans_le h
    have h1 : x ^ (1 - s) ≤ l ^ (1 - s) := Real.rpow_le_rpow_of_nonpos hl h (by linarith)
    have h2 : x ^ (1 - s) * x ^ s = x := by rw [← Real.rpow_add hx0]; simp
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ x ^ s)
    linarith

/-- A local `L^s` bound implies the weak form. -/
theorem tame_of_bound {s m : ℝ} (hs : 1 < s) {f : L2 d}
    (h1 : IntegrableOn (fun x => ‖f x‖ ^ s) (Metric.ball (0 : Rd) 1))
    (h2 : ∫ x in Metric.ball (0 : Rd) 1, ‖f x‖ ^ s ≤ m) : Tame s m f := by
  intro L hL hL1 l hl η h3 h4
  have hsub : Metric.ball (0 : Rd) L ⊆ Metric.ball (0 : Rd) 1 := Metric.ball_subset_ball hL1
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have i0 := h1.mono_set hsub
  have i1 : IntegrableOn (fun x => l + l ^ (1 - s) * ‖f x‖ ^ s) (Metric.ball (0 : Rd) L) :=
    (integrable_const _).add (i0.const_mul _)
  rw [inner_toL2]
  refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_ball).2 i1)
    (Eventually.of_forall fun x => ?_)).trans ?_
  · by_cases hx : x ∈ Metric.ball (0 : Rd) L
    · rw [indicator_of_mem hx, norm_mul, RCLike.norm_conj]
      have := mul_le_mul_of_nonneg_left (h3 x) (norm_nonneg (f x))
      rw [mul_one] at this
      exact this.trans (le_split hs hl (norm_nonneg _))
    · rw [indicator_of_notMem hx, h4 x (by rw [mem_ball_zero_iff] at hx; exact not_lt.1 hx)]; simp
  · rw [integral_indicator measurableSet_ball]
    have e1 : ∫ x in Metric.ball (0 : Rd) L, (l + l ^ (1 - s) * ‖f x‖ ^ s) =
        (∫ x in Metric.ball (0 : Rd) L, l) + ∫ x in Metric.ball (0 : Rd) L, l ^ (1 - s) * ‖f x‖ ^ s :=
      integral_add (integrable_const _) (i0.const_mul _)
    rw [e1, setIntegral_const, smul_eq_mul, integral_const_mul, ball_vol hL]
    have h5 : ∫ x in Metric.ball (0 : Rd) L, ‖f x‖ ^ s ≤ m :=
      (setIntegral_mono_set h1 (Eventually.of_forall fun x => by
        simp only [Pi.zero_apply]; positivity) hsub.eventuallyLE).trans h2
    have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ l ^ (1 - s))
    linarith

/-- **The datum inherits local bounds**, in `L^q` for every `q > 1`. -/
theorem DistSol.tame_exp {p : ℕ} {δ β γ r s q T G : ℝ} (hq : 1 < q) (hT : 0 < T) {u₀ : L2 d} {u : ℝ → L2 d}
    (h : DistSol p δ β γ r s T u₀ u) (hG : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      IntegrableOn (fun x => ‖u t x‖ ^ q) (Metric.ball (0 : Rd) 1) ∧
        ∫ x in Metric.ball (0 : Rd) 1, ‖u t x‖ ^ q ≤ G) : Tame q G u₀ := by
  intro L hL hL1 l hl η h3 h4
  have hcs : HasCompactSupport η := HasCompactSupport.intro (isCompact_closedBall (0 : Rd) L) fun x hx =>
    h4 x (by rw [mem_closedBall_zero_iff] at hx; exact (not_le.1 hx).le)
  have hi := h.int η hcs
  have hlim : Tendsto (fun t => ∫ τ in (0 : ℝ)..t, rhs p δ β γ r s (u τ) (toL2 η)) (𝓝[Icc 0 T] 0) (𝓝 0) := by
    have h5 : ContinuousWithinAt (fun t => ∫ τ in (0 : ℝ)..t, rhs p δ β γ r s (u τ) (toL2 η)) (Icc 0 T) 0 := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
        (f := fun τ => rhs p δ β γ r s (u τ) (toL2 η)) (by rw [uIcc_of_le hT.le]; exact hi)
      rw [uIcc_of_le hT.le] at this
      exact this 0 ⟨le_rfl, hT.le⟩
    have h6 := h5.tendsto
    rwa [intervalIntegral.integral_same] at h6
  by_contra hc
  rw [not_le] at hc
  obtain ⟨b, hb⟩ : ∃ b, b = l * (volume.real (Metric.ball (0 : Rd) 1) * L ^ d) + l ^ (1 - q) * G := ⟨_, rfl⟩
  rw [← hb] at hc
  have hev := hlim.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ‖inner ℂ (toL2 η) u₀‖ - b by
    rw [norm_zero]; linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨t₀, ht₀, hev⟩ := hev
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, t₁ = min T (t₀ / 2) := ⟨_, rfl⟩
  have ht1 : 0 < t₁ := by rw [ht₁]; positivity
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right (ht₁ ▸ min_le_left _ _)
  have hall := ae_restrict_of_ae_restrict_of_subset hsub (hG.and (h.weak η hcs))
  have hmem : ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), t ∈ Icc 0 t₁ := ae_restrict_mem measurableSet_Icc
  have hne : (ae (volume.restrict (Icc 0 t₁))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]
    linarith
  obtain ⟨t, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := (hall.and hmem).exists
  have h7 := tame_of_bound hq a1 a2 L hL hL1 l hl η h3 h4
  have h8 := hev (y := t) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg a4.1]
    have : t₁ ≤ t₀ / 2 := ht₁ ▸ min_le_right _ _
    linarith [a4.2]) (hsub a4)
  simp only at h8
  rw [← a3] at h8
  have h9 : ‖inner ℂ (toL2 η) u₀‖ ≤ ‖inner ℂ (toL2 η) (u t)‖ + ‖inner ℂ (toL2 η) (u t) - inner ℂ (toL2 η) u₀‖ := by
    have := norm_sub_le (inner ℂ (toL2 η) (u t)) (inner ℂ (toL2 η) (u t) - inner ℂ (toL2 η) u₀)
    rwa [sub_sub_cancel] at this
  rw [← hb] at h7
  linarith

/-- The datum inherits the local `L^s` bound. -/
theorem DistSol.tame {p : ℕ} {δ β γ r s T G : ℝ} (hs : 1 < s) (hT : 0 < T) {u₀ : L2 d} {u : ℝ → L2 d}
    (h : DistSol p δ β γ r s T u₀ u) (hG : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      ∫ x in Metric.ball (0 : Rd) 1, ‖u t x‖ ^ s ≤ G) : Tame s G u₀ := by
  obtain ⟨g, -, hg⟩ := h.loc 1
  refine h.tame_exp hs hT ?_
  filter_upwards [hg, hG] with t h1 h2
  exact ⟨h1.1, h2⟩

theorem tame_closed {σ : ℝ} (hσ : 0 ≤ σ) (s m : ℝ) : IsClosed {w : L2 d | Tame s m (Bes hσ w)} := by
  have hc : Continuous (Bes (d := d) hσ) := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun v w => ?_)
    rw [dist_eq_norm, dist_eq_norm, ← Bes_sub, NNReal.coe_one, one_mul]
    exact norm_Bes_le hσ _
  simp only [Tame, setOf_forall]
  refine isClosed_iInter fun L => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun l =>
    isClosed_iInter fun _ => isClosed_iInter fun η => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_le ((continuous_const.inner hc).norm) continuous_const

theorem datum_apply (A : ℝ) {L : ℝ} (hL : 0 < L) (φ : SchwartzMap Rd ℂ) (x : Rd) :
    datum A hL φ x = (A : ℂ) * φ (L⁻¹ • x) := by
  have h1 : A * L ^ ((d : ℝ) / 2) * L⁻¹ ^ ((d : ℝ) / 2) = A := by
    rw [mul_assoc, ← Real.mul_rpow hL.le (by positivity), mul_inv_cancel₀ hL.ne', Real.one_rpow, mul_one]
  rw [datum, SchwartzMap.smul_apply, dilS_apply, dilF, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, h1]

/-- The test function at scale `L`. -/
theorem test_scale [NeZero d] : ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∃ η : SchwartzMap Rd ℂ,
    (∀ x, ‖η x‖ ≤ 1) ∧ (∀ x, L ≤ ‖x‖ → η x = 0) ∧
      ∀ A : ℝ, inner ℂ (toL2 η) (toL2 (datum A hL (prof d))) = ((A * (c * L ^ d) : ℝ) : ℂ) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ContDiffBump (0 : Rd), θ.rOut = 1 := ⟨⟨1 / 2, 1, by norm_num, by norm_num⟩, rfl⟩
  have hsm : ContDiff ℝ ∞ fun x : Rd => ((θ x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp θ.contDiff
  have hcs : HasCompactSupport fun x : Rd => ((θ x : ℝ) : ℂ) :=
    θ.hasCompactSupport.comp_left (g := fun y : ℝ => (y : ℂ)) Complex.ofReal_zero
  obtain ⟨θS, hθS⟩ : ∃ θS : SchwartzMap Rd ℂ, ∀ x, θS x = ((θ x : ℝ) : ℂ) :=
    ⟨Sobolev.schwartzOfCompact _ hsm hcs, fun x => rfl⟩
  have hk : Continuous fun x : Rd => θ x * aff x := θ.continuous.mul aff_smooth.continuous
  have hkcs : HasCompactSupport fun x : Rd => θ x * aff x := θ.hasCompactSupport.mul_right
  have hsupp : ∀ x : Rd, θ x ≠ 0 → ‖x‖ < 1 := fun x hx => by
    have : x ∈ Function.support θ := hx
    rwa [θ.support_eq, hθ, mem_ball_zero_iff] at this
  have hk0 : ∀ x : Rd, 0 ≤ θ x * aff x := fun x => by
    by_cases hx : θ x = 0
    · rw [hx, zero_mul]
    · have := (aff_mem (x := x) (by linarith [hsupp x hx])).1
      exact mul_nonneg θ.nonneg (by linarith)
  have hc : 0 < ∫ x : Rd, θ x * aff x := by
    refine hk.integral_pos_of_hasCompactSupport_nonneg_nonzero hkcs hk0 (x := 0) ?_
    have h1 : θ (0 : Rd) = 1 := θ.one_of_mem_closedBall (Metric.mem_closedBall_self θ.rIn_pos.le)
    rw [h1, one_mul]
    have := (aff_mem (x := (0 : Rd)) (by simp)).1
    intro h; rw [h] at this; norm_num at this
  refine ⟨_, hc, fun L hL => ⟨datum 1 hL θS, fun x => ?_, fun x hx => ?_, fun A => ?_⟩⟩
  · rw [datum_apply, Complex.ofReal_one, one_mul, hθS, Complex.norm_real, Real.norm_of_nonneg θ.nonneg]
    exact θ.le_one
  · rw [datum_apply, hθS]
    have : θ (L⁻¹ • x) = 0 := by
      by_contra h
      have h1 := hsupp _ h
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hL.le, inv_mul_lt_iff₀ hL, mul_one] at h1
      linarith
    rw [this]; simp
  · rw [inner_toL2]
    have h1 : ∀ᵐ x ∂(volume : Measure Rd), toL2 (datum A hL (prof d)) x * conj (datum 1 hL θS x) =
        (fun y : Rd => ((A * (θ y * aff y) : ℝ) : ℂ)) (L⁻¹ • x) := by
      filter_upwards [coeFn_toL2 (datum A hL (prof d))] with x hx
      rw [hx, datum_apply, datum_apply, hθS]
      by_cases h : θ (L⁻¹ • x) = 0
      · simp [h]
      · have h1 : L⁻¹ • x ∈ Metric.ball (0 : Rd) 3 := by
          rw [mem_ball_zero_iff]; linarith [hsupp _ h]
        rw [prof_eq h1]
        simp only [map_mul, map_one, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_one]; ring
    rw [integral_congr_ae h1, Measure.integral_comp_inv_smul_of_nonneg volume
      (fun y : Rd => ((A * (θ y * aff y) : ℝ) : ℂ)) hL.le, integral_complex_ofReal, integral_const_mul,
      finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul, ← Complex.ofReal_mul]
    congr 1; ring

/-- The arithmetic of the next proof. -/
theorem trace_arith {d : ℕ} {e b c L A B V a s : ℝ} {m : ℕ} (he0 : 0 < e) (hb0 : 0 < b) (hc : 0 < c)
    (hL : 0 < L) (hA : A = e * L ^ (-a)) (hbV : b * V ≤ c / 4) (f1 : B * V * L ^ a < e * c / 4)
    (f2 : b ^ (1 - s) * m * L ^ (a * s - d) < e ^ s * c / 2)
    (h8 : A * (c * L ^ d) ≤ b * A * (V * L ^ d) + (b * A) ^ (1 - s) * m + B * (V * L ^ d)) : False := by
  have hA0 : 0 < A := by rw [hA]; positivity
  have hLd : 0 < L ^ d := by positivity
  have e1 : B * V ≤ A * c / 4 := by
    have : B * V * L ^ a * L ^ (-a) ≤ e * c / 4 * L ^ (-a) :=
      mul_le_mul_of_nonneg_right f1.le (by positivity)
    rw [mul_assoc, ← Real.rpow_add hL, add_neg_cancel, Real.rpow_zero, mul_one] at this
    rw [hA]; linarith
  have e2 : A * c / 2 * L ^ d ≤ (b * A) ^ (1 - s) * m := by
    have t1 := mul_le_mul_of_nonneg_right e1 hLd.le
    have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbV hA0.le) hLd.le
    linarith
  have e3 : (b * A) ^ (1 - s) * m = b ^ (1 - s) * m * L ^ (a * s - d) * (e ^ (1 - s) * L ^ (-a) * L ^ d) := by
    rw [Real.mul_rpow hb0.le hA0.le, hA, Real.mul_rpow he0.le (by positivity), ← Real.rpow_mul hL.le]
    have : L ^ (-a * (1 - s)) = L ^ (a * s - d) * (L ^ (-a) * L ^ d) := by
      rw [← Real.rpow_natCast L d, ← Real.rpow_add hL, ← Real.rpow_add hL]; congr 1; ring
    rw [this]; ring
  have e4 : A * c / 2 * L ^ d = e ^ s * c / 2 * (e ^ (1 - s) * L ^ (-a) * L ^ d) := by
    have : e ^ s * e ^ (1 - s) = e := by rw [← Real.rpow_add he0]; simp
    rw [hA]
    calc _ = e * c / 2 * L ^ (-a) * L ^ d := by ring
      _ = (e ^ s * e ^ (1 - s)) * c / 2 * L ^ (-a) * L ^ d := by rw [this]
      _ = _ := by ring
  rw [e3, e4] at e2
  have := le_of_mul_le_mul_right e2 (by positivity)
  linarith

set_option maxHeartbeats 600000 in
/-- **Generic data of `H^σ` are not locally `L^s` when `(d-2σ) s > 2d`.** -/
theorem generic_not_tame [NeZero d] {σ s : ℝ} (hσ : 0 ≤ σ) (hσd : 2 * σ < d) (hs : 1 < s)
    (h : 2 * (d : ℝ) < ((d : ℝ) - 2 * σ) * s) :
    ∀ᶠ w in residual (L2 d), ∀ m : ℝ, ¬ Tame s m (Bes hσ w) := by
  have hnd : ∀ m : ℕ, IsNowhereDense {w : L2 d | Tame s m (Bes hσ w)} := by
    intro m
    rw [IsNowhereDense, (tame_closed hσ s m).closure_eq, eq_empty_iff_forall_notMem]
    intro w₀ hw₀
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 isOpen_interior w₀ hw₀
    have hcl := hball.trans interior_subset
    obtain ⟨w₁, B, hB0, hw₁, hB⟩ := bes_bounded_dense hσ w₀ (half_pos hR)
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ σ * ‖fourierL2 (toL2 (prof d)) ξ‖ ^ 2 := ⟨_, rfl⟩
    have hc0 : 0 ≤ c₀ := hc₀ ▸ integral_nonneg fun ξ => by simp only [Pi.zero_apply]; positivity
    obtain ⟨e, he⟩ : ∃ e, e = R / 4 / √(c₀ + 1) := ⟨_, rfl⟩
    have he0 : 0 < e := by rw [he]; positivity
    have he2 : e ^ 2 * c₀ ≤ (R / 4) ^ 2 := by
      rw [he, div_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (R / 4)]
    obtain ⟨a, ha⟩ : ∃ a, a = (d : ℝ) / 2 - σ := ⟨_, rfl⟩
    have ha0 : 0 < a := by rw [ha]; linarith
    have has : 0 < a * s - d := by rw [ha]; nlinarith
    obtain ⟨c, hc, htest⟩ := test_scale (d := d)
    obtain ⟨V, hV⟩ : ∃ V, V = volume.real (Metric.ball (0 : Rd) 1) := ⟨_, rfl⟩
    have hV0 : 0 ≤ V := hV ▸ ENNReal.toReal_nonneg
    obtain ⟨b, hb⟩ : ∃ b, b = c / (4 * (V + 1)) := ⟨_, rfl⟩
    have hb0 : 0 < b := by rw [hb]; positivity
    have hbV : b * V ≤ c / 4 := by
      have : b * (V + 1) = c / 4 := by rw [hb]; field_simp
      nlinarith
    obtain ⟨L, hL, hL1, f1, f2⟩ : ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ B * V * L ^ a < e * c / 4 ∧
        b ^ (1 - s) * m * L ^ (a * s - d) < e ^ s * c / 2 := by
      have h5 := (ev_small (C := B * V) ha0 (show 0 < e * c / 4 by positivity)).and
        (ev_small (C := b ^ (1 - s) * m) has (show 0 < e ^ s * c / 2 by positivity))
      have h6 : ∀ᶠ L : ℝ in 𝓝[>] 0, L ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
      obtain ⟨L, ⟨g1, g2⟩, g6⟩ := (h5.and h6).exists
      exact ⟨L, g6.1, g6.2, g1, g2⟩
    obtain ⟨A, hA⟩ : ∃ A, A = e * L ^ (-a) := ⟨_, rfl⟩
    have hA0 : 0 < A := by rw [hA]; positivity
    have hd1 := Hs_datum hA0 hL hL1 hσ (prof d)
    have hd2 : A ^ 2 * L ^ ((d : ℝ) - 2 * σ) = e ^ 2 := by
      rw [hA, mul_pow, ← Real.rpow_natCast (L ^ (-a)), ← Real.rpow_mul hL.le, mul_assoc, ← Real.rpow_add hL]
      have : -a * ((2 : ℕ) : ℝ) + ((d : ℝ) - 2 * σ) = 0 := by rw [ha]; push_cast; ring
      rw [this, Real.rpow_zero, mul_one]
    rw [hd2, ← hc₀] at hd1
    obtain ⟨w₂, hw₂⟩ := Bes_surj hσ (hd1.trans_lt ENNReal.ofReal_lt_top)
    have hw₂n : ‖w₂‖ ≤ R / 4 := by
      rw [← hw₂, Hs_Bes, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hd1
      exact le_of_sq_le_sq (hd1.trans he2) (by positivity)
    have hmem : Tame s m (Bes hσ (w₁ + w₂)) := by
      refine hcl ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have : w₁ + w₂ - w₀ = (w₁ - w₀) + w₂ := by abel
      rw [this]
      have := norm_add_le (w₁ - w₀) w₂
      linarith
    obtain ⟨η, h3, h4, h5⟩ := htest L hL
    have h6 := hmem L hL hL1 (b * A) (by positivity) η h3 h4
    rw [← hV, Bes_add, inner_add_right, hw₂, h5] at h6
    have h7 : ‖inner ℂ (toL2 η) (Bes hσ w₁)‖ ≤ B * (V * L ^ d) := by
      rw [inner_toL2]
      have hi : Integrable ((Metric.ball (0 : Rd) L).indicator fun _ => B) :=
        locInt_indicator (integrableOn_const measure_ball_lt_top.ne)
      refine (norm_integral_le_of_norm_le hi ?_).trans ?_
      · filter_upwards [hB] with x hx
        by_cases hxL : x ∈ Metric.ball (0 : Rd) L
        · rw [indicator_of_mem hxL, norm_mul, RCLike.norm_conj]
          have := mul_le_mul hx (h3 x) (norm_nonneg _) hB0
          rwa [mul_one] at this
        · rw [indicator_of_notMem hxL, h4 x (by rw [mem_ball_zero_iff] at hxL; exact not_lt.1 hxL)]; simp
      · rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, ball_vol hL, ← hV, mul_comm]
    have hLd : 0 < L ^ d := by positivity
    have h8 : A * (c * L ^ d) ≤ b * A * (V * L ^ d) + (b * A) ^ (1 - s) * m + B * (V * L ^ d) := by
      have h9 : ‖((A * (c * L ^ d) : ℝ) : ℂ)‖ = A * (c * L ^ d) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h10 := norm_sub_le (inner ℂ (toL2 η) (Bes hσ w₁) + ((A * (c * L ^ d) : ℝ) : ℂ))
        (inner ℂ (toL2 η) (Bes hσ w₁))
      rw [add_sub_cancel_left, h9] at h10
      linarith
    exact trace_arith he0 hb0 hc hL hA hbV f1 f2 h8
  have h1 : IsMeagre (⋃ m : ℕ, {w : L2 d | Tame s m (Bes hσ w)}) := by
    refine isMeagre_iUnion fun m => ?_
    exact isMeagre_iff_countable_union_isNowhereDense.2
      ⟨{{w : L2 d | Tame s m (Bes hσ w)}}, by simpa using hnd m, countable_singleton _, by simp⟩
  filter_upwards [h1] with w hw m hm
  apply hw
  obtain ⟨k, hk⟩ := exists_nat_ge m
  refine mem_iUnion.2 ⟨k, fun L hL hL1 l hl η h3 h4 => (hm L hL hL1 l hl η h3 h4).trans ?_⟩
  have := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ l ^ (1 - s))
  linarith

end ReyesMath.GC03
