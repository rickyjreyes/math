import MathProofs.GC03DistScale
import MathProofs.GC03NoBound

/-!
# Generic nonexistence

For a residual set of data in `H^σ` there is no distributional solution on any time interval `[0,τ]`
that is bounded in `H^σ`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The data admitting a solution on `[0,τ]` with `H^σ` norm squared at most `m`. -/
def Good (p : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (β γ r s τ m : ℝ) : Set (L2 d) :=
  {w | ∃ u : ℝ → L2 d, DistSol p 1 β γ r s τ (Bes hσ w) u ∧
    ∀ᵐ t ∂(volume.restrict (Icc 0 τ)), Hs σ (u t) ≤ ENNReal.ofReal m}

variable (d) in
/-- The cutoff used for the profile. -/
def χ₃ : ContDiffBump (0 : Rd) := ⟨3, 4, three_pos, by norm_num⟩

theorem prof_smooth [NeZero d] : ContDiff ℝ ∞ fun x : Rd => ((χ₃ d x : ℝ) : ℂ) * ((aff x : ℝ) : ℂ) :=
  (Complex.ofRealCLM.contDiff.comp (χ₃ d).contDiff).mul (Complex.ofRealCLM.contDiff.comp aff_smooth)

theorem prof_cs [NeZero d] : HasCompactSupport fun x : Rd => ((χ₃ d x : ℝ) : ℂ) * ((aff x : ℝ) : ℂ) :=
  HasCompactSupport.mul_right (ofReal_cs (χ₃ d).hasCompactSupport)

variable (d) in
/-- A Schwartz function equal to `1 + x₀/8` on the ball of radius three. -/
def prof [NeZero d] : SchwartzMap Rd ℂ := Sobolev.schwartzOfCompact _ prof_smooth prof_cs

theorem prof_eq [NeZero d] {x : Rd} (hx : x ∈ Metric.ball (0 : Rd) 3) : prof d x = (aff x : ℂ) := by
  have h1 : χ₃ d x = 1 := (χ₃ d).one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  show ((χ₃ d x : ℝ) : ℂ) * ((aff x : ℝ) : ℂ) = _
  rw [h1, Complex.ofReal_one, one_mul]

/-- The initial datum of the rescaled solution is close to the profile. -/
theorem rescaled_datum [NeZero d] {A L B κ : ℝ} (hA : 0 < A) (hL : 0 < L) (hB : 0 ≤ B) {g e : L2 d}
    (hg : ∀ᵐ x ∂(volume : Measure Rd), ‖g x‖ ≤ B) (he : ‖e‖ ≤ κ) :
    ∫ x in Metric.ball (0 : Rd) 3, ‖Sc A hL (g + toL2 (datum A hL (prof d)) + e) x - (aff x : ℂ)‖ ^ 2 ≤
      2 * (A⁻¹ ^ 2 * B ^ 2 * volume.real (Metric.ball (0 : Rd) 3)) + 2 * (A⁻¹ ^ 2 * (L ^ d)⁻¹ * κ ^ 2) := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) 3)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h1 : Sc A hL (g + toL2 (datum A hL (prof d)) + e) = Sc A hL g + toL2 (prof d) + Sc A hL e := by
    have : ∀ a b : L2 d, Sc A hL (a + b) = Sc A hL a + Sc A hL b := fun a b => by
      rw [Sc, Sc, Sc, dilL2_add, smul_add]
    rw [this, this, Sc_datum hA hL]
  have hg' : ∀ᵐ x ∂(volume : Measure Rd), ‖g (L • x)‖ ≤ B :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure Rd) hL.ne').ae hg
  have h2 : ∀ᵐ x ∂(volume : Measure Rd), x ∈ Metric.ball (0 : Rd) 3 →
      ‖Sc A hL (g + toL2 (datum A hL (prof d)) + e) x - (aff x : ℂ)‖ ^ 2 ≤
        2 * (A⁻¹ ^ 2 * B ^ 2) + 2 * ‖Sc A hL e x‖ ^ 2 := by
    rw [h1]
    filter_upwards [Lp.coeFn_add (Sc A hL g + toL2 (prof d)) (Sc A hL e), Lp.coeFn_add (Sc A hL g) (toL2 (prof d)),
      coeFn_toL2 (prof d), ae_Sc A hL g, hg'] with x a1 a2 a3 a4 a5 hx
    have b1 : ‖Sc A hL g x‖ ≤ A⁻¹ * B := by
      rw [a4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left a5 (by positivity)
    rw [a1, Pi.add_apply, a2, Pi.add_apply, a3, prof_eq hx]
    have b2 : Sc A hL g x + (aff x : ℂ) + Sc A hL e x - (aff x : ℂ) = Sc A hL g x + Sc A hL e x := by ring
    rw [b2]
    have b3 := norm_add_le (Sc A hL g x) (Sc A hL e x)
    have b4 : ‖Sc A hL g x‖ ^ 2 ≤ A⁻¹ ^ 2 * B ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) b1 2
    have b5 := pow_le_pow_left₀ (norm_nonneg _) b3 2
    nlinarith [sq_nonneg (‖Sc A hL g x‖ - ‖Sc A hL e x‖)]
  have i1 := integrable_norm_sq_L2 (Sc A hL e)
  have i2 : IntegrableOn (fun x => 2 * (A⁻¹ ^ 2 * B ^ 2) + 2 * ‖Sc A hL e x‖ ^ 2) (Metric.ball (0 : Rd) 3) :=
    (integrable_const _).add (i1.integrableOn.const_mul 2)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) i2
    ((ae_restrict_iff' measurableSet_ball).2 h2)).trans ?_
  have h3 : ∫ x in Metric.ball (0 : Rd) 3, (2 * (A⁻¹ ^ 2 * B ^ 2) + 2 * ‖Sc A hL e x‖ ^ 2) =
      (∫ x in Metric.ball (0 : Rd) 3, 2 * (A⁻¹ ^ 2 * B ^ 2)) +
        ∫ x in Metric.ball (0 : Rd) 3, 2 * ‖Sc A hL e x‖ ^ 2 :=
    integral_add (integrable_const _) (i1.integrableOn.const_mul 2)
  rw [h3, setIntegral_const, smul_eq_mul, integral_const_mul]
  have h4 : ∫ x in Metric.ball (0 : Rd) 3, ‖Sc A hL e x‖ ^ 2 ≤ A⁻¹ ^ 2 * (L ^ d)⁻¹ * κ ^ 2 := by
    refine (setIntegral_le_integral i1 (Eventually.of_forall fun x => sq_nonneg _)).trans ?_
    rw [← SpectralConc.norm_sq_L2, Sc, norm_smul, mul_pow, coef_sq hA hL, norm_dilL2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) (by positivity)
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The sets of good data are nowhere dense.** -/
theorem good_nowhereDense [NeZero d] {p : ℕ} {σ β γ r s τ m : ℝ} (hσ : 0 ≤ σ) (hσd : 2 * σ < d)
    (hr : 1 < r) (hrs : r < s) (hsc : 2 * (p : ℝ) < ((d : ℝ) / 2 - σ) * (s - 1)) (hτ : 0 < τ) (hm : 0 ≤ m)
    (hst : StageProp d p σ γ r s) : IsNowhereDense (Good (d := d) p hσ β γ r s τ m) := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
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
  have hpi := Real.pi_pos
  obtain ⟨M, hM⟩ : ∃ M, M = e⁻¹ ^ 2 * ((2 * Real.pi) ^ (2 * σ) * m) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨T, ε, hT, hε, hmain⟩ := hst M hM0
  obtain ⟨a, ha⟩ : ∃ a, a = (d : ℝ) / 2 - σ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith
  rw [← ha] at hsc
  have hs1 : 0 < s - 1 := by linarith
  obtain ⟨V, hV⟩ : ∃ V, V = volume.real (Metric.ball (0 : Rd) 3) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ ENNReal.toReal_nonneg
  have q1 : 0 < a * (s - 1) := by positivity
  have q2 : 0 < a * (s - 1) - 2 * p := by linarith
  have q3 : 0 < a * (s - r) := mul_pos ha0 (by linarith)
  have q4 : 0 < 2 * a := by positivity
  -- choice of the scale
  obtain ⟨L, hL, hL1, f1, f2, f3, f4⟩ : ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧
      e ^ (1 - s) * T * L ^ (a * (s - 1)) < τ ∧ e ^ (1 - s) * L ^ (a * (s - 1) - 2 * p) < ε ∧
      |β| * e ^ (r - s) * L ^ (a * (s - r)) < ε ∧ e⁻¹ ^ 2 * B ^ 2 * V * L ^ (2 * a) < ε / 4 := by
    have h5 := ((ev_small (C := e ^ (1 - s) * T) q1 hτ).and (ev_small (C := e ^ (1 - s)) q2 hε)).and
      ((ev_small (C := |β| * e ^ (r - s)) q3 hε).and
      (ev_small (C := e⁻¹ ^ 2 * B ^ 2 * V) q4 (show 0 < ε / 4 by positivity)))
    have h6 : ∀ᶠ L : ℝ in 𝓝[>] 0, L ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
    obtain ⟨L, ⟨⟨g1, g2⟩, g3, g4⟩, g6⟩ := (h5.and h6).exists
    exact ⟨L, g6.1, g6.2, g1, g2, g3, g4⟩
  obtain ⟨A, hA⟩ : ∃ A, A = e * L ^ (-a) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hAq : ∀ q : ℝ, A ^ q = e ^ q * L ^ (-a * q) := fun q => by
    rw [hA, Real.mul_rpow he0.le (by positivity), ← Real.rpow_mul hL.le]
  have hAi : A⁻¹ ^ 2 = e⁻¹ ^ 2 * L ^ (2 * a) := by
    rw [hA, mul_inv, mul_pow, ← Real.rpow_neg hL.le, neg_neg, ← Real.rpow_natCast (L ^ a),
      ← Real.rpow_mul hL.le]
    congr 2; push_cast; ring
  -- the perturbed datum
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
  have hmem : w₁ + w₂ ∈ closure (Good (d := d) p hσ β γ r s τ m) := by
    refine hcl ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have : w₁ + w₂ - w₀ = (w₁ - w₀) + w₂ := by abel
    rw [this]
    have := norm_add_le (w₁ - w₀) w₂
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = √(ε / (4 * (A⁻¹ ^ 2 * (L ^ d)⁻¹))) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ2 : A⁻¹ ^ 2 * (L ^ d)⁻¹ * κ ^ 2 = ε / 4 := by
    rw [hκ, Real.sq_sqrt (by positivity)]; field_simp
  obtain ⟨w₃, ⟨u, hu1, hu2⟩, hw₃⟩ := Metric.mem_closure_iff.1 hmem κ hκ0
  rw [dist_eq_norm, norm_sub_rev] at hw₃
  -- the rescaled solution
  have hAT : A ^ (1 - s) * T ≤ τ := by
    have : A ^ (1 - s) * T = e ^ (1 - s) * T * L ^ (a * (s - 1)) := by
      rw [hAq, show -a * (1 - s) = a * (s - 1) by ring]; ring
    rw [this]; exact f1.le
  have hv := hu1.scale hA0 hL hT.le hAT
  have hδ : A ^ (1 - s) * (L ^ (2 * p))⁻¹ ≤ ε := by
    have : A ^ (1 - s) * (L ^ (2 * p))⁻¹ = e ^ (1 - s) * L ^ (a * (s - 1) - 2 * p) := by
      rw [hAq, show -a * (1 - s) = a * (s - 1) by ring, Real.rpow_sub hL, mul_assoc, div_eq_mul_inv,
        show (2 * (p : ℝ)) = ((2 * p : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [this]; exact f2.le
  have hβ : |β * A ^ (r - s)| ≤ ε := by
    have : |β * A ^ (r - s)| = |β| * e ^ (r - s) * L ^ (a * (s - r)) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hA0 _), hAq, show -a * (r - s) = a * (s - r) by ring]
      ring
    rw [this]; exact f3.le
  have hdat := rescaled_datum (κ := κ) hA0 hL hB0 hB (e := Bes hσ (w₃ - (w₁ + w₂)))
    ((norm_Bes_le hσ _).trans hw₃.le)
  have hsum : Bes hσ w₁ + toL2 (datum A hL (prof d)) + Bes hσ (w₃ - (w₁ + w₂)) = Bes hσ w₃ := by
    rw [← hw₂, Bes_sub, Bes_add]; abel
  rw [hsum, hκ2, hAi, ← hV] at hdat
  refine hmain _ _ _ _ (by positivity) hδ hβ (hdat.trans ?_) hv ?_
  · have : e⁻¹ ^ 2 * L ^ (2 * a) * B ^ 2 * V = e⁻¹ ^ 2 * B ^ 2 * V * L ^ (2 * a) := by ring
    rw [this]; linarith
  · filter_upwards [ae_time (Real.rpow_pos_of_pos hA0 (1 - s)) hAT hu2] with t ht
    have h7 := Hom_Sc hσ hm hA0 hL ht
    have h8 : A⁻¹ ^ 2 * L ^ (2 * σ - d) * ((2 * Real.pi) ^ (2 * σ) * m) = M := by
      rw [hAi, hM, mul_assoc (e⁻¹ ^ 2), ← Real.rpow_add hL]
      have : 2 * a + (2 * σ - d) = 0 := by rw [ha]; ring
      rw [this, Real.rpow_zero, mul_one]
    rwa [h8] at h7

/-- **Generic nonexistence, from the stage property.** -/
theorem generic_of_stage [NeZero d] {p : ℕ} {σ β γ r s : ℝ} (hσ : 0 ≤ σ) (hσd : 2 * σ < d)
    (hr : 1 < r) (hrs : r < s) (hsc : 2 * (p : ℝ) < ((d : ℝ) / 2 - σ) * (s - 1))
    (hst : StageProp d p σ γ r s) :
    ∀ᶠ w in residual (L2 d), ∀ (τ : ℝ) (u : ℝ → L2 d) (m : ℝ), 0 < τ →
      DistSol p 1 β γ r s τ (Bes hσ w) u →
        ¬ ∀ᵐ t ∂(volume.restrict (Icc 0 τ)), Hs σ (u t) ≤ ENNReal.ofReal m := by
  have h1 : IsMeagre (⋃ q : ℕ × ℕ, Good (d := d) p hσ β γ r s (1 / ((q.1 : ℝ) + 1)) q.2) := by
    refine isMeagre_iUnion fun q => ?_
    have h2 : IsNowhereDense (Good (d := d) p hσ β γ r s (1 / ((q.1 : ℝ) + 1)) q.2) :=
      good_nowhereDense hσ hσd hr hrs hsc (by positivity) (by positivity) hst
    exact isMeagre_iff_countable_union_isNowhereDense.2
      ⟨{Good (d := d) p hσ β γ r s (1 / ((q.1 : ℝ) + 1)) q.2}, by simpa using h2, countable_singleton _, by simp⟩
  filter_upwards [h1] with w hw τ u m hτ hu hb
  apply hw
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hτ
  obtain ⟨k, hk⟩ := exists_nat_ge m
  refine mem_iUnion.2 ⟨(n, k), u, hu.restrict hn.le, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hn.le) hb] with t ht
  exact ht.trans (ENNReal.ofReal_le_ofReal hk)

end ReyesMath.GC03
