import MathProofs.GC03Commute
import MathProofs.GC03NoBound

/-!
# The stage theorem when the nonlinearity is locally integrable on `H^k`

For an integer `k ≥ 1` with `(d-2k) s < 2d` a fixed mollification scale suffices, and no relation
between `k` and the order `p` of the operator is needed.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- Lipschitz dependence of `∫ W(t,x,v(x)) dx`. -/
theorem W_lip {W : ℝ × Rd × ℂ → ℝ} {K : ℝ} (hK : ∀ P Q, |W P - W Q| ≤ K * ‖P - Q‖) (hW : Continuous W)
    {K' R : ℝ} (hK' : ∀ P, |W P| ≤ K') (h0 : ∀ t x z, R ≤ ‖x‖ → W (t, x, z) = 0) (t : ℝ) {a b : Rd → ℂ}
    (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume)
    (hab : IntegrableOn (fun x => ‖a x - b x‖) (Metric.ball (0 : Rd) R)) :
    |(∫ x, W (t, x, a x)) - ∫ x, W (t, x, b x)| ≤ K * ∫ x in Metric.ball (0 : Rd) R, ‖a x - b x‖ := by
  have hone : Integrable ((Metric.ball (0 : Rd) R).indicator fun _ => K') :=
    locInt_indicator (integrableOn_const measure_ball_lt_top.ne)
  have hi : ∀ {c : Rd → ℂ}, AEStronglyMeasurable c volume → Integrable fun x => W (t, x, c x) := by
    intro c hc
    refine hone.mono' (hW.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk (aestronglyMeasurable_id.prodMk hc))) (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : Rd) R
    · rw [indicator_of_mem hx]; exact hK' _
    · rw [h0 _ _ _ (by rw [mem_ball_zero_iff] at hx; exact not_lt.1 hx), norm_zero, indicator_of_notMem hx]
  rw [← integral_sub (hi ha) (hi hb), ← Real.norm_eq_abs, ← integral_const_mul]
  rw [← integral_indicator measurableSet_ball]
  refine norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_ball).2 (hab.const_mul K))
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.ball (0 : Rd) R
  · rw [indicator_of_mem hx]
    refine (hK _ _).trans (le_of_eq ?_)
    congr 1
    simp [Prod.norm_def]
  · have hx' : R ≤ ‖x‖ := by rw [mem_ball_zero_iff] at hx; exact not_lt.1 hx
    rw [h0 _ _ _ hx', h0 _ _ _ hx', indicator_of_notMem hx, sub_zero, norm_zero]

/-- The mollified datum stays close to the datum. -/
theorem datum_moll [NeZero d] (n : ℕ) {v₀ : L2 d} {ε : ℝ} (hε : 0 < ε)
    (h : ∫ x in Metric.ball (0 : Rd) 3, ‖v₀ x - (aff x : ℂ)‖ ^ 2 ≤ ε) :
    IntegrableOn (fun x => ‖mo n v₀ x - v₀ x‖) (Metric.ball (0 : Rd) 2) ∧
      ∫ x in Metric.ball (0 : Rd) 2, ‖mo n v₀ x - v₀ x‖ ≤
        √ε * (volume.real (Metric.ball (0 : Rd) 3) + 1) +
          volume.real (Metric.ball (0 : Rd) 2) * (1 / ((n : ℝ) + 1)) := by
  have hf3 : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) 3)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hf2 : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hsub : Metric.ball (0 : Rd) 2 ⊆ Metric.ball (0 : Rd) 3 := Metric.ball_subset_ball (by norm_num)
  have hs0 : 0 < √ε := Real.sqrt_pos.2 hε
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ha : Continuous fun x : Rd => (aff x : ℂ) := Complex.continuous_ofReal.comp aff_smooth.continuous
  have i2 := aff_intOn v₀ 3
  -- the `L¹` distance on the larger ball
  have hpt : ∀ x : Rd, ‖v₀ x - (aff x : ℂ)‖ ≤ (√ε + ‖v₀ x - (aff x : ℂ)‖ ^ 2 / √ε) / 2 := fun x => by
    have h3 : 0 ≤ (‖v₀ x - (aff x : ℂ)‖ - √ε) ^ 2 / √ε := by positivity
    have h4 : (‖v₀ x - (aff x : ℂ)‖ - √ε) ^ 2 / √ε =
        ‖v₀ x - (aff x : ℂ)‖ ^ 2 / √ε - 2 * ‖v₀ x - (aff x : ℂ)‖ + √ε := by field_simp; ring
    linarith
  have i3 : IntegrableOn (fun x => (√ε + ‖v₀ x - (aff x : ℂ)‖ ^ 2 / √ε) / 2) (Metric.ball (0 : Rd) 3) :=
    ((integrable_const _).add (i2.div_const _)).div_const 2
  have i1 : IntegrableOn (fun x => ‖v₀ x - (aff x : ℂ)‖) (Metric.ball (0 : Rd) 3) := by
    refine i3.mono' (((Lp.aestronglyMeasurable v₀).sub ha.aestronglyMeasurable).norm.restrict)
      (Eventually.of_forall fun x => ?_)
    rw [norm_norm]; exact hpt x
  have b1 : ∫ x in Metric.ball (0 : Rd) 3, ‖v₀ x - (aff x : ℂ)‖ ≤
      √ε * (volume.real (Metric.ball (0 : Rd) 3) + 1) / 2 := by
    refine (integral_mono i1 i3 hpt).trans ?_
    have e1 : ∫ x in Metric.ball (0 : Rd) 3, (√ε + ‖v₀ x - (aff x : ℂ)‖ ^ 2 / √ε) =
        (∫ x in Metric.ball (0 : Rd) 3, √ε) + ∫ x in Metric.ball (0 : Rd) 3, ‖v₀ x - (aff x : ℂ)‖ ^ 2 / √ε :=
      integral_add (integrable_const _) (i2.div_const _)
    rw [integral_div, e1, setIntegral_const, smul_eq_mul, integral_div]
    have h5 : (∫ x in Metric.ball (0 : Rd) 3, ‖v₀ x - (aff x : ℂ)‖ ^ 2) / √ε ≤ √ε := by
      rw [div_le_iff₀ hs0, Real.mul_self_sqrt hε.le]; exact h
    linarith
  -- the mollification
  obtain ⟨k, hk⟩ : ∃ k : Rd → ℝ, k = (Metric.ball (0 : Rd) 3).indicator fun x => ‖v₀ x - (aff x : ℂ)‖ := ⟨_, rfl⟩
  have hki : Integrable k := hk ▸ locInt_indicator i1
  have hk0 : ∀ x, 0 ≤ k x := fun x => hk ▸ indicator_nonneg (fun _ _ => norm_nonneg _) x
  obtain ⟨m1, m2⟩ := mo_integrable n hki
  have hm : ∀ x ∈ Metric.ball (0 : Rd) 2, ‖mo n v₀ x - v₀ x‖ ≤ mo n k x + t + k x := by
    intro x hx
    have i0 : Integrable fun y => rn n (y - x) := (rn_int n).comp_sub_right x
    have c1 : mo n v₀ x - (aff x : ℂ) = ∫ y, rn n (y - x) • (v₀ y - (aff x : ℂ)) := by
      simp only [smul_sub]
      rw [integral_sub (mo_slice n (locInt_L2 v₀) x) (i0.smul_const _), integral_smul_const,
        integral_sub_right_eq_self (fun y => rn n y), rn_integral, one_smul]; rfl
    have c2 : ‖mo n v₀ x - (aff x : ℂ)‖ ≤ mo n k x + t := by
      rw [c1]
      have j1 : Integrable fun y => rn n (y - x) * k y + rn n (y - x) * t :=
        (mo_slice n hki.locallyIntegrable x).add (i0.mul_const t)
      refine (norm_integral_le_of_norm_le j1 (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
      · rw [norm_smul, Real.norm_of_nonneg (rn_nonneg n _), ← mul_add]
        by_cases hy : 1 / ((n : ℝ) + 1) ≤ ‖y - x‖
        · rw [rn_zero' n hy]; simp
        · refine mul_le_mul_of_nonneg_left ?_ (rn_nonneg n _)
          have hy' : ‖y - x‖ ≤ t := ht ▸ (not_le.1 hy).le
          have ht1 : t ≤ 1 := by
            rw [ht, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
          have hyB : y ∈ Metric.ball (0 : Rd) 3 := by
            rw [mem_ball_zero_iff] at hx ⊢
            have := norm_add_le (y - x) x
            rw [sub_add_cancel] at this; linarith
          rw [hk, indicator_of_mem hyB]
          have d1 : ‖((aff y : ℝ) : ℂ) - (aff x : ℂ)‖ ≤ t := by
            rw [← Complex.ofReal_sub, Complex.norm_real]
            have d2 : aff y - aff x = (y - x) 0 / 8 := by rw [aff, aff, PiLp.sub_apply]; ring
            have d3 : ‖(y - x) 0‖ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) 0
            rw [d2, norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
            linarith [norm_nonneg ((y - x) 0)]
          have d4 : v₀ y - (aff x : ℂ) = (v₀ y - (aff y : ℂ)) + ((aff y : ℂ) - (aff x : ℂ)) := by ring
          rw [d4]
          exact (norm_add_le _ _).trans (by linarith)
      · have j2 : Integrable fun y => rn n (y - x) * k y := mo_slice n hki.locallyIntegrable x
        rw [integral_add j2 (i0.mul_const t), integral_mul_const,
          integral_sub_right_eq_self (fun y => rn n y), rn_integral, one_mul]; rfl
    have c3 : ‖v₀ x - (aff x : ℂ)‖ = k x := by rw [hk, indicator_of_mem (hsub hx)]
    have c4 : mo n v₀ x - v₀ x = (mo n v₀ x - (aff x : ℂ)) - (v₀ x - (aff x : ℂ)) := by ring
    rw [c4]
    exact (norm_sub_le _ _).trans (by rw [c3]; linarith)
  have i5 : IntegrableOn (fun x => mo n k x + t + k x) (Metric.ball (0 : Rd) 2) :=
    (m1.integrableOn.add (integrable_const t)).add hki.integrableOn
  have i6 : IntegrableOn (fun x => ‖mo n v₀ x - v₀ x‖) (Metric.ball (0 : Rd) 2) := by
    refine i5.mono' ?_ ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => ?_))
    · exact (((mo_smooth n (locInt_L2 v₀)).continuous.aestronglyMeasurable).sub
        (Lp.aestronglyMeasurable v₀)).norm.restrict
    · rw [norm_norm]; exact hm x hx
  refine ⟨i6, (setIntegral_mono_on i6 i5 measurableSet_ball hm).trans ?_⟩
  have e2 : ∫ x in Metric.ball (0 : Rd) 2, (mo n k x + t + k x) =
      (∫ x in Metric.ball (0 : Rd) 2, mo n k x) + volume.real (Metric.ball (0 : Rd) 2) * t +
        ∫ x in Metric.ball (0 : Rd) 2, k x := by
    have k1 : IntegrableOn (fun x => mo n k x + t) (Metric.ball (0 : Rd) 2) :=
      m1.integrableOn.add (integrable_const t)
    have k2 : IntegrableOn (fun _ => t) (Metric.ball (0 : Rd) 2) := integrable_const t
    rw [integral_add k1 hki.integrableOn, integral_add m1.integrableOn k2, setIntegral_const, smul_eq_mul]
  have hik : ∫ x, k x = ∫ x in Metric.ball (0 : Rd) 3, ‖v₀ x - (aff x : ℂ)‖ := by
    rw [hk, integral_indicator measurableSet_ball]
  have b2 := setIntegral_le_integral (s := Metric.ball (0 : Rd) 2) m1
    (Eventually.of_forall fun x => integral_nonneg fun y => mul_nonneg (rn_nonneg n _) (hk0 y))
  have b3 := setIntegral_le_integral (s := Metric.ball (0 : Rd) 2) hki (Eventually.of_forall hk0)
  rw [m2, hik] at b2
  rw [hik] at b3
  rw [e2, ← ht]
  linarith

/-- The rate of change at a fixed mollification scale. -/
theorem Jn_small {W : ℝ × Rd × ℂ → ℝ} {K R A E : ℝ} (hK0 : 0 ≤ K) (hK : ∀ P, ‖aW W P‖ ≤ K)
    (hR : ∀ P : ℝ × Rd × ℂ, R ≤ ‖P.2.1‖ → fderiv ℝ W P = 0) {p : ℕ} {δ β γ r s t : ℝ} (hδ : 0 ≤ δ)
    (hODE : ∀ x z, fderiv ℝ W (t, x, z) (1, 0, -I * Fnl 0 γ r s z) = 0) {f : L2 d} {n : ℕ}
    (hA : ∀ x, ‖form p f (toL2 (rx n x))‖ ≤ A)
    (hi : IntegrableOn (fun x => ‖mo n (fun y => Fnl β γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖)
      (Metric.ball (0 : Rd) R))
    (hE : ∫ x in Metric.ball (0 : Rd) R, ‖mo n (fun y => Fnl β γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖ ≤ E) :
    |Jn W p δ β γ r s t f n| ≤ K * (δ * A * volume.real (Metric.ball (0 : Rd) R) + E) := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have i1 : IntegrableOn (fun x => K * (δ * A + ‖mo n (fun y => Fnl β γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖))
      (Metric.ball (0 : Rd) R) := ((integrable_const _).add hi).const_mul K
  rw [Jn, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_ball).2 i1)
    (Eventually.of_forall fun x => ?_)).trans ?_
  · by_cases hx : x ∈ Metric.ball (0 : Rd) R
    · rw [indicator_of_mem hx]
      have h1 := hODE x (mo n f x)
      have h2 : ((1 : ℝ), (0 : Rd), rhs p δ β γ r s f (toL2 (rx n x))) =
          ((1 : ℝ), (0 : Rd), -I * Fnl 0 γ r s (mo n f x)) +
            ((0 : ℝ), (0 : Rd), rhs p δ β γ r s f (toL2 (rx n x)) + I * Fnl 0 γ r s (mo n f x)) := by
        ext <;> simp
      rw [h2, map_add, h1, zero_add, ← aW_re, Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      refine mul_le_mul (hK _) ?_ (norm_nonneg _) hK0
      have h3 : rhs p δ β γ r s f (toL2 (rx n x)) + I * Fnl 0 γ r s (mo n f x) =
          -I * ((δ : ℂ) * form p f (toL2 (rx n x)) +
            (mo n (fun y => Fnl β γ r s (f y)) x - Fnl 0 γ r s (mo n f x))) := by rw [rhs_rx]; ring
      rw [h3, norm_mul, norm_neg, Complex.norm_I, one_mul]
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ]
      exact mul_le_mul_of_nonneg_left (hA x) hδ
    · rw [indicator_of_notMem hx, hR (t, x, mo n f x) (by rw [mem_ball_zero_iff] at hx; exact not_lt.1 hx)]
      simp
  · rw [integral_indicator measurableSet_ball, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    have e1 : ∫ x in Metric.ball (0 : Rd) R, (δ * A +
        ‖mo n (fun y => Fnl β γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖) =
        (∫ x in Metric.ball (0 : Rd) R, δ * A) + ∫ x in Metric.ball (0 : Rd) R,
          ‖mo n (fun y => Fnl β γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖ :=
      integral_add (integrable_const _) hi
    rw [e1, setIntegral_const, smul_eq_mul]
    linarith

end ReyesMath.GC03
