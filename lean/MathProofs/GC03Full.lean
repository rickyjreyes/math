import MathProofs.GC03Classify

/-!
# The classification without exceptional parameters

We consider distributional solutions which are bounded in `H^p` and whose nonlinearity is bounded in time with
values in `L^q_loc` for some `q > 1`.  In this class the threshold `(d-2p)(s-1) ≤ 4p` is exact for every
`d`, every integer `p ≥ 1` and all real `1 < r < s`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- Solutions on `[0,T]` which are bounded in `H^p` and whose nonlinearity is bounded in `L^q_loc` for some
`q > 1`. -/
def LqSol (p : ℕ) (β γ r s T : ℝ) (u₀ : L2 d) (u : ℝ → L2 d) : Prop :=
  BddSol p p β γ r s T u₀ u ∧ ∃ q : ℝ, 1 < q ∧ ∀ R : ℝ, ∃ G : ℝ, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
    IntegrableOn (fun x => ‖u t x‖ ^ (s * q)) (Metric.ball (0 : Rd) R) ∧
      ∫ x in Metric.ball (0 : Rd) R, ‖u t x‖ ^ (s * q) ≤ G

/-- A lower exponent on a bounded set. -/
theorem lower_exponent {a b G : ℝ} (ha : 0 < a) (hab : a ≤ b) {f : L2 d}
    (h1 : IntegrableOn (fun x => ‖f x‖ ^ b) (Metric.ball (0 : Rd) 1))
    (h2 : ∫ x in Metric.ball (0 : Rd) 1, ‖f x‖ ^ b ≤ G) :
    IntegrableOn (fun x => ‖f x‖ ^ a) (Metric.ball (0 : Rd) 1) ∧
      ∫ x in Metric.ball (0 : Rd) 1, ‖f x‖ ^ a ≤ volume.real (Metric.ball (0 : Rd) 1) + G := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have i1 : IntegrableOn (fun x => 1 + ‖f x‖ ^ b) (Metric.ball (0 : Rd) 1) :=
    (integrable_const (1 : ℝ)).add h1
  have hpt : ∀ x, ‖f x‖ ^ a ≤ 1 + ‖f x‖ ^ b := fun x => rpow_le_one_add (norm_nonneg _) ha.le hab
  have i2 : IntegrableOn (fun x => ‖f x‖ ^ a) (Metric.ball (0 : Rd) 1) := by
    refine i1.mono' ((Real.continuous_rpow_const ha.le).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f).norm).restrict (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact hpt x
  refine ⟨i2, (integral_mono i2 i1 hpt).trans ?_⟩
  have k1 : IntegrableOn (fun _ => (1 : ℝ)) (Metric.ball (0 : Rd) 1) := integrable_const 1
  rw [integral_add k1 h1, setIntegral_const, smul_eq_mul, mul_one]
  linarith

/-- If `(d-2p) s ≥ 2d`, a residual set of data of `H^p` is not in `L^{sq}_loc` for any `q > 1`, and has no
solution whose nonlinearity is bounded in `L^q_loc` for some `q > 1`. -/
theorem generic_trace_Lq {p : ℕ} {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s)
    (h : 2 * (d : ℝ) ≤ ((d : ℝ) - 2 * p) * s) (hd0 : d ≠ 0) :
    ∀ᶠ w in residual (L2 d), ∀ (τ : ℝ) (u : ℝ → L2 d), 0 < τ →
      ¬ LqSol p β γ r s τ (Bes (Nat.cast_nonneg p) w) u := by
  have hs : 1 < s := hr.trans hrs
  have hd : NeZero d := ⟨hd0⟩
  have hd1 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hpd : 2 * (p : ℝ) < d := by
    by_contra hc
    nlinarith [mul_nonneg (by linarith [not_lt.1 hc] : 0 ≤ 2 * (p : ℝ) - d) (by linarith : 0 ≤ s)]
  have hq : ∀ n : ℕ, (1 : ℝ) < 1 + 1 / (n + 1) := fun n => by
    have : (0 : ℝ) < 1 / (n + 1) := by positivity
    linarith
  have key : ∀ᶠ w in residual (L2 d), ∀ n : ℕ, ∀ m : ℝ,
      ¬ Tame (s * (1 + 1 / ((n : ℝ) + 1))) m (Bes (Nat.cast_nonneg (α := ℝ) p) w) := by
    rw [eventually_countable_forall]
    intro n
    have h1 := hq n
    refine generic_not_tame (Nat.cast_nonneg p) hpd (by nlinarith) ?_
    have h2 : 0 < ((d : ℝ) - 2 * p) * s := by linarith
    have h3 := mul_lt_mul_of_pos_left h1 h2
    rw [mul_one, mul_assoc] at h3
    linarith
  filter_upwards [key] with w hw τ u hτ ⟨⟨h1, _⟩, q, hq1, h2⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hq1)
  obtain ⟨G, hG⟩ := h2 1
  have h3 := hq n
  have h4 : s * (1 + 1 / ((n : ℝ) + 1)) ≤ s * q := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine hw n _ (h1.tame_exp (G := volume.real (Metric.ball (0 : Rd) 1) + G) (by nlinarith) hτ ?_)
  filter_upwards [hG] with t ht
  exact lower_exponent (by positivity) h4 ht.1 ht.2

/-- **Generic nonexistence for every supercritical parameter.** -/
theorem generic_Lq {p : ℕ} (hp : 1 ≤ p) {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : γ ≠ 0)
    (h : 4 * (p : ℝ) < ((d : ℝ) - 2 * p) * (s - 1)) :
    ∀ᶠ w in residual (L2 d), ∀ (τ : ℝ) (u : ℝ → L2 d), 0 < τ →
      ¬ LqSol p β γ r s τ (Bes (Nat.cast_nonneg p) w) u := by
  rcases lt_or_ge (((d : ℝ) - 2 * p) * s) (2 * d) with h1 | h1
  · filter_upwards [generic_Hp (β := β) hp hr hrs hγ h (Or.inr h1)] with w hw τ u hτ h2
    exact hw τ u hτ h2.1
  · refine generic_trace_Lq hr hrs h1 ?_
    rintro rfl
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    norm_num at h
    nlinarith

/-- For `(d-2p)(s-1) ≤ 4p` every datum of `H^p` has a global solution in the class `LqSol`; it conserves
the mass, has nonincreasing energy relative to the datum and is bounded in `H^p` for all times. -/
theorem every_datum_Lq {p : ℕ} (hp : 1 ≤ p) {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ)
    (h : ((d : ℝ) - 2 * p) * (s - 1) ≤ 4 * p) {u₀ : L2 d} (hu : Hs p u₀ < ⊤) :
    ∃ u : ℝ → L2 d, u 0 = u₀ ∧ (∀ T, 0 ≤ T → WeakSol p 1 β γ r s T u) ∧ (∀ t, 0 ≤ t → ‖u t‖ = ‖u₀‖) ∧
      (∃ R : ℝ, ∀ t, 0 ≤ t → Hs p (u t) ≤ ENNReal.ofReal R) ∧ ∀ T, 0 ≤ T → LqSol p β γ r s T u₀ u := by
  have hs : 1 < s := hr.trans hrs
  obtain ⟨u, u0, hw, hmass, hR, h1⟩ := every_datum_global (β := β) hp hr hrs hγ h hu
  refine ⟨u, u0, hw, hmass, hR, fun T hT => ⟨(h1 T hT).1, (s + 1) / s, ?_, fun R => ?_⟩⟩
  · rw [one_lt_div (by linarith)]; linarith
  · obtain ⟨B, hB⟩ := weakSol_bounded hr hrs hγ (hw T hT)
    have e : s * ((s + 1) / s) = s + 1 := by field_simp
    rw [e]
    refine ⟨B, (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_)⟩
    have h2 := hB t ht
    refine ⟨h2.1.pow.integrableOn, ?_⟩
    exact (setIntegral_le_integral h2.1.pow (Eventually.of_forall fun x => by
      simp only [Pi.zero_apply]; positivity)).trans h2.2.2.2

/-- **Classification for all parameters.**  Let `p ≥ 1`, `1 < r < s`, `γ > 0` and `β` be real. Every datum of
`H^p(ℝ^d)` has a global solution which on every `[0,T]` is bounded in `H^p` with nonlinearity bounded in
`L^q_loc` for some `q > 1`, if and only if `(d-2p)(s-1) ≤ 4p`.  Otherwise a residual set of data of `H^p`
has no such solution on any interval `[0,τ]`, `τ > 0`. -/
theorem full_classification {p : ℕ} (hp : 1 ≤ p) {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ) :
    ((∀ u₀ : L2 d, Hs p u₀ < ⊤ → ∃ u : ℝ → L2 d, ∀ T, 0 ≤ T → LqSol p β γ r s T u₀ u) ↔
      ((d : ℝ) - 2 * p) * (s - 1) ≤ 4 * p) ∧
    (4 * (p : ℝ) < ((d : ℝ) - 2 * p) * (s - 1) → ∀ᶠ w in residual (L2 d), ∀ (τ : ℝ) (u : ℝ → L2 d),
      0 < τ → ¬ LqSol p β γ r s τ (Bes (Nat.cast_nonneg p) w) u) := by
  refine ⟨⟨fun h => ?_, fun h u₀ hu => ?_⟩, generic_Lq hp hr hrs hγ.ne'⟩
  · by_contra hcon
    obtain ⟨w, hw⟩ := (dense_of_mem_residual
      (generic_Lq (β := β) hp hr hrs hγ.ne' (not_le.1 hcon))).nonempty
    obtain ⟨u, hu⟩ := h (Bes (Nat.cast_nonneg p) w) (by rw [Hs_Bes]; exact ENNReal.ofReal_lt_top)
    exact hw 1 u one_pos (hu 1 zero_le_one)
  · obtain ⟨u, -, -, -, -, h1⟩ := every_datum_Lq (β := β) hp hr hrs hγ h hu
    exact ⟨u, h1⟩

end ReyesMath.GC03
