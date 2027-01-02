import MathProofs.GC03Trace
import MathProofs.GC03Stage3
import MathProofs.GC03Sharp

/-!
# Global existence in `H^p` for every datum: the classification

An `HpSol` on `[0,T]` is a distributional solution which is bounded in `H^p` and whose nonlinearity is
bounded in time with values in `L¹_loc`. The second requirement is automatic when `(d-2p)s < 2d`, and the
negative results below are stated without it in that case.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- Distributional solutions on `[0,T]` bounded in `H^σ`. -/
def BddSol (p : ℕ) (σ β γ r s T : ℝ) (u₀ : L2 d) (u : ℝ → L2 d) : Prop :=
  DistSol p 1 β γ r s T u₀ u ∧
    ∃ m : ℝ, ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Hs σ (u t) ≤ ENNReal.ofReal m

/-- Solutions on `[0,T]` which are bounded in `H^p` and whose nonlinearity is bounded in `L¹_loc`. -/
def HpSol (p : ℕ) (β γ r s T : ℝ) (u₀ : L2 d) (u : ℝ → L2 d) : Prop :=
  BddSol p p β γ r s T u₀ u ∧ ∀ R : ℝ, ∃ G : ℝ, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
    ∫ x in Metric.ball (0 : Rd) R, ‖u t x‖ ^ s ≤ G

/-! ### Energy solutions are distributional solutions -/

theorem energy_local {p : ℕ} {s B : ℝ} (hs : 1 < s) {f : L2 d} (hf : f ∈ Bd (d := d) p s B) (R : ℝ) :
    IntegrableOn (fun x => ‖f x‖ ^ s) (Metric.ball (0 : Rd) R) ∧
      ∫ x in Metric.ball (0 : Rd) R, ‖f x‖ ^ s ≤ volume.real (Metric.ball (0 : Rd) R) + B := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have i1 : IntegrableOn (fun x => 1 + ‖f x‖ ^ (s + 1)) (Metric.ball (0 : Rd) R) :=
    (integrable_const (1 : ℝ)).add hf.1.pow.integrableOn
  have hpt : ∀ x, ‖f x‖ ^ s ≤ 1 + ‖f x‖ ^ (s + 1) := fun x =>
    rpow_le_one_add (norm_nonneg _) (by linarith) (by linarith)
  have i2 : IntegrableOn (fun x => ‖f x‖ ^ s) (Metric.ball (0 : Rd) R) := by
    refine i1.mono' ((Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f).norm).restrict (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact hpt x
  refine ⟨i2, (integral_mono i2 i1 hpt).trans ?_⟩
  have k1 : IntegrableOn (fun _ => (1 : ℝ)) (Metric.ball (0 : Rd) R) := integrable_const 1
  rw [integral_add k1 hf.1.pow.integrableOn, setIntegral_const, smul_eq_mul, mul_one]
  have := (setIntegral_le_integral (s := Metric.ball (0 : Rd) R) hf.1.pow
    (Eventually.of_forall fun x => by positivity)).trans hf.2.2.2
  linarith

theorem WeakSol.distSol {p : ℕ} {β γ r s T B : ℝ} (hs : 1 < s) (hT : 0 ≤ T) {u : ℝ → L2 d}
    (h : WeakSol p 1 β γ r s T u) (hB : ∀ t ∈ Icc 0 T, u t ∈ Bd (d := d) p s B) :
    DistSol p 1 β γ r s T (u 0) u where
  loc R := ⟨fun _ => volume.real (Metric.ball (0 : Rd) R) + B, integrableOn_const (by simp),
    (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => energy_local hs (hB t ht) R)⟩
  int η _ := by
    have := h.int (toL2 η) (inX_toL2 p hs η)
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hT] at this
  weak η _ := (ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall fun t ht => h.weak (toL2 η) (inX_toL2 p hs η) t ht)

theorem kin_of_Hs {p : ℕ} {u : L2 d} (h : Hs p u < ⊤) :
    Integrable fun ξ => freq ξ ^ (2 * p) * ‖fourierL2 u ξ‖ ^ 2 := by
  obtain ⟨h1, -⟩ := Hs_fin (ENNReal.toReal_nonneg (a := Hs p u)) (ENNReal.ofReal_toReal h.ne).ge
  refine (h1.const_mul ((2 * Real.pi) ^ (2 * p))).mono' ((continuous_freq.pow _).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable _).norm.pow 2)) (Eventually.of_forall fun ξ => ?_)
  have h2 := freq_nonneg ξ
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [freq, mul_pow, pow_mul ‖ξ‖]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p) (by positivity)

/-- Weak energy solutions are bounded in the energy space. -/
theorem weakSol_bounded {p : ℕ} {β γ r s T : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ)
    {u : ℝ → L2 d} (h : WeakSol p 1 β γ r s T u) : ∃ B : ℝ, ∀ t ∈ Icc 0 T, u t ∈ Bd (d := d) p s B := by
  have hs : 0 < s + 1 := by linarith
  obtain ⟨C, hC0, hC⟩ := energy_coercive (d := d) p (β := β) hr hrs (half_pos hγ)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = |energy p 1 β γ r s (u 0)| + C * ‖u 0‖ ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨‖u 0‖ + 2 * Q + 2 * (s + 1) / γ * Q, fun t ht => ?_⟩
  have h1 := hC _ (h.mem t ht)
  have h2 := h.energy t ht
  have h3 := h.mass t ht
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) hC0
  have h5 : energy p 1 β (γ / 2) r s (u t) = energy p 1 β γ r s (u t) - γ / (2 * (s + 1)) * Pw (s + 1) (u t) := by
    rw [energy, energy]; field_simp; ring
  have h6 := Kin_nonneg p (u t)
  have h7 := Pw_nonneg (s + 1) (u t)
  have h8 : 0 ≤ γ / (2 * (s + 1)) * Pw (s + 1) (u t) := by positivity
  have h9 := le_abs_self (energy p 1 β γ r s (u 0))
  have h10 : Kin p (u t) / 2 + γ / (2 * (s + 1)) * Pw (s + 1) (u t) ≤ Q := by rw [hQ]; linarith
  have h11 : 0 ≤ 2 * (s + 1) / γ * Q := by positivity
  refine ⟨h.mem t ht, by linarith, by linarith [norm_nonneg (u 0)], ?_⟩
  have h12 : Pw (s + 1) (u t) ≤ 2 * (s + 1) / γ * Q := by
    have : Pw (s + 1) (u t) = 2 * (s + 1) / γ * (γ / (2 * (s + 1)) * Pw (s + 1) (u t)) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [norm_nonneg (u 0)]

/-! ### The positive half -/

/-- **Global existence for every datum when `(d-2p)(s-1) ≤ 4p`.** -/
theorem every_datum_global {p : ℕ} (hp : 1 ≤ p) {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ)
    (h : ((d : ℝ) - 2 * p) * (s - 1) ≤ 4 * p) {u₀ : L2 d} (hu : Hs p u₀ < ⊤) :
    ∃ u : ℝ → L2 d, u 0 = u₀ ∧ (∀ T, 0 ≤ T → WeakSol p 1 β γ r s T u) ∧ (∀ t, 0 ≤ t → ‖u t‖ = ‖u₀‖) ∧
      (∃ R : ℝ, ∀ t, 0 ≤ t → Hs p (u t) ≤ ENNReal.ofReal R) ∧ ∀ T, 0 ≤ T → HpSol p β γ r s T u₀ u := by
  have hs : 1 < s := hr.trans hrs
  have h1 : Hs p u₀ ≤ ENNReal.ofReal (Hs p u₀).toReal := (ENNReal.ofReal_toReal hu.ne).ge
  have hX : InX p s u₀ := by
    obtain ⟨G, -, hG⟩ := sobolev (d := d) hp hs h (ENNReal.toReal_nonneg (a := Hs p u₀))
    exact ⟨kin_of_Hs hu, (hG u₀ h1).1⟩
  obtain ⟨u, u0, hw, hmass, B, hB⟩ := exists_global (β := β) hp hr hrs hγ hX
  obtain ⟨R, hR⟩ := apriori_bound (d := d) (β := β) hp hr hrs hγ h (Hs p u₀).toReal
  have hR' : ∀ t, 0 ≤ t → Hs p (u t) ≤ ENNReal.ofReal R := fun t ht =>
    hR t u (hw t ht) (by rw [u0]; exact h1) t ⟨ht, le_rfl⟩
  refine ⟨u, u0, hw, hmass, ⟨R, hR'⟩, fun T hT => ⟨⟨?_, R, ?_⟩, fun ρ => ⟨volume.real (Metric.ball (0 : Rd) ρ) + B, ?_⟩⟩⟩
  · rw [← u0]; exact (hw T hT).distSol hs hT fun t ht => hB t ht.1
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => hR' t ht.1)
  · exact (ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun t ht => (energy_local hs (hB t ht.1) ρ).2)

/-! ### The negative half -/

/-- **Generic nonexistence, `σ ≥ 2p - 1`.**  For `max(1, 2p-1) ≤ σ < d/2 - 2p/(s-1)` and a residual set of
data `Bes w` of `H^σ`, no distributional solution is bounded in `H^σ` on any interval `[0,τ]`. -/
theorem generic_high {p : ℕ} (hp : 1 ≤ p) {σ β γ r s : ℝ} (h1 : 2 * (p : ℝ) - 1 ≤ σ) (hr : 1 < r)
    (hrs : r < s) (hγ : γ ≠ 0) (hsc : 2 * (p : ℝ) < ((d : ℝ) / 2 - σ) * (s - 1)) (hσ : 0 ≤ σ) :
    ∀ᶠ w in residual (L2 d), ∀ (τ : ℝ) (u : ℝ → L2 d), 0 < τ → ¬ BddSol p σ β γ r s τ (Bes hσ w) u := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hσd : 2 * σ < d := by
    by_contra hc
    nlinarith [mul_nonneg (by linarith [not_lt.1 hc] : 0 ≤ σ - (d : ℝ) / 2) (by linarith : 0 ≤ s - 1)]
  have hd : NeZero d := ⟨by rintro rfl; norm_num at hσd; linarith⟩
  filter_upwards [generic_of_stage (β := β) hσ hσd hr hrs hsc (stage h1 (by linarith) hσd hγ hr hrs)]
    with w hw τ u hτ ⟨h2, m, h3⟩
  exact hw τ u m hτ h2 h3

/-- **Generic nonexistence, `σ ≥ 1` and `(d-2σ)s < 2d`.**  For real `σ` with `1 ≤ σ < d/2 - 2p/(s-1)` and
`(d-2σ)s < 2d`, and a residual set of data `Bes w` of `H^σ`, no distributional solution is bounded in `H^σ`
on any interval `[0,τ]`. -/
theorem generic_low {p : ℕ} {σ : ℝ} (h1 : 1 ≤ σ) {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : γ ≠ 0)
    (hσd : 2 * σ < d) (hsc : 2 * (p : ℝ) < ((d : ℝ) / 2 - σ) * (s - 1))
    (hs2 : ((d : ℝ) - 2 * σ) * s < 2 * d) (hσ : 0 ≤ σ) :
    ∀ᶠ w in residual (L2 d), ∀ (τ : ℝ) (u : ℝ → L2 d), 0 < τ → ¬ BddSol p σ β γ r s τ (Bes hσ w) u := by
  have hd : NeZero d := ⟨by rintro rfl; norm_num at hσd; linarith⟩
  filter_upwards [generic_of_stage (β := β) hσ hσd hr hrs hsc (stage_low h1 hσd hγ hr hrs hs2)]
    with w hw τ u hτ ⟨h2, m, h3⟩
  exact hw τ u m hτ h2 h3

/-- **Generic nonexistence in `H^p`.**  If `(d-2p)(s-1) > 4p`, and `p = 1` or `(d-2p)s < 2d`, then for a
residual set of data `Bes w` of `H^p` no distributional solution is bounded in `H^p` on any `[0,τ]`. -/
theorem generic_Hp {p : ℕ} (hp : 1 ≤ p) {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : γ ≠ 0)
    (h : 4 * (p : ℝ) < ((d : ℝ) - 2 * p) * (s - 1)) (hc : p = 1 ∨ ((d : ℝ) - 2 * p) * s < 2 * d) :
    ∀ᶠ w in residual (L2 d), ∀ (τ : ℝ) (u : ℝ → L2 d), 0 < τ →
      ¬ BddSol p p β γ r s τ (Bes (Nat.cast_nonneg p) w) u := by
  have hsc : 2 * (p : ℝ) < ((d : ℝ) / 2 - p) * (s - 1) := by linarith
  rcases hc with hc | hc
  · exact generic_high hp (by rw [hc]; norm_num) hr hrs hγ hsc _
  · refine generic_low (by exact_mod_cast hp) hr hrs hγ ?_ hsc hc _
    by_contra hd
    nlinarith [mul_nonneg (by linarith [not_lt.1 hd] : 0 ≤ 2 * (p : ℝ) - d) (by linarith : 0 ≤ s - 1),
      Nat.cast_nonneg (α := ℝ) p]

/-- If `(d-2p) s > 2d`, a residual set of data of `H^p` has no solution with nonlinearity bounded in
`L¹_loc`, because such data are not in `L^s_loc`. -/
theorem generic_trace {p : ℕ} {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s)
    (h : 2 * (d : ℝ) < ((d : ℝ) - 2 * p) * s) :
    ∀ᶠ w in residual (L2 d), ∀ (τ : ℝ) (u : ℝ → L2 d), 0 < τ →
      ¬ HpSol p β γ r s τ (Bes (Nat.cast_nonneg p) w) u := by
  have hs : 1 < s := hr.trans hrs
  have hpd : 2 * (p : ℝ) < d := by
    by_contra hd
    nlinarith [mul_nonneg (by linarith [not_lt.1 hd] : 0 ≤ 2 * (p : ℝ) - d) (by linarith : 0 ≤ s),
      Nat.cast_nonneg (α := ℝ) d]
  have hd : NeZero d := ⟨by rintro rfl; norm_num at hpd; linarith [Nat.cast_nonneg (α := ℝ) p]⟩
  filter_upwards [generic_not_tame (Nat.cast_nonneg p) hpd hs h] with w hw τ u hτ ⟨⟨h1, _⟩, h2⟩
  obtain ⟨G, hG⟩ := h2 1
  exact hw G (h1.tame hs hτ hG)

/-- **Classification.**  Let `p ≥ 1`, `1 < r < s`, `γ > 0`, `β` real, and if `p ≥ 2` let `(d-2p)s ≠ 2d`.
Every datum of `H^p(ℝ^d)` has a global solution which on every `[0,T]` is bounded in `H^p` with
nonlinearity bounded in `L¹_loc` if and only if `(d-2p)(s-1) ≤ 4p`.  Otherwise a residual set of data has
no such solution on any interval `[0,τ]`. -/
theorem classification {p : ℕ} (hp : 1 ≤ p) {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ)
    (hc : p = 1 ∨ ((d : ℝ) - 2 * p) * s ≠ 2 * d) :
    ((∀ u₀ : L2 d, Hs p u₀ < ⊤ → ∃ u : ℝ → L2 d, ∀ T, 0 ≤ T → HpSol p β γ r s T u₀ u) ↔
      ((d : ℝ) - 2 * p) * (s - 1) ≤ 4 * p) ∧
    (4 * (p : ℝ) < ((d : ℝ) - 2 * p) * (s - 1) → ∀ᶠ w in residual (L2 d), ∀ (τ : ℝ) (u : ℝ → L2 d),
      0 < τ → ¬ HpSol p β γ r s τ (Bes (Nat.cast_nonneg p) w) u) := by
  have hneg : 4 * (p : ℝ) < ((d : ℝ) - 2 * p) * (s - 1) → ∀ᶠ w in residual (L2 d), ∀ (τ : ℝ) (u : ℝ → L2 d),
      0 < τ → ¬ HpSol p β γ r s τ (Bes (Nat.cast_nonneg p) w) u := by
    intro h
    have key : (p = 1 ∨ ((d : ℝ) - 2 * p) * s < 2 * d) ∨ 2 * (d : ℝ) < ((d : ℝ) - 2 * p) * s := by
      rcases hc with hc | hc
      · exact Or.inl (Or.inl hc)
      · rcases lt_or_gt_of_ne hc with h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
    rcases key with h1 | h1
    · filter_upwards [generic_Hp (β := β) hp hr hrs hγ.ne' h h1] with w hw τ u hτ h2
      exact hw τ u hτ h2.1
    · exact generic_trace hr hrs h1
  refine ⟨⟨fun h => ?_, fun h u₀ hu => ?_⟩, hneg⟩
  · by_contra hcon
    obtain ⟨w, hw⟩ := (dense_of_mem_residual (hneg (not_le.1 hcon))).nonempty
    obtain ⟨u, hu⟩ := h (Bes (Nat.cast_nonneg p) w) (by rw [Hs_Bes]; exact ENNReal.ofReal_lt_top)
    exact hw 1 u one_pos (hu 1 zero_le_one)
  · obtain ⟨u, -, -, -, -, h1⟩ := every_datum_global (β := β) hp hr hrs hγ h hu
    exact ⟨u, h1⟩

/-- **Classification among all distributional solutions bounded in `H^p`**, for `p = 1`, and for `p ≥ 2`
when `(d-2p)s < 2d`. -/
theorem classification_bounded {p : ℕ} (hp : 1 ≤ p) {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ)
    (hc : p = 1 ∨ ((d : ℝ) - 2 * p) * s < 2 * d) :
    (∀ u₀ : L2 d, Hs p u₀ < ⊤ → ∃ u : ℝ → L2 d, ∀ T, 0 ≤ T → BddSol p p β γ r s T u₀ u) ↔
      ((d : ℝ) - 2 * p) * (s - 1) ≤ 4 * p := by
  refine ⟨fun h => ?_, fun h u₀ hu => ?_⟩
  · by_contra hcon
    obtain ⟨w, hw⟩ := (dense_of_mem_residual
      (generic_Hp (β := β) hp hr hrs hγ.ne' (not_le.1 hcon) hc)).nonempty
    obtain ⟨u, hu⟩ := h (Bes (Nat.cast_nonneg p) w) (by rw [Hs_Bes]; exact ENNReal.ofReal_lt_top)
    exact hw 1 u one_pos (hu 1 zero_le_one)
  · obtain ⟨u, -, -, -, -, h1⟩ := every_datum_global (β := β) hp hr hrs hγ h hu
    exact ⟨u, fun T hT => (h1 T hT).1⟩

/-- **The second-order equation.**  For `p = 1` the classification holds for all distributional solutions
bounded in `H¹`. -/
theorem classification_schrodinger {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ) :
    (∀ u₀ : L2 d, Hs 1 u₀ < ⊤ → ∃ u : ℝ → L2 d, ∀ T, 0 ≤ T → BddSol 1 1 β γ r s T u₀ u) ↔
      ((d : ℝ) - 2) * (s - 1) ≤ 4 := by
  have e1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  constructor
  · intro h
    by_contra hcon
    obtain ⟨w, hw⟩ := (dense_of_mem_residual (generic_Hp (d := d) (p := 1) (β := β) le_rfl hr hrs hγ.ne'
      (by push_cast; linarith) (Or.inl rfl))).nonempty
    have h2 : Hs 1 (Bes (Nat.cast_nonneg (α := ℝ) 1) w) < ⊤ := by
      have h3 := Hs_Bes (Nat.cast_nonneg (α := ℝ) 1) w
      have h4 : Hs 1 (Bes (Nat.cast_nonneg (α := ℝ) 1) w) = Hs ((1 : ℕ) : ℝ) (Bes (Nat.cast_nonneg (α := ℝ) 1) w) :=
        congrArg (fun σ => Hs σ (Bes (Nat.cast_nonneg (α := ℝ) 1) w)) e1.symm
      rw [h4, h3]; exact ENNReal.ofReal_lt_top
    obtain ⟨u, hu⟩ := h _ h2
    have h5 : BddSol 1 ((1 : ℕ) : ℝ) β γ r s 1 (Bes (Nat.cast_nonneg (α := ℝ) 1) w) u :=
      (congrArg (fun σ => BddSol 1 σ β γ r s 1 (Bes (Nat.cast_nonneg (α := ℝ) 1) w) u) e1.symm).mp
        (hu 1 zero_le_one)
    exact hw 1 u one_pos h5
  · intro h u₀ hu
    obtain ⟨u, -, -, -, -, h1⟩ := every_datum_global (p := 1) (β := β) le_rfl hr hrs hγ
      (by push_cast; linarith) (by rw [Nat.cast_one]; exact hu)
    refine ⟨u, fun T hT => ?_⟩
    have := (h1 T hT).1
    rwa [Nat.cast_one] at this

/-! ### A single datum -/

/-- The exceptional data are dense: every `f ∈ H^σ` is approximated in `H^σ` by data with property `P`. -/
theorem dense_data {σ : ℝ} (hσ : 0 ≤ σ) {P : L2 d → Prop} (h : ∀ᶠ w in residual (L2 d), P (Bes hσ w))
    {f : L2 d} (hf : Hs σ f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : L2 d, Hs σ u₀ < ⊤ ∧ Hs σ (u₀ - f) < ENNReal.ofReal ε ∧ P u₀ := by
  obtain ⟨w₀, rfl⟩ := Bes_surj hσ hf
  obtain ⟨w, hw, h1⟩ := Metric.dense_iff.1 (dense_of_mem_residual h) w₀ (√ε) (Real.sqrt_pos.2 hε)
  refine ⟨Bes hσ w, by rw [Hs_Bes]; exact ENNReal.ofReal_lt_top, ?_, h1⟩
  rw [← Bes_sub, Hs_Bes, ENNReal.ofReal_lt_ofReal_iff hε]
  rw [Metric.mem_ball, dist_eq_norm] at hw
  calc ‖w - w₀‖ ^ 2 < √ε ^ 2 := pow_lt_pow_left₀ hw (norm_nonneg _) two_ne_zero
    _ = ε := Real.sq_sqrt hε.le

/-- **Instantaneous loss of regularity for a single datum.**  Let `σ ≥ p` be real with
`σ < d/2 - 2p/(s-1)` and `(d-2σ)(s-1) ≤ 4σ`.  A residual set of data `u₀ ∈ H^σ` has finite energy, so
that global weak energy solutions exist; and every weak energy solution issued from `u₀`, on any interval
`[0,τ]`, fails to be bounded in `H^σ` on every `[0,τ']`, `0 < τ' ≤ τ`. -/
theorem single_datum_loss {p : ℕ} (hp : 1 ≤ p) {σ : ℝ} (hpσ : (p : ℝ) ≤ σ) {β γ r s : ℝ} (hr : 1 < r)
    (hrs : r < s) (hγ : 0 < γ) (hsc : 2 * (p : ℝ) < ((d : ℝ) / 2 - σ) * (s - 1))
    (hE : ((d : ℝ) - 2 * σ) * (s - 1) ≤ 4 * σ) (hσ : 0 ≤ σ) :
    ∀ᶠ w in residual (L2 d), ∀ u₀, u₀ = Bes hσ w → Hs σ u₀ < ⊤ ∧ InX p s u₀ ∧
      (∃ u : ℝ → L2 d, u 0 = u₀ ∧ (∀ T, 0 ≤ T → WeakSol p 1 β γ r s T u) ∧ ∀ t, 0 ≤ t → ‖u t‖ = ‖u₀‖) ∧
      ∀ (τ : ℝ) (u : ℝ → L2 d), 0 < τ → WeakSol p 1 β γ r s τ u → u 0 = u₀ →
        ∀ τ' ∈ Ioc 0 τ, ∀ m : ℝ, ¬ ∀ᵐ t ∂(volume.restrict (Icc 0 τ')), Hs σ (u t) ≤ ENNReal.ofReal m := by
  have hs : 1 < s := hr.trans hrs
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hσd : 2 * σ < d := by
    by_contra hc
    nlinarith [mul_nonneg (by linarith [not_lt.1 hc] : 0 ≤ σ - (d : ℝ) / 2) (by linarith : 0 ≤ s - 1)]
  filter_upwards [generic_low (p := p) (β := β) (hp1.trans hpσ) hr hrs hγ.ne' hσd hsc (by nlinarith) hσ]
    with w hw u₀ hu₀
  have h2 : Hs σ u₀ = ENNReal.ofReal (‖w‖ ^ 2) := by rw [hu₀, Hs_Bes]
  have h3 : Hs σ u₀ < ⊤ := h2 ▸ ENNReal.ofReal_lt_top
  have hX : InX p s u₀ := by
    obtain ⟨G, -, hG⟩ := sobolev_real (d := d) (by linarith : 0 < σ) hs hE (sq_nonneg ‖w‖)
    refine ⟨kin_of_Hs (lt_of_le_of_lt (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_) h3), (hG u₀ h2.le).1⟩
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖])
      hpσ) (sq_nonneg _)
  refine ⟨h3, hX, ?_, fun τ u hτ hu h0 τ' hτ' m hm => ?_⟩
  · obtain ⟨u, a1, a2, a3, -⟩ := exists_global (β := β) hp hr hrs hγ hX
    exact ⟨u, a1, a2, a3⟩
  · have h4 := hu.restrict hτ'.1.le hτ'.2
    refine hw τ' u hτ'.1 ⟨?_, m, hm⟩
    rw [← hu₀, ← h0]
    obtain ⟨B, hB⟩ := weakSol_bounded hr hrs hγ h4
    exact h4.distSol hs hτ'.1.le hB

end ReyesMath.GC03
