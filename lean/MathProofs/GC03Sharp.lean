import MathProofs.GC03Global
import MathProofs.GC03Sobolev

/-!
# The sharp energy-space classification

For `i u_t = (-Δ)^p u - β |u|^{r-1} u + γ |u|^{s-1} u` with `1 < r < s` and `γ > 0`, a bound for the
`H^p` norm of weak energy solutions in terms of the `H^p` norm of the datum exists exactly when
`(d - 2p)(s - 1) ≤ 4p`.  The necessity holds on every time interval and for arbitrarily small smooth
compactly supported data.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal NNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- Kinetic energy and mass control the `H^p` norm. -/
theorem Hs_le_kin {p : ℕ} {s : ℝ} {u : L2 d} (hu : InX p s u) :
    Hs p u ≤ ENNReal.ofReal (2 ^ p * (‖u‖ ^ 2 + Kin p u)) := by
  have i1 := integrable_norm_sq_L2 (fourierL2 u)
  have i2 : Integrable fun ξ => 2 ^ p * (‖fourierL2 u ξ‖ ^ 2 + freq ξ ^ (2 * p) * ‖fourierL2 u ξ‖ ^ 2) :=
    (i1.add hu.kin).const_mul _
  have e : 2 ^ p * (‖u‖ ^ 2 + Kin p u) =
      ∫ ξ, 2 ^ p * (‖fourierL2 u ξ‖ ^ 2 + freq ξ ^ (2 * p) * ‖fourierL2 u ξ‖ ^ 2) := by
    rw [integral_const_mul, integral_add i1 hu.kin, ← SpectralConc.norm_sq_L2, fourierL2.norm_map, Kin]
  rw [e, ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall fun ξ => by
    have := freq_nonneg ξ
    simp only [Pi.zero_apply]; positivity), Hs]
  refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
  have h0 := norm_nonneg ξ
  have h1 : (1 + ‖ξ‖ ^ 2) ^ p ≤ 2 ^ p * (1 + freq ξ ^ (2 * p)) := by
    have h2 : ‖ξ‖ ≤ freq ξ := by rw [freq]; nlinarith [Real.pi_gt_three]
    rcases le_total (‖ξ‖ ^ 2) 1 with h3 | h3
    · calc (1 + ‖ξ‖ ^ 2) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by
          have := pow_nonneg (freq_nonneg ξ) (2 * p); linarith)
    · calc (1 + ‖ξ‖ ^ 2) ^ p ≤ (2 * freq ξ ^ 2) ^ p := by
            refine pow_le_pow_left₀ (by positivity) ?_ p
            have := pow_le_pow_left₀ h0 h2 2
            linarith
        _ = 2 ^ p * freq ξ ^ (2 * p) := by rw [mul_pow, ← pow_mul]
        _ ≤ _ := by gcongr; linarith
  rw [Real.rpow_natCast]
  calc _ ≤ 2 ^ p * (1 + freq ξ ^ (2 * p)) * ‖fourierL2 u ξ‖ ^ 2 := by gcongr
    _ = _ := by ring

theorem mass_le_Hs {p : ℕ} {M : ℝ} (hM : 0 ≤ M) {u : L2 d} (h : Hs p u ≤ ENNReal.ofReal M) :
    ‖u‖ ^ 2 ≤ M := by
  obtain ⟨h1, h2⟩ := Hs_fin hM h
  refine le_trans ?_ h2
  rw [← fourierL2.norm_map u, SpectralConc.norm_sq_L2]
  exact integral_mono (integrable_norm_sq_L2 _) h1 fun ξ =>
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by nlinarith [sq_nonneg ‖ξ‖]))

theorem kin_le_Hs {p : ℕ} {M : ℝ} (hM : 0 ≤ M) {u : L2 d} (h : Hs p u ≤ ENNReal.ofReal M) :
    Kin p u ≤ (2 * Real.pi) ^ (2 * p) * M := by
  obtain ⟨h1, h2⟩ := Hs_fin hM h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ξ => by
    have := freq_nonneg ξ
    simp only [Pi.zero_apply]; positivity) (h1.const_mul _) (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [freq, mul_pow, mul_assoc, pow_mul ‖ξ‖]
  gcongr
  linarith

/-- Coercivity of the energy. -/
theorem energy_coercive (p : ℕ) {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : L2 d, InX p s u → Kin p u / 2 ≤ energy p 1 β γ r s u + C * ‖u‖ ^ 2 := by
  obtain ⟨C, hC, h1⟩ := EN_coercive (d := d) p (β := β) (show 0 < (r - 1) / 2 by linarith)
    (by linarith : (r - 1) / 2 < (s - 1) / 2) hγ
  refine ⟨C, hC, fun u hu => ?_⟩
  refine le_of_tendsto_of_tendsto' ((qN_tendsto hu.kin).div_const 2)
    ((EN_tendsto (β := β) (γ := γ) hr hrs hu).add_const (C * ‖u‖ ^ 2)) fun N => ?_
  have h2 := h1 N u
  have h3 := mul_nonneg (half_pos hγ).le (Ph_nonneg (a := (s - 1) / 2) N u)
  linarith

/-- The energy is bounded above by the kinetic energy, the mass and the top power. -/
theorem energy_upper {p : ℕ} {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s) {u : L2 d} (hu : InX p s u) :
    energy p 1 β γ r s u ≤ Kin p u / 2 + |β| * (‖u‖ ^ 2 + Pw (s + 1) u) + |γ| * Pw (s + 1) u := by
  have h1 : Pw (r + 1) u ≤ ‖u‖ ^ 2 + Pw (s + 1) u := by
    rw [Pw, Pw, SpectralConc.norm_sq_L2, ← integral_add (integrable_norm_sq_L2 u) hu.pow]
    exact integral_mono (hu.mid hr hrs) ((integrable_norm_sq_L2 u).add hu.pow)
      fun x => mid_pow hr hrs (norm_nonneg _)
  have h2 : 0 ≤ Pw (r + 1) u := integral_nonneg fun x => by positivity
  have h3 : 0 ≤ Pw (s + 1) u := integral_nonneg fun x => by positivity
  have h4 : -(β / (r + 1) * Pw (r + 1) u) ≤ |β| * (‖u‖ ^ 2 + Pw (s + 1) u) := by
    calc -(β / (r + 1) * Pw (r + 1) u) ≤ |β / (r + 1)| * Pw (r + 1) u := by
          rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) h2
      _ ≤ |β| * (‖u‖ ^ 2 + Pw (s + 1) u) := by
          refine mul_le_mul ?_ h1 h2 (abs_nonneg _)
          rw [abs_div, abs_of_pos (by linarith : 0 < r + 1)]
          exact div_le_self (abs_nonneg _) (by linarith)
  have h5 : γ / (s + 1) * Pw (s + 1) u ≤ |γ| * Pw (s + 1) u := by
    refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) h3
    rw [abs_div, abs_of_pos (by linarith : 0 < s + 1)]
    exact div_le_self (abs_nonneg _) (by linarith)
  rw [energy]; linarith

/-- **A priori bound** up to and including the energy-critical exponent, for every weak energy
solution and all times. -/
theorem apriori_bound {p : ℕ} (hp : 1 ≤ p) {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ)
    (h : ((d : ℝ) - 2 * p) * (s - 1) ≤ 4 * p) (ρ : ℝ) :
    ∃ R : ℝ, ∀ (T : ℝ) (u : ℝ → L2 d), WeakSol p 1 β γ r s T u → Hs p (u 0) ≤ ENNReal.ofReal ρ →
      ∀ t ∈ Icc 0 T, Hs p (u t) ≤ ENNReal.ofReal R := by
  obtain ⟨M, hM⟩ : ∃ M, M = max ρ 0 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ le_max_right _ _
  obtain ⟨G, hG0, hG⟩ := sobolev (d := d) hp (hr.trans hrs) h hM0
  obtain ⟨C, hC0, hC⟩ := energy_coercive (d := d) p (β := β) hr hrs hγ
  refine ⟨2 ^ p * (M + 2 * ((2 * Real.pi) ^ (2 * p) * M / 2 + |β| * (M + G) + |γ| * G + C * M)),
    fun T u hu hρ t ht => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h1 : Hs p (u 0) ≤ ENNReal.ofReal M := hρ.trans (ENNReal.ofReal_le_ofReal (hM ▸ le_max_left _ _))
  have h2 := (hG _ h1).2
  have h3 := mass_le_Hs hM0 h1
  have h4 := kin_le_Hs hM0 h1
  have h5 := energy_upper (β := β) (γ := γ) hr hrs (hu.mem 0 h0)
  have h6 := hC _ (hu.mem t ht)
  have h7 := hu.energy t ht
  have h8 : ‖u t‖ ^ 2 ≤ M := (pow_le_pow_left₀ (norm_nonneg _) (hu.mass t ht) 2).trans h3
  have h9 := mul_le_mul_of_nonneg_left h8 hC0
  have h10 := mul_le_mul_of_nonneg_left (add_le_add h3 h2) (abs_nonneg β)
  have h11 := mul_le_mul_of_nonneg_left h2 (abs_nonneg γ)
  refine (Hs_le_kin (hu.mem t ht)).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

/-- **Sharp classification.**  For `1 < r < s`, `γ > 0`, every `β`, every order `p ≥ 1` and every
dimension the following are equivalent.

1. `(d - 2p)(s - 1) ≤ 4p`.
2. The `H^p` norm of every weak energy solution is bounded, for all times, by a function of the `H^p`
   norm of the datum.
3. For some `ρ, τ₀ > 0` and some `R`, every datum in `C_c^∞` with squared `H^p` norm at most `ρ` has
   at least one weak energy solution on `[0, τ₀]` whose squared `H^p` norm is at most `R`. -/
theorem sharp_classification {p : ℕ} (hp : 1 ≤ p) {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s)
    (hγ : 0 < γ) :
    List.TFAE [((d : ℝ) - 2 * p) * (s - 1) ≤ 4 * p,
      ∀ ρ : ℝ, ∃ R : ℝ, ∀ (T : ℝ) (u : ℝ → L2 d), WeakSol p 1 β γ r s T u →
        Hs p (u 0) ≤ ENNReal.ofReal ρ → ∀ t ∈ Icc 0 T, Hs p (u t) ≤ ENNReal.ofReal R,
      ∃ ρ > 0, ∃ τ₀ > 0, ∃ R : ℝ, ∀ u₀ : SchwartzMap Rd ℂ, HasCompactSupport u₀ →
        Hs p (toL2 u₀) ≤ ENNReal.ofReal ρ → ∃ u : ℝ → L2 d, WeakSol p 1 β γ r s τ₀ u ∧
          u 0 = toL2 u₀ ∧ ∀ t ∈ Icc 0 τ₀, Hs p (u t) ≤ ENNReal.ofReal R] := by
  have hs : 1 < s := hr.trans hrs
  tfae_have 1 → 2 := fun h ρ => apriori_bound hp hr hrs hγ h ρ
  tfae_have 2 → 3 := fun h => by
    obtain ⟨R, hR⟩ := h 1
    refine ⟨1, one_pos, 1, one_pos, R, fun u₀ _ h1 => ?_⟩
    obtain ⟨u, h2, h3, -⟩ := exists_global (β := β) hp hr hrs hγ (inX_toL2 p hs u₀)
    exact ⟨u, h3 1 zero_le_one, h2, hR 1 u (h3 1 zero_le_one) (by rw [h2]; exact h1)⟩
  tfae_have 3 → 1 := fun ⟨ρ, hρ, τ₀, hτ, R, h⟩ => by
    by_contra hc
    push_neg at hc
    obtain ⟨u₀, h1, h2, h3⟩ := no_energy_space_bound (d := d) (β := β) (R := R) hp hr hrs hγ hc hρ hτ
    obtain ⟨u, h4, h5, h6⟩ := h u₀ h1 h2
    obtain ⟨t, ht, h7⟩ := h3 u h4 h5
    exact absurd (h6 t ht) (not_le.2 h7)
  tfae_finish

/-- **Loss of regularity with existence.**  Above the energy-critical exponent there are arbitrarily
small smooth compactly supported data which have global weak energy solutions, all of which exceed any
prescribed bound in `H^p` before any prescribed time. -/
theorem supercritical_solutions {p : ℕ} (hp : 1 ≤ p) {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s)
    (hγ : 0 < γ) (h : 4 * (p : ℝ) < ((d : ℝ) - 2 * p) * (s - 1)) {ρ τ₀ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ₀)
    (R : ℝ) : ∃ u₀ : SchwartzMap Rd ℂ, HasCompactSupport u₀ ∧ Hs p (toL2 u₀) ≤ ENNReal.ofReal ρ ∧
      (∃ u : ℝ → L2 d, u 0 = toL2 u₀ ∧ ∀ T, 0 ≤ T → WeakSol p 1 β γ r s T u) ∧
      ∀ u : ℝ → L2 d, WeakSol p 1 β γ r s τ₀ u → u 0 = toL2 u₀ →
        ∃ t ∈ Icc 0 τ₀, ENNReal.ofReal R < Hs p (u t) := by
  obtain ⟨u₀, h1, h2, h3⟩ := no_energy_space_bound (d := d) (β := β) (R := R) hp hr hrs hγ h hρ hτ
  obtain ⟨u, h4, h5, -⟩ := exists_global (β := β) hp hr hrs hγ (inX_toL2 p (hr.trans hrs) u₀)
  exact ⟨u₀, h1, h2, ⟨u, h4, h5⟩, h3⟩

end ReyesMath.GC03
