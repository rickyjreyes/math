import MathProofs.GC03Close

/-!
# High-frequency mass of the solution
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The mass of `f` at frequencies above `c`. -/
def Hi (c : ℝ) (f : L2 d) : ℝ := ∫ ξ, if c < freq ξ then ‖fourierL2 f ξ‖ ^ 2 else 0

theorem hi_int (c : ℝ) (f : L2 d) :
    Integrable fun ξ => if c < freq ξ then ‖fourierL2 f ξ‖ ^ 2 else 0 := by
  have h := (integrable_norm_sq_L2 (fourierL2 f)).indicator
    (measurableSet_lt measurable_const continuous_freq.measurable : MeasurableSet {ξ : Rd | c < freq ξ})
  refine h.congr (Eventually.of_forall fun ξ => ?_)
  by_cases hx : c < freq ξ <;> simp [hx]

theorem hi_transfer (c : ℝ) (f g : L2 d) : Hi c f ≤ 2 * Hi c g + 2 * ‖g - f‖ ^ 2 := by
  have h1 := integrable_norm_sq_L2 (fourierL2 (g - f))
  rw [← fourierL2.norm_map, SpectralConc.norm_sq_L2, Hi, Hi, ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((hi_int c g).const_mul 2) (h1.const_mul 2)]
  refine integral_mono_ae (hi_int c f) (((hi_int c g).const_mul 2).add (h1.const_mul 2)) ?_
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (fourierL2 g) (fourierL2 f)] with ξ hξ
  rw [hξ, Pi.sub_apply]
  split_ifs with h
  · have h2 : ‖fourierL2 f ξ‖ ≤ ‖fourierL2 g ξ‖ + ‖fourierL2 g ξ - fourierL2 f ξ‖ := by
      have := norm_sub_le (fourierL2 g ξ) (fourierL2 g ξ - fourierL2 f ξ)
      rwa [sub_sub_cancel] at this
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖fourierL2 g ξ‖ - ‖fourierL2 g ξ - fourierL2 f ξ‖)]
  · rw [mul_zero, zero_add]; positivity

theorem hi_lower {f : L2 d} (h1 : Integrable fun ξ => freq ξ ^ (2 * 1) * ‖fourierL2 f ξ‖ ^ 2)
    (h2 : Integrable fun ξ => freq ξ ^ (2 * 2) * ‖fourierL2 f ξ‖ ^ 2) (c : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Kin 1 f ≤ c ^ 2 * ‖f‖ ^ 2 + κ / 2 * Kin 2 f + 1 / (2 * κ) * Hi c f := by
  have h3 := integrable_norm_sq_L2 (fourierL2 f)
  have h4 := hi_int c f
  have i1 : Integrable fun ξ => c ^ 2 * ‖fourierL2 f ξ‖ ^ 2 +
      κ / 2 * (freq ξ ^ (2 * 2) * ‖fourierL2 f ξ‖ ^ 2) := (h3.const_mul _).add (h2.const_mul _)
  rw [← fourierL2.norm_map, SpectralConc.norm_sq_L2, Hi, Kin, Kin, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (h3.const_mul _) (h2.const_mul _),
    ← integral_add i1 (h4.const_mul _)]
  refine integral_mono h1 (i1.add (h4.const_mul _)) fun ξ => ?_
  have h5 := freq_nonneg ξ
  have h6 := sq_nonneg ‖fourierL2 f ξ‖
  simp only [mul_one]
  split_ifs with h
  · have h7 : freq ξ ^ 2 ≤ κ / 2 * freq ξ ^ (2 * 2) + 1 / (2 * κ) := by
      have h8 : 0 ≤ 1 / (2 * κ) * (κ * freq ξ ^ 2 - 1) ^ 2 := by positivity
      have h9 : 1 / (2 * κ) * (κ * freq ξ ^ 2 - 1) ^ 2 =
          κ / 2 * freq ξ ^ (2 * 2) + 1 / (2 * κ) - freq ξ ^ 2 := by field_simp; ring
      linarith
    have h10 := mul_le_mul_of_nonneg_right h7 h6
    have h11 : 0 ≤ c ^ 2 * ‖fourierL2 f ξ‖ ^ 2 := by positivity
    calc _ ≤ _ := h10
      _ ≤ _ := by rw [add_mul, mul_assoc]; linarith
  · have h7 : freq ξ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ h5 (not_lt.1 h) 2
    have h8 := mul_le_mul_of_nonneg_right h7 h6
    have h9 : 0 ≤ κ / 2 * (freq ξ ^ (2 * 2) * ‖fourierL2 f ξ‖ ^ 2) := by positivity
    rw [mul_zero, add_zero]; linarith

/-- A fixed part of the mass of the profile sits at frequencies above `c₁ T`. -/
theorem high_mass {s γ : ℝ} (hγ : 0 < γ) (P : Prof d s) {i : Fin d}
    (hne : toL2 (mulT (dS i P.ψ) P.φ P.cφ) ≠ 0) :
    ∃ c₁ c₀ T₀ : ℝ, 0 < c₁ ∧ 0 < c₀ ∧ 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T → c₀ ≤ Hi (c₁ * T) (P.w γ T) := by
  obtain ⟨m, hm⟩ : ∃ m, m = γ * ‖toL2 (mulT (dS i P.ψ) P.φ P.cφ)‖ := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact mul_pos hγ (norm_pos_iff.2 hne)
  obtain ⟨C, hC, hgr⟩ := ((PG.base (γ := γ) (ψ := P.ψ) P.φ P.cφ 0).lapS).bound P.real
  obtain ⟨N, hN⟩ : ∃ N, N = ‖toL2 P.φ‖ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ norm_nonneg _
  obtain ⟨M, hM⟩ : ∃ M, M = (4 * C + 1) ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨k, hk⟩ : ∃ k, k = (m / 2) ^ 2 := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  refine ⟨m / (4 * (N + 1)), k ^ 2 / (2 * M), max 1 (2 * ‖toL2 (dS i P.φ)‖ / m), by positivity,
    by positivity, le_max_left _ _, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have h1 : m / 2 * T ≤ ‖toL2 (dS i (ex γ P.ψ P.φ P.cφ T))‖ := by
    rw [dS_ex, map_add, map_smul, map_smul]
    have h2 : ‖(T : ℂ) • (-I * γ : ℂ) • toL2 (ex γ P.ψ (mulT (dS i P.ψ) P.φ P.cφ)
        (cs_mulT _ _ P.cφ) T)‖ = T * m := by
      rw [norm_smul, norm_smul, norm_toL2_ex P.real, Complex.norm_real, Real.norm_of_nonneg hT0.le, hm]
      simp [abs_of_pos hγ]
    have h3 := norm_sub_le (toL2 (ex γ P.ψ (dS i P.φ) (cs_dS i P.cφ) T) +
      (T : ℂ) • (-I * γ : ℂ) • toL2 (ex γ P.ψ (mulT (dS i P.ψ) P.φ P.cφ) (cs_mulT _ _ P.cφ) T))
      (toL2 (ex γ P.ψ (dS i P.φ) (cs_dS i P.cφ) T))
    rw [add_sub_cancel_left, h2, norm_toL2_ex P.real] at h3
    have h4 := (le_max_right _ _).trans hT
    rw [div_le_iff₀ hm0] at h4
    linarith
  have h2 : k * T ^ 2 ≤ Kin 1 (P.w γ T) := by
    refine le_trans ?_ (norm_dS_le i (ex γ P.ψ P.φ P.cφ T))
    rw [hk, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have h3 : Kin 2 (P.w γ T) ≤ M * T ^ 4 := by
    rw [Prof.w, Kin_two]
    have h4 := hgr T hT0.le
    have h5 : C * (1 + T) ^ (0 + 2) ≤ (4 * C + 1) * T ^ 2 := by
      have h6 : (1 + T) ^ (0 + 2) ≤ 4 * T ^ 2 := by rw [zero_add]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h6 hC, sq_nonneg T]
    calc _ ≤ ((4 * C + 1) * T ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h4.trans h5) 2
      _ = _ := by rw [hM]; ring
  have h4 := hi_lower (inX_toL2 1 one_lt_two (ex γ P.ψ P.φ P.cφ T)).kin
    (inX_toL2 2 one_lt_two (ex γ P.ψ P.φ P.cφ T)).kin (m / (4 * (N + 1)) * T)
    (show 0 < k / (M * T ^ 2) by positivity)
  rw [← Prof.w, P.norm_w, ← hN] at h4
  have h5 : (m / (4 * (N + 1)) * T) ^ 2 * N ^ 2 ≤ k * T ^ 2 / 4 := by
    have h6 : N / (N + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h7 : (N / (N + 1)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h6
    calc (m / (4 * (N + 1)) * T) ^ 2 * N ^ 2 = k * T ^ 2 / 4 * (N / (N + 1)) ^ 2 := by
          rw [hk]; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h7
  have h6 : k / (M * T ^ 2) / 2 * Kin 2 (P.w γ T) ≤ k * T ^ 2 / 2 := by
    calc _ ≤ k / (M * T ^ 2) / 2 * (M * T ^ 4) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by field_simp
  have h7 : k * T ^ 2 / 4 ≤ 1 / (2 * (k / (M * T ^ 2))) * Hi (m / (4 * (N + 1)) * T) (P.w γ T) := by
    linarith
  have h8 : 1 / (2 * (k / (M * T ^ 2))) = M * T ^ 2 / (2 * k) := by field_simp
  rw [h8] at h7
  rw [div_le_iff₀ (by positivity)]
  have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 4 * k / T ^ 2 by positivity)
  have e1 : 4 * k / T ^ 2 * (k * T ^ 2 / 4) = k ^ 2 := by field_simp
  have e2 : 4 * k / T ^ 2 * (M * T ^ 2 / (2 * k) * Hi (m / (4 * (N + 1)) * T) (P.w γ T)) =
      Hi (m / (4 * (N + 1)) * T) (P.w γ T) * (2 * M) := by field_simp; ring
  rw [e1, e2] at h9
  exact h9

/-- **High-frequency mass of every weak energy solution.** -/
theorem high_solution {p : ℕ} (hp : 1 ≤ p) {γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ)
    (P : Prof d s) {i : Fin d} (hne : toL2 (mulT (dS i P.ψ) P.φ P.cφ) ≠ 0) :
    ∃ c₁ c₀ T₀ ε₀ : ℝ, 0 < c₁ ∧ 0 < c₀ ∧ 1 ≤ T₀ ∧ 0 < ε₀ ∧ ∀ (δ β T : ℝ) (v : ℝ → L2 d),
      0 < δ → T₀ ≤ T → T ^ 2 * (δ * T ^ (2 * p) + |β|) ≤ ε₀ →
      WeakSol p δ β γ r s T v → v 0 = toL2 P.φ → c₀ ≤ Hi (c₁ * T) (v T) := by
  obtain ⟨c₁, c₀, T₀, h1, h2, h3, h4⟩ := high_mass hγ P hne
  obtain ⟨C, hC, h5⟩ := close hp hr hrs hγ P
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min 1 (γ / (2 * (s + 1)))) ((c₀ / (4 * C)) ^ 2) := ⟨_, rfl⟩
  have hs : 0 < s + 1 := by linarith
  have hε0 : 0 < ε := by rw [hε]; positivity
  refine ⟨c₁, c₀ / 4, T₀, ε, h1, by positivity, h3, hε0, fun δ β T v hδ hT he h h0 => ?_⟩
  have hT1 : 1 ≤ T := h3.trans hT
  have hT0 : 0 < T := by linarith
  obtain ⟨e, hee⟩ : ∃ e, e = δ * T ^ (2 * p) + |β| := ⟨_, rfl⟩
  rw [← hee] at he
  have hδT : δ ≤ δ * T ^ (2 * p) := le_mul_of_one_le_right hδ.le (one_le_pow₀ hT1)
  have he0 : 0 < e := by rw [hee]; have := abs_nonneg β; linarith
  have he1 : e ≤ T ^ 2 * e := le_mul_of_one_le_left he0.le (one_le_pow₀ hT1)
  have he2 : e ≤ 1 := he1.trans (he.trans (hε ▸ (min_le_left _ _).trans (min_le_left _ _)))
  have he3 : e ≤ γ / (2 * (s + 1)) :=
    he1.trans (he.trans (hε ▸ (min_le_left _ _).trans (min_le_right _ _)))
  have he4 : T * √e ≤ c₀ / (4 * C) := by
    have h6 : (T * √e) ^ 2 ≤ (c₀ / (4 * C)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt he0.le]
      exact he.trans (hε ▸ min_le_right _ _)
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h6
  have h6 := h5 δ β T v hδ (by have := abs_nonneg β; linarith)
    (by have : 0 ≤ δ * T ^ (2 * p) := by positivity
        linarith) hT1 (hee ▸ he2) h h0
  rw [← hee] at h6
  have h7 : C * (T * √e) ≤ c₀ / 4 := by
    calc _ ≤ C * (c₀ / (4 * C)) := mul_le_mul_of_nonneg_left he4 hC.le
      _ = _ := by field_simp
  have h8 := hi_transfer (c₁ * T) (P.w γ T) (v T)
  have h9 := h4 T hT
  linarith

end ReyesMath.GC03
