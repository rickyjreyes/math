import MathProofs.CarrierProfile
import MathProofs.StrictBinding

/-!
# Rectangular droplets

The carrier trial with a plateau profile of length `ℓ`, scaled by `k` in the direction of the wave and by `1` across it,
has excess energy `O(kℓ)` at mass `≈ (3/4)kℓ²`.  Hence, for `β = γ = 1`, `k ≥ 1` and `m ≥ 12k`,

`I(m) + (3/16)m ≤ C √(km)`   (`droplet_upper`),

with an absolute constant.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff
namespace ReyesMath.GC18
open Sobolev Sobolev.H2 Carrier

/-! ### Plateau profiles -/

local notation "σ" => Real.smoothTransition

theorem smooth_σ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff

theorem exists_deriv_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ s < 0, deriv f s = 0) (h1 : ∀ s > 1, deriv f s = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s, |deriv f s| ≤ B * (Icc (0 : ℝ) 1).indicator 1 s := by
  have hc : Continuous (deriv f) := hf.continuous_deriv (WithTop.coe_le_coe.2 le_top)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B, (norm_nonneg _).trans (hB 0 (by simp)), fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hs]; simpa using hB s hs
  · rw [indicator_of_notMem hs, mul_zero]
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with h | h
    · rw [h0 s h, abs_zero]
    · rw [h1 s h, abs_zero]

theorem dσ_neg : ∀ s < 0, deriv σ s = 0 := fun s hs => by
  have h : σ =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hs] with t ht using Real.smoothTransition.zero_of_nonpos ht.le
  rw [h.deriv_eq, deriv_const]

theorem dσ_gt : ∀ s > 1, deriv σ s = 0 := fun s hs => by
  have h : σ =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hs] with t ht using Real.smoothTransition.one_of_one_le ht.le
  rw [h.deriv_eq, deriv_const]

theorem ddσ_neg : ∀ s < 0, deriv (deriv σ) s = 0 := fun s hs => by
  have h : deriv σ =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hs] with t ht using dσ_neg t ht
  rw [h.deriv_eq, deriv_const]

theorem ddσ_gt : ∀ s > 1, deriv (deriv σ) s = 0 := fun s hs => by
  have h : deriv σ =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hs] with t ht using dσ_gt t ht
  rw [h.deriv_eq, deriv_const]

theorem smooth_dσ : ContDiff ℝ ∞ (deriv σ) := by
  have := smooth_σ.iterate_deriv 1
  simpa using this

/-- The plateau of length `ℓ`. -/
noncomputable def plat (ℓ : ℝ) (hℓ : 0 ≤ ℓ) : Profile where
  g s := σ s * σ (ℓ - s)
  contDiff_g := smooth_σ.mul (smooth_σ.comp (contDiff_const.sub contDiff_id))
  g_nonneg s := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  R := ℓ
  hR s hs := by
    rcases le_or_gt s 0 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]
    · rw [abs_of_pos h] at hs
      rw [Real.smoothTransition.zero_of_nonpos (by linarith : ℓ - s ≤ 0), mul_zero]

variable {ℓ : ℝ} (hℓ : 0 ≤ ℓ)

theorem plat_le_one (s : ℝ) : (plat ℓ hℓ).g s ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

theorem plat_eq_one {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ ℓ - 1) : (plat ℓ hℓ).g s = 1 := by
  show σ s * σ (ℓ - s) = 1
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem plat_eq_zero {s : ℝ} (h : s ∉ Icc 0 ℓ) : (plat ℓ hℓ).g s = 0 := by
  show σ s * σ (ℓ - s) = 0
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h.le, zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : ℓ - s ≤ 0), mul_zero]

theorem plat_g1 (s : ℝ) : (plat ℓ hℓ).g1 s = deriv σ s * σ (ℓ - s) - σ s * deriv σ (ℓ - s) := by
  have h1 := (smooth_σ.differentiable (WithTop.coe_le_coe.2 le_top) s).hasDerivAt
  have h2 := ((smooth_σ.differentiable (WithTop.coe_le_coe.2 le_top) (ℓ - s)).hasDerivAt).comp s
    ((hasDerivAt_id s).const_sub ℓ)
  have h3 := h1.mul h2
  show deriv (fun s => σ s * σ (ℓ - s)) s = _
  refine (HasDerivAt.deriv (f := fun s => σ s * σ (ℓ - s)) h3).trans ?_
  simp only [Function.comp]; ring

theorem plat_g2 (s : ℝ) : (plat ℓ hℓ).g2 s =
    deriv (deriv σ) s * σ (ℓ - s) - 2 * (deriv σ s * deriv σ (ℓ - s)) + σ s * deriv (deriv σ) (ℓ - s) := by
  have h1 := (smooth_σ.differentiable (WithTop.coe_le_coe.2 le_top) s).hasDerivAt
  have h2 := ((smooth_σ.differentiable (WithTop.coe_le_coe.2 le_top) (ℓ - s)).hasDerivAt).comp s
    ((hasDerivAt_id s).const_sub ℓ)
  have h3 := (smooth_dσ.differentiable (WithTop.coe_le_coe.2 le_top) s).hasDerivAt
  have h4 := ((smooth_dσ.differentiable (WithTop.coe_le_coe.2 le_top) (ℓ - s)).hasDerivAt).comp s
    ((hasDerivAt_id s).const_sub ℓ)
  have h5 := (h3.mul h2).sub (h1.mul h4)
  have h6 : (plat ℓ hℓ).g1 = fun s => deriv σ s * σ (ℓ - s) - σ s * deriv σ (ℓ - s) := funext (plat_g1 hℓ)
  show deriv (plat ℓ hℓ).g1 s = _
  rw [h6]
  refine (HasDerivAt.deriv (f := fun s => deriv σ s * σ (ℓ - s) - σ s * deriv σ (ℓ - s)) h5).trans ?_
  simp only [Function.comp]; ring

/-- The transition set. -/
noncomputable def tr (ℓ s : ℝ) : ℝ := (Icc (0 : ℝ) 1).indicator 1 s + (Icc (0 : ℝ) 1).indicator 1 (ℓ - s)

theorem ind01 (s : ℝ) : 0 ≤ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s ∧ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s ≤ 1 :=
  ⟨indicator_nonneg (fun _ _ => zero_le_one) _, indicator_le_self' (fun _ _ => zero_le_one) s⟩

theorem integrable_ind : Integrable ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

theorem integrable_tr (ℓ : ℝ) : Integrable (tr ℓ) := integrable_ind.add (integrable_ind.comp_sub_left ℓ)

theorem integral_tr (ℓ : ℝ) : ∫ s, tr ℓ s = 2 := by
  have h1 : ∫ s, (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s = 1 := by
    rw [integral_indicator_one measurableSet_Icc]; simp
  unfold tr
  rw [integral_add integrable_ind (integrable_ind.comp_sub_left ℓ),
    integral_sub_left_eq_self (fun s => (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s) volume ℓ, h1]
  norm_num

theorem tr_nonneg (ℓ s : ℝ) : 0 ≤ tr ℓ s := add_nonneg (ind01 _).1 (ind01 _).1

theorem tr_le (ℓ s : ℝ) : tr ℓ s ≤ 2 := by have := (ind01 s).2; have := (ind01 (ℓ - s)).2; unfold tr; linarith

theorem ii_of_le {f : ℝ → ℝ} {C : ℝ} {n : ℕ} (hn : n ≠ 0) (hC : 0 ≤ C) (hf : Integrable fun s => f s ^ n)
    (h : ∀ s, |f s| ≤ C * tr ℓ s) : |∫ s, f s ^ n| ≤ 2 ^ n * C ^ n := by
  have hpt : ∀ s, |f s ^ n| ≤ 2 ^ (n - 1) * C ^ n * tr ℓ s := fun s => by
    have h0 := tr_nonneg ℓ s
    rw [abs_pow]
    calc |f s| ^ n ≤ (C * tr ℓ s) ^ n := by gcongr; exact h s
      _ = C ^ n * (tr ℓ s ^ (n - 1) * tr ℓ s) := by rw [mul_pow, ← pow_succ, Nat.sub_one_add_one hn]
      _ ≤ C ^ n * (2 ^ (n - 1) * tr ℓ s) := by gcongr; exact tr_le ℓ s
      _ = _ := by ring
  calc |∫ s, f s ^ n| ≤ ∫ s, |f s ^ n| := abs_integral_le_integral_abs
    _ ≤ ∫ s, 2 ^ (n - 1) * C ^ n * tr ℓ s := integral_mono hf.abs ((integrable_tr ℓ).const_mul _) hpt
    _ = 2 ^ (n - 1) * 2 * C ^ n := by rw [integral_const_mul, integral_tr]; ring
    _ = _ := by rw [← pow_succ, Nat.sub_one_add_one hn]

/-- The derivative integrals of a plateau are bounded independently of its length. -/
theorem plat_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (ℓ : ℝ) (hℓ : 0 ≤ ℓ),
    (plat ℓ hℓ).I1 ≤ C ∧ (plat ℓ hℓ).I2 ≤ C ∧ (plat ℓ hℓ).I20 ^ 2 ≤ C := by
  obtain ⟨B1, hB1, h1⟩ := exists_deriv_bound smooth_σ dσ_neg dσ_gt
  obtain ⟨B2, hB2, h2⟩ := exists_deriv_bound smooth_dσ ddσ_neg ddσ_gt
  obtain ⟨D, hD⟩ : ∃ D, D = B1 + B2 + B1 ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨4 * D ^ 2 + 1, by positivity, fun ℓ hℓ => ?_⟩
  have hσ : ∀ s, |σ s| ≤ 1 := fun s => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have b1 : ∀ s, |(plat ℓ hℓ).g1 s| ≤ D * tr ℓ s := fun s => by
    have e1 := h1 s
    have e2 := h1 (ℓ - s)
    have e3 := ind01 s
    have e4 := ind01 (ℓ - s)
    have h3 : |(plat ℓ hℓ).g1 s| ≤ B1 * tr ℓ s := by
      rw [plat_g1]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have e5 : |deriv σ s| * |σ (ℓ - s)| ≤ |deriv σ s| * 1 := by gcongr; exact hσ _
      have e6 : |σ s| * |deriv σ (ℓ - s)| ≤ 1 * |deriv σ (ℓ - s)| := by gcongr; exact hσ _
      unfold tr; linarith
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (tr_nonneg ℓ s))
    rw [hD]; nlinarith [sq_nonneg B1]
  have b2 : ∀ s, |(plat ℓ hℓ).g2 s| ≤ D * tr ℓ s := fun s => by
    have e1 := h1 s
    have e2 := h1 (ℓ - s)
    have f1 := h2 s
    have f2 := h2 (ℓ - s)
    have e3 := ind01 s
    have e4 := ind01 (ℓ - s)
    have h3 : |(plat ℓ hℓ).g2 s| ≤ (B2 + B1 ^ 2) * tr ℓ s := by
      rw [plat_g2]
      refine (abs_add_le _ _).trans ((add_le_add_right (abs_sub _ _) _).trans ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
      have e5 : |deriv (deriv σ) s| * |σ (ℓ - s)| ≤ |deriv (deriv σ) s| * 1 := by gcongr; exact hσ _
      have e6 : |σ s| * |deriv (deriv σ) (ℓ - s)| ≤ 1 * |deriv (deriv σ) (ℓ - s)| := by gcongr; exact hσ _
      have e7 : 2 * (|deriv σ s| * |deriv σ (ℓ - s)|) ≤ B1 ^ 2 * tr ℓ s := by
        obtain ⟨x, hx⟩ : ∃ x, x = (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) s := ⟨_, rfl⟩
        obtain ⟨y, hy⟩ : ∃ y, y = (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (ℓ - s) := ⟨_, rfl⟩
        rw [← hx] at e1 e3
        rw [← hy] at e2 e4
        unfold tr
        rw [← hx, ← hy]
        have g1 : |deriv σ s| * |deriv σ (ℓ - s)| ≤ (B1 * x) * (B1 * y) :=
          mul_le_mul e1 e2 (abs_nonneg _) (mul_nonneg hB1 e3.1)
        have g2 : 2 * (x * y) ≤ x + y := by nlinarith [mul_nonneg e3.1 e4.1]
        have g3 := mul_le_mul_of_nonneg_left g2 (sq_nonneg B1)
        linarith
      unfold tr at e7 ⊢; linarith
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (tr_nonneg ℓ s))
    rw [hD]; linarith
  have i1 : Integrable fun s => (plat ℓ hℓ).g1 s ^ 2 :=
    NegativeEnergy.cs_pow (plat ℓ hℓ).continuous_g1 (plat ℓ hℓ).hasCompactSupport_g1 2 two_ne_zero
  have i2 : Integrable fun s => (plat ℓ hℓ).g2 s ^ 2 :=
    NegativeEnergy.cs_pow (plat ℓ hℓ).continuous_g2 (plat ℓ hℓ).hasCompactSupport_g2 2 two_ne_zero
  have i3 : Integrable fun s => ((plat ℓ hℓ).g2 s * (plat ℓ hℓ).g s) ^ 1 := by
    simp only [pow_one]
    exact NegativeEnergy.integrable_of_cs ((plat ℓ hℓ).continuous_g2.mul (plat ℓ hℓ).continuous_g)
      (plat ℓ hℓ).hasCompactSupport_g.mul_left
  have b3 : ∀ s, |(plat ℓ hℓ).g2 s * (plat ℓ hℓ).g s| ≤ D * tr ℓ s := fun s => by
    rw [abs_mul, abs_of_nonneg ((plat ℓ hℓ).g_nonneg s)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (plat_le_one hℓ s)).trans (b2 s)
  have r1 := (le_abs_self _).trans (ii_of_le two_ne_zero hD0 i1 b1)
  have r2 := (le_abs_self _).trans (ii_of_le two_ne_zero hD0 i2 b2)
  have r3 := ii_of_le one_ne_zero hD0 i3 b3
  simp only [pow_one] at r3
  refine ⟨?_, ?_, ?_⟩
  · unfold Profile.I1; linarith
  · unfold Profile.I2; linarith
  · have h3 := pow_le_pow_left₀ (abs_nonneg _) r3 2
    rw [sq_abs] at h3
    unfold Profile.I20; nlinarith

/-- The power integrals of a plateau. -/
theorem plat_pow (h2 : 2 ≤ ℓ) {n : ℕ} (hn : n ≠ 0) :
    ℓ - 2 ≤ ∫ s, (plat ℓ hℓ).g s ^ n ∧ ∫ s, (plat ℓ hℓ).g s ^ n ≤ ℓ := by
  have hi : Integrable fun s => (plat ℓ hℓ).g s ^ n :=
    NegativeEnergy.cs_pow (plat ℓ hℓ).continuous_g (plat ℓ hℓ).hasCompactSupport_g n hn
  have h0 := (plat ℓ hℓ).g_nonneg
  have hI : ∀ a b : ℝ, Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) := fun a b =>
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hv : ∀ a b : ℝ, a ≤ b → ∫ s, (Icc a b).indicator (1 : ℝ → ℝ) s = b - a := fun a b hab => by
    rw [integral_indicator_one measurableSet_Icc]; simp [hab]
  constructor
  · rw [show ℓ - 2 = (ℓ - 1) - 1 by ring, ← hv 1 (ℓ - 1) (by linarith)]
    refine integral_mono (hI _ _) hi fun s => ?_
    by_cases hs : s ∈ Icc 1 (ℓ - 1)
    · rw [indicator_of_mem hs]
      show (1 : ℝ) ≤ (plat ℓ hℓ).g s ^ n
      rw [plat_eq_one hℓ hs.1 hs.2, one_pow]
    · rw [indicator_of_notMem hs]; exact pow_nonneg (h0 s) n
  · calc ∫ s, (plat ℓ hℓ).g s ^ n ≤ ∫ s, (Icc 0 ℓ).indicator (1 : ℝ → ℝ) s := by
          refine integral_mono hi (hI _ _) fun s => ?_
          by_cases hs : s ∈ Icc 0 ℓ
          · rw [indicator_of_mem hs]; exact pow_le_one₀ (h0 s) (plat_le_one hℓ s)
          · rw [indicator_of_notMem hs]
            show (plat ℓ hℓ).g s ^ n ≤ 0
            rw [plat_eq_zero hℓ hs, zero_pow hn]
      _ = ℓ := by rw [hv 0 ℓ hℓ, sub_zero]

/-! ### The energy of a droplet -/

/-- Potential part: `α(α²I₆²/3 - αI₄²/2 + 3I₀²/16) ≤ 54ℓ`. -/
theorem droplet_potential {α I0 I4 I6 ℓ : ℝ} (hℓ : 4 ≤ ℓ) (h0 : ℓ - 2 ≤ I0) (h0' : I0 ≤ ℓ) (h4 : ℓ - 2 ≤ I4)
    (h6 : ℓ - 2 ≤ I6) (h6' : I6 ≤ ℓ) (hα : α * I0 ^ 2 = 3 / 4 * ℓ ^ 2) :
    0 < α ∧ α ≤ 3 ∧ α * (α ^ 2 * I6 ^ 2 / 3 - α * I4 ^ 2 / 2 + 3 / 16 * I0 ^ 2) ≤ 54 * ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  have hI0 : 0 < I0 := by linarith
  have hI2 : 0 < I0 ^ 2 := by positivity
  have hα0 : 0 < α := by
    by_contra h; push_neg at h
    have h1 : α * I0 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hI2.le
    have h2 : 0 < 3 / 4 * ℓ ^ 2 := by positivity
    linarith
  have hlow : ℓ ^ 2 / 4 ≤ I0 ^ 2 := by nlinarith
  have hup : I0 ^ 2 ≤ ℓ ^ 2 := by gcongr
  have hα3 : α ≤ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hlow hα0.le
    have h2 : 0 < ℓ ^ 2 := by positivity
    nlinarith
  have hα1 : 3 / 4 ≤ α := by
    have h1 := mul_le_mul_of_nonneg_left hup hα0.le
    have h2 : 0 < ℓ ^ 2 := by positivity
    nlinarith
  have hdev : (α - 3 / 4) * ℓ ≤ 12 := by
    -- `(α - 3/4) I₀² = (3/4)(ℓ² - I₀²) ≤ 3ℓ`
    have h1 : (α - 3 / 4) * I0 ^ 2 ≤ 3 * ℓ := by
      have h2 : (ℓ - 2) ^ 2 ≤ I0 ^ 2 := pow_le_pow_left₀ (by linarith) h0 2
      nlinarith
    have h2 : (α - 3 / 4) * (ℓ ^ 2 / 4) ≤ 3 * ℓ :=
      (mul_le_mul_of_nonneg_left hlow (by linarith)).trans h1
    have h3 : (α - 3 / 4) * ℓ * ℓ ≤ 12 * ℓ := by linarith
    exact le_of_mul_le_mul_right h3 hℓ0
  have hdev0 : 0 ≤ (α - 3 / 4) * ℓ := mul_nonneg (by linarith) hℓ0.le
  have hdev2 : ((α - 3 / 4) * ℓ) ^ 2 ≤ 144 := by nlinarith
  refine ⟨hα0, hα3, ?_⟩
  have e6 : I6 ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ (by linarith) h6' 2
  have e4 : (ℓ - 2) ^ 2 ≤ I4 ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
  have hin : α ^ 2 * I6 ^ 2 / 3 - α * I4 ^ 2 / 2 + 3 / 16 * I0 ^ 2 ≤ 48 + 6 * ℓ := by
    have g1 : α ^ 2 * I6 ^ 2 ≤ α ^ 2 * ℓ ^ 2 := by gcongr
    have g2 : α * (ℓ - 2) ^ 2 ≤ α * I4 ^ 2 := by gcongr
    have g3 : α ^ 2 * ℓ ^ 2 / 3 - α * (ℓ - 2) ^ 2 / 2 + 3 / 16 * ℓ ^ 2 =
        ((α - 3 / 4) * ℓ) ^ 2 / 3 + α * (2 * ℓ - 2) := by ring
    have g4 : α * (2 * ℓ - 2) ≤ 3 * (2 * ℓ) := mul_le_mul hα3 (by linarith) (by linarith) (by norm_num)
    linarith
  calc α * (α ^ 2 * I6 ^ 2 / 3 - α * I4 ^ 2 / 2 + 3 / 16 * I0 ^ 2) ≤ α * (48 + 6 * ℓ) := by gcongr
    _ ≤ 3 * (48 + 6 * ℓ) := by gcongr
    _ ≤ 54 * ℓ := by linarith

/-- Kinetic part. -/
theorem droplet_kinetic {C ℓ I0 I1 I2 I20 a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) (hl4 : 4 ≤ ℓ) (h0 : 0 ≤ I0)
    (h0' : I0 ≤ ℓ) (h1 : 0 ≤ I1) (b1 : I1 ≤ C) (h2 : 0 ≤ I2) (b2 : I2 ≤ C) (b20 : I20 ^ 2 ≤ C) :
    I2 * I0 / a ^ 4 + 2 * I20 ^ 2 / (a ^ 2 * b ^ 2) + I0 * I2 / b ^ 4 + 4 * k ^ 2 * I1 * I0 / a ^ 2 ≤
      4 * C * ℓ * (1 / a ^ 4 + 1 / (a ^ 2 * b ^ 2) + 1 / b ^ 4 + k ^ 2 / a ^ 2) := by
  have hl0 : 0 ≤ ℓ := by linarith
  have hCl : 0 ≤ C * ℓ := mul_nonneg hC.le hl0
  have hCl4 : C * 4 ≤ C * ℓ := mul_le_mul_of_nonneg_left hl4 hC.le
  have u1 : I2 * I0 ≤ 4 * C * ℓ := by
    have := mul_le_mul b2 h0' h0 hC.le
    linarith
  have u2 : 2 * I20 ^ 2 ≤ 4 * C * ℓ := by linarith
  have u3 : I0 * I2 ≤ 4 * C * ℓ := by rw [mul_comm]; exact u1
  have u4 : 4 * k ^ 2 * I1 * I0 ≤ 4 * C * ℓ * k ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul b1 h0' h0 hC.le) (by positivity : 0 ≤ 4 * k ^ 2)
    linarith
  have t1 : I2 * I0 / a ^ 4 ≤ 4 * C * ℓ * (1 / a ^ 4) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right u1 (by positivity)
  have t2 : 2 * I20 ^ 2 / (a ^ 2 * b ^ 2) ≤ 4 * C * ℓ * (1 / (a ^ 2 * b ^ 2)) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right u2 (by positivity)
  have t3 : I0 * I2 / b ^ 4 ≤ 4 * C * ℓ * (1 / b ^ 4) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right u3 (by positivity)
  have t4 : 4 * k ^ 2 * I1 * I0 / a ^ 2 ≤ 4 * C * ℓ * (k ^ 2 / a ^ 2) := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right u4 (by positivity)
  linarith

theorem droplet_root {c m : ℝ} (hc : 0 < c) (hm : 0 < m) : c * √(4 * m / (3 * c)) ≤ 2 * √(c * m) := by
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have h1 : c ^ 2 * (4 * m / (3 * c)) = 4 / 3 * (c * m) := by field_simp
  rw [h1]
  have := mul_pos hc hm
  linarith

theorem droplet_const {E C Y z r : ℝ} (hC : 0 ≤ C) (hY : 0 ≤ Y) (hz : 0 ≤ z) (hE : E ≤ z * (12 * C * Y + 54))
    (hr : z ≤ 2 * r) : E ≤ (24 * C + 108) * (1 + Y) * r := by
  have hr0 : 0 ≤ r := by linarith
  have h1 : 0 ≤ 12 * C * Y + 54 := by positivity
  have h2 := mul_le_mul_of_nonneg_right hr h1
  have h3 : 0 ≤ C * r := mul_nonneg hC hr0
  have h4 : 0 ≤ Y * r := mul_nonneg hY hr0
  have h5 : (24 * C + 108) * (1 + Y) * r = 2 * r * (12 * C * Y + 54) + 24 * (C * r) + 108 * (Y * r) := by ring
  linarith

/-- The energy of a droplet with sides of order `aℓ` and `bℓ`. -/
theorem droplet_general : ∃ C : ℝ, 0 < C ∧ ∀ (k a b m : ℝ), 0 < a → 0 < b → 12 * (a * b) ≤ m →
    Imin 1 1 k m + 3 / 16 * m ≤
      C * (1 + 1 / a ^ 4 + 1 / (a ^ 2 * b ^ 2) + 1 / b ^ 4 + k ^ 2 / a ^ 2) * √(a * b * m) := by
  obtain ⟨C, hC, hbd⟩ := plat_bounds
  refine ⟨24 * C + 108, by positivity, fun k a b m ha hb hm => ?_⟩
  have hab : 0 < a * b := mul_pos ha hb
  have hm0 : 0 < m := by linarith
  obtain ⟨ℓ, hl⟩ : ∃ ℓ, ℓ = √(4 * m / (3 * (a * b))) := ⟨_, rfl⟩
  have hl2 : ℓ ^ 2 = 4 * m / (3 * (a * b)) := by rw [hl]; exact Real.sq_sqrt (by positivity)
  have hl4 : 4 ≤ ℓ := by
    rw [hl]; refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by positivity)]; linarith
  have hl0 : 0 ≤ ℓ := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = plat ℓ hl0 := ⟨_, rfl⟩
  obtain ⟨b1, b2, b20⟩ := hbd ℓ hl0
  have c0 := plat_pow hl0 (by linarith : 2 ≤ ℓ) (n := 2) two_ne_zero
  have c4 := plat_pow hl0 (by linarith : 2 ≤ ℓ) (n := 4) four_ne_zero
  have c6 := plat_pow hl0 (by linarith : 2 ≤ ℓ) (n := 6) (by norm_num)
  rw [← hp] at b1 b2 b20 c0 c4 c6
  change ℓ - 2 ≤ p.I0 ∧ p.I0 ≤ ℓ at c0
  change ℓ - 2 ≤ p.I4 ∧ p.I4 ≤ ℓ at c4
  change ℓ - 2 ≤ p.I6 ∧ p.I6 ≤ ℓ at c6
  have hI0 : 0 < p.I0 := by linarith [c0.1]
  obtain ⟨α, hα⟩ : ∃ α, α = m / (a * b * p.I0 ^ 2) := ⟨_, rfl⟩
  have hαe : α * p.I0 ^ 2 = 3 / 4 * ℓ ^ 2 := by rw [hα, hl2]; field_simp
  obtain ⟨hα0, hα3, hpot⟩ := droplet_potential hl4 c0.1 c0.2 c4.1 c6.1 c6.2 hαe
  have hA2 : √α ^ 2 = α := Real.sq_sqrt hα0.le
  have hA4 : √α ^ 4 = α ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hA2]
  have hA6 : √α ^ 6 = α ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hA2]
  have hM : M (trialH p (√α) a b k ha hb) = m := by
    rw [M_trialH, hA2, hα]; field_simp
  have hE := StrictBinding.Imin_le_energy (β := 1) (k := k) one_pos hM
  rw [energy_trialH, hA2, hA4, hA6] at hE
  have hM' : m = α * (a * b) * p.I0 ^ 2 := by rw [hα]; field_simp
  obtain ⟨X, hX⟩ : ∃ X, X = p.I2 * p.I0 / a ^ 4 + 2 * p.I20 ^ 2 / (a ^ 2 * b ^ 2) + p.I0 * p.I2 / b ^ 4 +
      4 * k ^ 2 * p.I1 * p.I0 / a ^ 2 := ⟨_, rfl⟩
  rw [← hX] at hE
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 / a ^ 4 + 1 / (a ^ 2 * b ^ 2) + 1 / b ^ 4 + k ^ 2 / a ^ 2 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hI1 : 0 ≤ p.I1 := integral_nonneg fun _ => sq_nonneg _
  have hI2 : 0 ≤ p.I2 := integral_nonneg fun _ => sq_nonneg _
  have hXle : X ≤ 4 * C * ℓ * Y := by
    rw [hX, hY]; exact droplet_kinetic ha hb hC hl4 hI0.le c0.2 hI1 b1 hI2 b2 b20
  have hfin : Imin 1 1 k m + 3 / 16 * m ≤ a * b * ℓ * (12 * C * Y + 54) := by
    have e1 : α * (a * b) * X ≤ a * b * (3 * (4 * C * ℓ * Y)) := by
      calc α * (a * b) * X = a * b * (α * X) := by ring
        _ ≤ a * b * (α * (4 * C * ℓ * Y)) := by gcongr
        _ ≤ a * b * (3 * (4 * C * ℓ * Y)) := by gcongr
    have e2 := mul_le_mul_of_nonneg_left hpot hab.le
    have e3 : 3 / 16 * m = 3 / 16 * (α * (a * b) * p.I0 ^ 2) := by rw [← hM']
    rw [e3]
    have e4 : a * b * (α * (α ^ 2 * p.I6 ^ 2 / 3 - α * p.I4 ^ 2 / 2 + 3 / 16 * p.I0 ^ 2)) =
        - (1 / 2 * (α ^ 2 * (a * b) * p.I4 ^ 2)) + 1 / 3 * (α ^ 3 * (a * b) * p.I6 ^ 2) +
          3 / 16 * (α * (a * b) * p.I0 ^ 2) := by ring
    linarith
  have hroot : a * b * ℓ ≤ 2 * √(a * b * m) := by rw [hl]; exact droplet_root hab hm0
  have h3 := droplet_const hC.le hY0 (mul_nonneg hab.le hl0) hfin hroot
  rw [hY] at h3
  refine h3.trans (le_of_eq ?_)
  ring

/-- **Droplets elongated along the wave**: `I(m) + (3/16)m ≤ C√(km)` with an absolute constant. -/
theorem droplet_upper : ∃ C : ℝ, 0 < C ∧ ∀ (k m : ℝ), 1 ≤ k → 12 * k ≤ m →
    Imin 1 1 k m + 3 / 16 * m ≤ C * √(k * m) := by
  obtain ⟨C, hC, h⟩ := droplet_general
  refine ⟨5 * C, by positivity, fun k m hk hm => ?_⟩
  have hk0 : 0 < k := by linarith
  have h1 := h k k 1 m hk0 one_pos (by linarith)
  simp only [mul_one, one_pow, div_one] at h1
  refine h1.trans ?_
  have e1 : 1 / k ^ 4 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hk
  have e2 : 1 / k ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hk
  have e3 : k ^ 2 / k ^ 2 = 1 := div_self (by positivity)
  rw [e3]
  have h2 : 0 ≤ √(k * m) := Real.sqrt_nonneg _
  calc C * (1 + 1 / k ^ 4 + 1 / k ^ 2 + 1 + 1) * √(k * m) ≤ C * 5 * √(k * m) := by gcongr; linarith
    _ = _ := by ring

end ReyesMath.GC18
