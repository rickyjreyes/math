import MathProofs.GC17RadialDecay
import MathProofs.GC37Spectrum

/-!
# GC17: small-mass minimizers do not have a radial Fourier modulus when `k ≠ 0`

`I(m) ≤ -c m⁵` for small `m` (anisotropic carrier packets), while a minimizer with radial Fourier
modulus would satisfy `I(m) ≥ -C m⁷`.
-/

open Filter Topology Set MeasureTheory
namespace ReyesMath.GC17Small
open Sobolev Sobolev.H2 StrictBinding GC17Radial GC37
open NegativeEnergy

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

set_option maxHeartbeats 1000000 in
theorem Imin_upper_small (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) :
    ∃ c > 0, ∃ m₁ > 0, ∀ m : ℝ, 0 < m → m < m₁ → Imin β γ k m ≤ -c * m ^ 5 := by
  have hI0 := I0_pos
  have hI4 := I4_pos
  have hI1 := I1_nonneg
  have hI2 := I2_nonneg
  have hI6 := I6_nonneg
  have hI0ne : I0 ≠ 0 := hI0.ne'
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = (I2 * I0 + 2 * I20 ^ 2 + I0 * I2 + 4 * k ^ 2 * I1 * I0) /
    I0 ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℝ, c2 = β / 2 * I4 ^ 2 / I0 ^ 4 := ⟨_, rfl⟩
  obtain ⟨C3, hC3⟩ : ∃ C3 : ℝ, C3 = γ / 3 * I6 ^ 2 / I0 ^ 6 := ⟨_, rfl⟩
  have hC1p : 0 < C1 := by rw [hC1]; positivity
  have hc2p : 0 < c2 := by rw [hc2]; positivity
  have hC3p : 0 ≤ C3 := by rw [hC3]; positivity
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 4 * C1 / c2 := ⟨_, rfl⟩
  have hLp : 0 < L := by rw [hL]; positivity
  refine ⟨c2 / (2 * L ^ 3), by positivity, min 1 (min L (c2 * L ^ 3 / (4 * (C3 + 1)))),
    lt_min one_pos (lt_min hLp (by positivity)), fun m hm hmlt => ?_⟩
  have hm1 : m < 1 := hmlt.trans_le (min_le_left _ _)
  have hmL : m < L := hmlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hm3 : m < c2 * L ^ 3 / (4 * (C3 + 1)) :=
    hmlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = L / m := ⟨_, rfl⟩
  have hR1 : 1 < R := by rw [hR, one_lt_div hm]; exact hmL
  have hRp : 0 < R := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = m / (R ^ 2 * R * I0 ^ 2) := ⟨_, rfl⟩
  have hXpos : 0 < X := by rw [hX]; positivity
  have hA2 : Real.sqrt X ^ 2 = X := Real.sq_sqrt hXpos.le
  have hA4 : Real.sqrt X ^ 4 = X ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hA2]
  have hA6 : Real.sqrt X ^ 6 = X ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hA2]
  have hR2p : 0 < R ^ 2 := by positivity
  have hRne : R ≠ 0 := hRp.ne'
  have hMU : M (trialH (Real.sqrt X) (R ^ 2) R k hR2p hRp) = m := by
    rw [M_trialH, hA2, hX]
    field_simp
  refine (Imin_le_energy hγ hMU).trans ?_
  rw [energy_trialH, hA2, hA4, hA6]
  have hE : X * (R ^ 2 * R) * (I2 * I0 / (R ^ 2) ^ 4 + 2 * I20 ^ 2 / ((R ^ 2) ^ 2 * R ^ 2) +
      I0 * I2 / R ^ 4 + 4 * k ^ 2 * I1 * I0 / (R ^ 2) ^ 2) -
      β / 2 * (X ^ 2 * (R ^ 2 * R) * I4 ^ 2) + γ / 3 * (X ^ 3 * (R ^ 2 * R) * I6 ^ 2) =
      m / I0 ^ 2 * (I2 * I0 / R ^ 8 + 2 * I20 ^ 2 / R ^ 6 + I0 * I2 / R ^ 4 +
        4 * k ^ 2 * I1 * I0 / R ^ 4) - c2 * m ^ 2 / R ^ 3 + C3 * m ^ 3 / R ^ 6 := by
    rw [hX, hc2, hC3]
    field_simp
  rw [hE]
  have h1 : m / I0 ^ 2 * (I2 * I0 / R ^ 8 + 2 * I20 ^ 2 / R ^ 6 + I0 * I2 / R ^ 4 +
      4 * k ^ 2 * I1 * I0 / R ^ 4) ≤ C1 * m / R ^ 4 := by
    have e8 : I2 * I0 / R ^ 8 ≤ I2 * I0 / R ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hR1.le (by norm_num))
    have e6 : 2 * I20 ^ 2 / R ^ 6 ≤ 2 * I20 ^ 2 / R ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hR1.le (by norm_num))
    calc _ ≤ m / I0 ^ 2 * (I2 * I0 / R ^ 4 + 2 * I20 ^ 2 / R ^ 4 + I0 * I2 / R ^ 4 +
          4 * k ^ 2 * I1 * I0 / R ^ 4) := by gcongr
      _ = (C1 - 1) * m / R ^ 4 := by rw [hC1]; field_simp; ring
      _ ≤ C1 * m / R ^ 4 := by gcongr; linarith
  have e1 : C1 * m / R ^ 4 = c2 / (4 * L ^ 3) * m ^ 5 := by
    have h2 : C1 = c2 * L / 4 := by rw [hL]; field_simp
    rw [hR, h2]; field_simp
  have e2 : c2 * m ^ 2 / R ^ 3 = c2 / L ^ 3 * m ^ 5 := by rw [hR]; field_simp
  have e3 : C3 * m ^ 3 / R ^ 6 ≤ c2 / (4 * L ^ 3) * m ^ 5 := by
    have h3 : C3 * m ^ 4 ≤ c2 * L ^ 3 / 4 := by
      rw [lt_div_iff₀ (by positivity)] at hm3
      have h4 : m ^ 4 ≤ m := by
        calc m ^ 4 ≤ m ^ 1 := pow_le_pow_of_le_one hm.le hm1.le (by norm_num)
          _ = m := pow_one m
      have h5 : C3 * m ^ 4 ≤ C3 * m := mul_le_mul_of_nonneg_left h4 hC3p
      have h6 : m * (4 * (C3 + 1)) = 4 * (C3 * m) + 4 * m := by ring
      rw [h6] at hm3
      linarith only [h5, hm3, hm]
    have h5 : C3 * m ^ 3 / R ^ 6 = C3 * m ^ 4 * (m ^ 5 / L ^ 6) := by rw [hR]; field_simp
    have h6 : c2 / (4 * L ^ 3) * m ^ 5 = c2 * L ^ 3 / 4 * (m ^ 5 / L ^ 6) := by field_simp
    rw [h5, h6]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have e4 : -(c2 / (2 * L ^ 3)) * m ^ 5 = c2 / (4 * L ^ 3) * m ^ 5 - c2 / L ^ 3 * m ^ 5 +
      c2 / (4 * L ^ 3) * m ^ 5 := by field_simp; ring
  rw [e4]
  linarith

/-- The quartic norm of a minimizer is at most quadratic in its mass. -/
theorem Q_le_mass (hβ : 0 < β) (hγ : 0 < γ) {U : H2 2} (hU : IsMinimizer β γ k U) :
    Q U ≤ (9 * β ^ 2 / (16 * γ) + 2 + 3 * k ^ 4) / 4 * M U ^ 2 := by
  have hneg := (NegativeEnergy.negative_constrained_energy (k := k) hβ hγ hU.1).2
  rw [← hU.2] at hneg
  have h1 := norm_toSp_sq_le (β := β) (k := k) hγ U
  have h2 : D U + M U ≤ (9 * β ^ 2 / (16 * γ) + 2 + 3 * k ^ 4) * M U := by
    have h3 : D U + M U ≤ ‖toSp U‖ ^ 2 := by rw [norm_toSp_sq]; linarith [K_nonneg U]
    have h4 : Bd β γ k (M U) (energy β γ k U) ≤ (9 * β ^ 2 / (16 * γ) + 2 + 3 * k ^ 4) * M U := by
      unfold Bd
      have : 3 * (3 * β ^ 2 / (16 * γ) * M U) = 9 * β ^ 2 / (16 * γ) * M U := by ring
      nlinarith
    linarith
  have h5 := Q_le_of_bound h2
  calc Q U ≤ _ := h5
    _ = _ := by ring

/-- **No small-mass minimizer has a radial Fourier modulus.** -/
theorem small_mass_not_radial (hβ : 0 < β) (hγ : 0 < γ) (hk : k ≠ 0) :
    ∃ m₀ > 0, ∀ U : H2 2, IsMinimizer β γ k U → M U < m₀ → ¬ RadialModulus U := by
  obtain ⟨c, hc, m₁, hm₁, hup⟩ := Imin_upper_small hβ hγ k
  obtain ⟨C, hC, hrad⟩ := radial_quartic hk
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = (9 * β ^ 2 / (16 * γ) + 2 + 3 * k ^ 4) / 4 := ⟨_, rfl⟩
  have hC₀p : 0 < C₀ := by rw [hC₀]; positivity
  obtain ⟨W, hW⟩ : ∃ W, W = (β / 2) ^ 6 * C ^ 6 := ⟨_, rfl⟩
  have hWp : 0 < W := by rw [hW]; positivity
  refine ⟨min m₁ (min (1 / (β / 2 * C₀)) (min 1 (c / W))),
    lt_min hm₁ (lt_min (by positivity) (lt_min one_pos (by positivity))), fun U hU hlt hradU => ?_⟩
  have hM := hU.1
  have hl1 : M U < m₁ := hlt.trans_le (min_le_left _ _)
  have hl2 : M U < 1 / (β / 2 * C₀) :=
    hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hl3 : M U < 1 :=
    hlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hl4 : M U < c / W :=
    hlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hE := hup (M U) hM hl1
  rw [← hU.2] at hE
  have he : energy β γ k U = T k U - β / 2 * Q U + γ / 3 * S U := rfl
  have hT := T_nonneg k U
  have hS := S_nonneg U
  have hγS : 0 ≤ γ / 3 * S U := by positivity
  have hcm : 0 < c * M U ^ 5 := by positivity
  have hQpos : 0 < Q U := by
    have : 0 < β / 2 * Q U := by rw [he] at hE; linarith
    exact (pos_iff_pos_of_mul_pos this).1 (by positivity)
  have hTQ : T k U ≤ β / 2 * Q U := by rw [he] at hE; linarith
  obtain ⟨p, hp⟩ : ∃ p, p = β / 2 * Q U / M U := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hM]
    have h1 := Q_le_mass hβ hγ hU
    rw [← hC₀] at h1
    rw [lt_div_iff₀ (by positivity)] at hl2
    calc β / 2 * Q U ≤ β / 2 * (C₀ * M U ^ 2) := by gcongr
      _ = (M U * (β / 2 * C₀)) * M U := by ring
      _ ≤ 1 * M U := by gcongr
      _ = M U := one_mul _
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ η ^ 6 = p :=
    ⟨p ^ ((6 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow hp0.le (by norm_num)⟩
  have hη1 : η ≤ 1 := by
    by_contra h
    push_neg at h
    have := one_lt_pow₀ h (show 6 ≠ 0 by norm_num)
    linarith
  have hTη : T k U ≤ η ^ 6 * M U := by
    rw [hη, hp, div_mul_cancel₀ _ hM.ne']; exact hTQ
  have hQη := hrad U hM hradU η hη0 hη1 hTη
  have h6 : Q U ^ 6 ≤ (C * M U ^ 2) ^ 6 * p ^ 5 := by
    calc Q U ^ 6 ≤ (C * M U ^ 2 * η ^ 5) ^ 6 := pow_le_pow_left₀ hQpos.le hQη 6
      _ = (C * M U ^ 2) ^ 6 * (η ^ 6) ^ 5 := by ring
      _ = _ := by rw [hη]
  have h7 : Q U ≤ C ^ 6 * (β / 2) ^ 5 * M U ^ 7 := by
    have h8 : (C * M U ^ 2) ^ 6 * p ^ 5 = C ^ 6 * (β / 2) ^ 5 * M U ^ 7 * Q U ^ 5 := by
      rw [hp]; field_simp
    rw [h8, show Q U ^ 6 = Q U * Q U ^ 5 by ring] at h6
    exact le_of_mul_le_mul_right h6 (by positivity)
  have h9 : c * M U ^ 5 ≤ W * M U ^ 7 := by
    calc c * M U ^ 5 ≤ β / 2 * Q U := by rw [he] at hE; linarith
      _ ≤ β / 2 * (C ^ 6 * (β / 2) ^ 5 * M U ^ 7) := by gcongr
      _ = W * M U ^ 7 := by rw [hW]; ring
  have h10 : c ≤ W * M U ^ 2 := by
    have : c * M U ^ 5 ≤ (W * M U ^ 2) * M U ^ 5 := by rw [show (W * M U ^ 2) * M U ^ 5 = W * M U ^ 7 by ring]; exact h9
    exact le_of_mul_le_mul_right this (by positivity)
  rw [lt_div_iff₀ hWp] at hl4
  have h11 : M U ^ 2 ≤ M U := by nlinarith
  nlinarith

end ReyesMath.GC17Small
