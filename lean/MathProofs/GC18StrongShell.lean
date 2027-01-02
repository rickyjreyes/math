import MathProofs.GC18RadialEnergy
import MathProofs.GC18Droplet
import MathProofs.GC17NonUnique
import MathProofs.GC06Classification

/-!
# GC18: in the strong-shell regime no minimizer is radial, at any mass

`strong_shell`: there is an absolute constant `κ₀` such that if `k⁴γ ≥ κ₀β²` then, for **every** mass, no minimizer of
the cubic–quintic shell energy is radially symmetric about any point.  So there is no mass at which the minimizers change
from radial to nonradial.

Radial means invariant under rotations.  Vortices `e^{inθ}f(r)` with `n ≠ 0` are not radial in this sense; the theorem does
not exclude them.
-/

open Filter Topology MeasureTheory Set
namespace ReyesMath.GC18
open Sobolev Sobolev.H2 StrictBinding GC16Tube GC17Rot GC17Radial GC37

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

/-! ### Scaling and rotations -/

theorem rotL2_dilL2 {lam : ℝ} (h : 0 < lam) (a : ℝ) (f : L2 2) : rotL2 a (dilL2 h f) = dilL2 h (rotL2 a f) := by
  apply Lp.ext
  have h1 : (fun x => (dilL2 h f : R2 → ℂ) (rotE a x)) =ᵐ[volume] fun x => dilF lam f (rotE a x) :=
    (rotE a).measurePreserving.quasiMeasurePreserving.ae_eq_comp (coeFn_dilL2 h f)
  have h2 := dilF_congr_ae h (coeFn_rotL2 a f)
  filter_upwards [coeFn_rotL2 a (dilL2 h f), h1, coeFn_dilL2 h (rotL2 a f), h2] with x e1 e2 e3 e4
  rw [e1, e2, e3, e4, dilF, dilF, map_smul]

theorem rotU_dil {lam : ℝ} (h : 0 < lam) (a : ℝ) (U : H2 2) : rotU a (dil h U) = dil h (rotU a U) :=
  ext_of_val (rotL2_dilL2 h a U.val)

theorem rotU_smul (c : ℂ) (a : ℝ) (U : H2 2) : rotU a (smul c U) = smul c (rotU a U) :=
  ext_of_val (map_smul (rotL2 a) c U.val)

theorem T_dil {lam : ℝ} (h : 0 < lam) (k : ℝ) (U : H2 2) : T k (dil h U) = lam ^ 4 * T (k / lam) U := by
  rw [T_eq, T_eq, D_dil, K_dil, M_dil]
  have := h.ne'
  field_simp

theorem radialModulus_of_inv {U : H2 2} (h : ∀ a, rotU a U = U) : RadialModulus U := fun a => by
  have h1 := mF_rotU a U
  rw [h a] at h1
  filter_upwards [h1] with ξ hξ using hξ.symm

/-- The quartic norm of a radial field, with the dependence on `k`. -/
theorem radial_quartic_scaled : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℝ), 0 < k → ∀ U : H2 2, 0 < M U → (∀ a, rotU a U = U) →
    ∀ η : ℝ, 0 < η → η ≤ 1 → T k U ≤ k ^ 4 * (η ^ 6 * M U) → Q U ≤ C * k ^ 2 * M U ^ 2 * η ^ 5 := by
  obtain ⟨C, hC, h⟩ := radial_quartic (one_ne_zero (α := ℝ))
  refine ⟨C, hC, fun k hk U hM hU η hη hη1 hT => ?_⟩
  have hk' : 0 < k⁻¹ := inv_pos.2 hk
  have h1 := h (dil hk' U) (by rwa [M_dil]) (radialModulus_of_inv fun a => by rw [rotU_dil, hU]) η hη hη1 (by
    rw [T_dil, M_dil, one_div, inv_inv, inv_pow, inv_mul_le_iff₀ (by positivity)]; exact hT)
  rw [Q_dil, M_dil, inv_pow, inv_mul_le_iff₀ (by positivity)] at h1
  linarith

/-! ### Masses up to a multiple of `k` -/

set_option maxHeartbeats 1000000 in
open NegativeEnergy in
theorem upper_mid {C₃ : ℝ} (hC₃ : 1 ≤ C₃) : ∃ c : ℝ, 0 < c ∧ ∀ k m : ℝ, 1 ≤ k → 0 < m → m ≤ C₃ * k →
    Imin 1 1 k m ≤ -(c * (m ^ 5 / k ^ 4)) := by
  have hI0 := I0_pos
  have hI4 := I4_pos
  have hI1 := I1_nonneg
  have hI2 := I2_nonneg
  have hI6 := I6_nonneg
  have hI0ne : I0 ≠ 0 := hI0.ne'
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = (I2 * I0 + 2 * I20 ^ 2 + I0 * I2 + 4 * I1 * I0) / I0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℝ, c2 = 1 / 2 * I4 ^ 2 / I0 ^ 4 := ⟨_, rfl⟩
  obtain ⟨C3, hC3⟩ : ∃ C3 : ℝ, C3 = 1 / 3 * I6 ^ 2 / I0 ^ 6 := ⟨_, rfl⟩
  have hC1p : 0 ≤ C1 := by rw [hC1]; positivity
  have hc2p : 0 < c2 := by rw [hc2]; positivity
  have hC3p : 0 ≤ C3 := by rw [hC3]; positivity
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 4 * C1 / c2 + 4 * C3 * C₃ ^ 4 / c2 + C₃ := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    have : 0 ≤ 4 * C1 / c2 + 4 * C3 * C₃ ^ 4 / c2 := by positivity
    rw [hL]; linarith
  have hLp : 0 < L := by linarith
  have hLC : C₃ ≤ L := by
    have : 0 ≤ 4 * C1 / c2 + 4 * C3 * C₃ ^ 4 / c2 := by positivity
    rw [hL]; linarith
  have hL1' : 4 * C1 ≤ c2 * L := by
    have h1 : 4 * C1 / c2 ≤ L := by
      have : 0 ≤ 4 * C3 * C₃ ^ 4 / c2 := by positivity
      rw [hL]; linarith
    rw [div_le_iff₀ hc2p] at h1; linarith
  have hL3' : 4 * (C3 * C₃ ^ 4) ≤ c2 * L ^ 3 := by
    have h1 : 4 * C3 * C₃ ^ 4 / c2 ≤ L := by
      have : 0 ≤ 4 * C1 / c2 := by positivity
      rw [hL]; linarith
    rw [div_le_iff₀ hc2p] at h1
    have h2 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by norm_num)
    nlinarith
  refine ⟨c2 / (2 * L ^ 3), by positivity, fun k m hk hm hmk => ?_⟩
  have hk0 : 0 < k := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = L * k / m := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by
    rw [hb, le_div_iff₀ hm, one_mul]; exact hmk.trans (by gcongr)
  have hbp : 0 < b := by linarith
  have ha : 0 < k * b ^ 2 := by positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = m / (k * b ^ 2 * b * I0 ^ 2) := ⟨_, rfl⟩
  have hXpos : 0 < X := by rw [hX]; positivity
  have hA2 : √X ^ 2 = X := Real.sq_sqrt hXpos.le
  have hA4 : √X ^ 4 = X ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hA2]
  have hA6 : √X ^ 6 = X ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hA2]
  have hMU : M (trialH (√X) (k * b ^ 2) b k ha hbp) = m := by
    rw [M_trialH, hA2, hX]; field_simp
  refine (StrictBinding.Imin_le_energy one_pos hMU).trans ?_
  rw [energy_trialH, hA2, hA4, hA6]
  have hE : X * (k * b ^ 2 * b) * (I2 * I0 / (k * b ^ 2) ^ 4 + 2 * I20 ^ 2 / ((k * b ^ 2) ^ 2 * b ^ 2) +
      I0 * I2 / b ^ 4 + 4 * k ^ 2 * I1 * I0 / (k * b ^ 2) ^ 2) -
      1 / 2 * (X ^ 2 * (k * b ^ 2 * b) * I4 ^ 2) + 1 / 3 * (X ^ 3 * (k * b ^ 2 * b) * I6 ^ 2) =
      m / I0 ^ 2 * (I2 * I0 / (k ^ 4 * b ^ 8) + 2 * I20 ^ 2 / (k ^ 2 * b ^ 6) + I0 * I2 / b ^ 4 +
        4 * I1 * I0 / b ^ 4) - c2 * m ^ 2 / (k * b ^ 3) + C3 * m ^ 3 / (k ^ 2 * b ^ 6) := by
    rw [hX, hc2, hC3]
    field_simp
  rw [hE]
  have h1 : m / I0 ^ 2 * (I2 * I0 / (k ^ 4 * b ^ 8) + 2 * I20 ^ 2 / (k ^ 2 * b ^ 6) + I0 * I2 / b ^ 4 +
      4 * I1 * I0 / b ^ 4) ≤ C1 * m / b ^ 4 := by
    have e8 : I2 * I0 / (k ^ 4 * b ^ 8) ≤ I2 * I0 / b ^ 4 := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc b ^ 4 = 1 * b ^ 4 := (one_mul _).symm
        _ ≤ k ^ 4 * b ^ 8 := mul_le_mul (one_le_pow₀ hk) (pow_le_pow_right₀ hb1 (by norm_num)) (by positivity)
          (by positivity)
    have e6 : 2 * I20 ^ 2 / (k ^ 2 * b ^ 6) ≤ 2 * I20 ^ 2 / b ^ 4 := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      calc b ^ 4 = 1 * b ^ 4 := (one_mul _).symm
        _ ≤ k ^ 2 * b ^ 6 := mul_le_mul (one_le_pow₀ hk) (pow_le_pow_right₀ hb1 (by norm_num)) (by positivity)
          (by positivity)
    calc _ ≤ m / I0 ^ 2 * (I2 * I0 / b ^ 4 + 2 * I20 ^ 2 / b ^ 4 + I0 * I2 / b ^ 4 + 4 * I1 * I0 / b ^ 4) := by
          gcongr
      _ = C1 * m / b ^ 4 := by rw [hC1]; field_simp
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = m ^ 5 / k ^ 4 := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  have e1 : C1 * m / b ^ 4 ≤ c2 / (4 * L ^ 3) * Z := by
    have h2 : C1 * m / b ^ 4 = C1 * (Z / L ^ 4) := by rw [hb, hZ]; field_simp
    have h3 : c2 / (4 * L ^ 3) * Z = c2 * L / 4 * (Z / L ^ 4) := by field_simp
    rw [h2, h3]
    gcongr; linarith
  have e2 : c2 * m ^ 2 / (k * b ^ 3) = c2 / L ^ 3 * Z := by rw [hb, hZ]; field_simp
  have e3 : C3 * m ^ 3 / (k ^ 2 * b ^ 6) ≤ c2 / (4 * L ^ 3) * Z := by
    have h2 : C3 * m ^ 3 / (k ^ 2 * b ^ 6) = C3 * (m / k) ^ 4 * (Z / L ^ 6) := by rw [hb, hZ]; field_simp
    have h3 : c2 / (4 * L ^ 3) * Z = c2 * L ^ 3 / 4 * (Z / L ^ 6) := by field_simp
    rw [h2, h3]
    have h4 : m / k ≤ C₃ := by rw [div_le_iff₀ hk0]; exact hmk
    have h5 : C3 * (m / k) ^ 4 ≤ C3 * C₃ ^ 4 := by gcongr
    gcongr; linarith
  have e4 : c2 / (2 * L ^ 3) * Z = c2 / L ^ 3 * Z - c2 / (4 * L ^ 3) * Z - c2 / (4 * L ^ 3) * Z := by
    field_simp; ring
  rw [← hZ, e4]
  linarith

/-- Minimizers have `T ≤ (3/16) M`. -/
theorem T_add_P_le {U : H2 2} (hU : IsMinimizer 1 1 k U) : T k U + P U < 3 / 16 * M U := by
  have h1 := (NegativeEnergy.negative_constrained_energy (k := k) one_pos one_pos hU.1).2
  rw [← hU.2] at h1
  rw [← energy_excess]; linarith

/-- No radial minimizer of mass at most `C₃k` when `k` is large. -/
theorem mid_not_radial {C₃ : ℝ} (hC₃ : 1 ≤ C₃) : ∃ k₁ : ℝ, 1 ≤ k₁ ∧ ∀ k : ℝ, k₁ ≤ k → ∀ U : H2 2,
    IsMinimizer 1 1 k U → M U ≤ C₃ * k → ¬ ∀ a, rotU a U = U := by
  obtain ⟨c, hc, hup⟩ := upper_mid hC₃
  obtain ⟨C, hC, hq⟩ := radial_quartic_scaled
  refine ⟨1 + c * C₃ ^ 4 + C ^ 6 * C₃ ^ 2 / c, by
    have : 0 ≤ c * C₃ ^ 4 + C ^ 6 * C₃ ^ 2 / c := by positivity
    linarith, fun k hk U hU hm hrad => ?_⟩
  have hk1 : 1 ≤ k := by
    have : 0 ≤ c * C₃ ^ 4 + C ^ 6 * C₃ ^ 2 / c := by positivity
    linarith
  have hkA : 1 + c * C₃ ^ 4 ≤ k := by
    have : 0 ≤ C ^ 6 * C₃ ^ 2 / c := by positivity
    linarith
  have hkB : C ^ 6 * C₃ ^ 2 / c < k := by
    have : 0 ≤ c * C₃ ^ 4 := by positivity
    linarith
  have hk0 : 0 < k := by linarith
  have hM := hU.1
  obtain ⟨m, hm'⟩ : ∃ m, m = M U := ⟨_, rfl⟩
  have hE := hup k (M U) hk1 hM hm
  rw [← hU.2, energy_eq] at hE
  have hS := S_nonneg U
  have hT := T_nonneg k U
  have hP := P_nonneg U
  have hTP := T_add_P_le hU
  rw [← hm'] at hE hTP hm hM
  obtain ⟨D, hD⟩ : ∃ D, D = T k U + c * (m ^ 5 / k ^ 4) := ⟨_, rfl⟩
  have hDQ : D ≤ 1 / 2 * Q U := by rw [hD]; linarith
  have hcm : 0 < c * (m ^ 5 / k ^ 4) := by positivity
  have hD0 : 0 < D := by rw [hD]; linarith
  have hmk : m / k ≤ C₃ := by rw [div_le_iff₀ hk0]; exact hm
  have hDle : D ≤ k ^ 4 * m := by
    have h1 : c * (m ^ 5 / k ^ 4) ≤ c * C₃ ^ 4 * m := by
      calc c * (m ^ 5 / k ^ 4) = c * (m / k) ^ 4 * m := by field_simp
        _ ≤ c * C₃ ^ 4 * m := by gcongr
    have h2 : (1 + c * C₃ ^ 4) * m ≤ k ^ 4 * m := by
      have : k ≤ k ^ 4 := le_self_pow₀ hk1 (by norm_num)
      gcongr; linarith
    rw [hD]; linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (D / (k ^ 4 * m)) ^ (((6 : ℕ) : ℝ)⁻¹) := ⟨_, rfl⟩
  have hr0 : 0 < D / (k ^ 4 * m) := by positivity
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη6 : η ^ 6 = D / (k ^ 4 * m) := by rw [hη]; exact Real.rpow_inv_natCast_pow hr0.le (by norm_num)
  have hη1 : η ≤ 1 := by
    rw [hη]; exact Real.rpow_le_one hr0.le ((div_le_one (by positivity)).2 hDle) (by positivity)
  have hDη : D = k ^ 4 * (η ^ 6 * m) := by rw [hη6]; field_simp
  have hquart := hq k hk0 U (by rw [← hm']; exact hM) hrad η hη0 hη1 (by
    rw [← hm', ← hDη, hD]; linarith)
  rw [← hm'] at hquart
  -- `k²η ≤ C m`
  have hηm : k ^ 2 * η ≤ C * m := by
    have h1 : k ^ 2 * m * η ^ 5 * (k ^ 2 * η) ≤ k ^ 2 * m * η ^ 5 * (C * m) := by
      calc k ^ 2 * m * η ^ 5 * (k ^ 2 * η) = D := by rw [hDη]; ring
        _ ≤ 1 / 2 * (C * k ^ 2 * m ^ 2 * η ^ 5) := hDQ.trans (by gcongr)
        _ ≤ C * k ^ 2 * m ^ 2 * η ^ 5 := by
          have : 0 ≤ C * k ^ 2 * m ^ 2 * η ^ 5 := by positivity
          linarith
        _ = _ := by ring
    exact le_of_mul_le_mul_left h1 (by positivity)
  have h6 : (k ^ 2 * η) ^ 6 ≤ (C * m) ^ 6 := pow_le_pow_left₀ (by positivity) hηm 6
  have h7 : c * k ^ 4 * m ^ 4 ≤ C ^ 6 * m ^ 2 * m ^ 4 := by
    have h8 : c * (m ^ 5 / k ^ 4) ≤ k ^ 4 * (η ^ 6 * m) := by rw [← hDη, hD]; linarith
    have h9 : c * k ^ 4 * m ^ 4 = c * (m ^ 5 / k ^ 4) * (k ^ 8 / m) := by field_simp
    have h10 : k ^ 4 * (η ^ 6 * m) * (k ^ 8 / m) = (k ^ 2 * η) ^ 6 := by field_simp
    calc c * k ^ 4 * m ^ 4 ≤ k ^ 4 * (η ^ 6 * m) * (k ^ 8 / m) := by rw [h9]; gcongr
      _ = (k ^ 2 * η) ^ 6 := h10
      _ ≤ (C * m) ^ 6 := h6
      _ = _ := by ring
  have h8 : c * k ^ 4 ≤ C ^ 6 * m ^ 2 := le_of_mul_le_mul_right h7 (by positivity)
  have h9 : c * k ^ 4 ≤ C ^ 6 * C₃ ^ 2 * k ^ 2 := by
    calc c * k ^ 4 ≤ C ^ 6 * m ^ 2 := h8
      _ ≤ C ^ 6 * (C₃ * k) ^ 2 := by gcongr
      _ = _ := by ring
  have h10 : c * k ^ 2 ≤ C ^ 6 * C₃ ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < k ^ 2)
    calc c * k ^ 2 * k ^ 2 = c * k ^ 4 := by ring
      _ ≤ _ := h9
  rw [div_lt_iff₀ hc] at hkB
  have h11 : k * c ≤ c * k ^ 2 := by
    calc k * c = c * (k * 1) := by ring
      _ ≤ c * (k * k) := by gcongr
      _ = _ := by ring
  linarith

/-! ### Large masses -/

theorem large_not_radial : ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ k : ℝ, C₃ ≤ k → ∀ U : H2 2, IsMinimizer 1 1 k U → C₃ * k ≤ M U →
    ¬ ∀ a, rotU a U = U := by
  obtain ⟨C, hC, hup⟩ := droplet_upper
  obtain ⟨L, hL⟩ : ∃ L, L = 100000 * C := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  refine ⟨40 + L ^ 2, by nlinarith [sq_nonneg L], fun k hk U hU hm hrad => ?_⟩
  have hk40 : 40 ≤ k := by nlinarith [sq_nonneg L]
  have hkL : L ^ 2 < k := by linarith
  have hk0 : 0 < k := by linarith
  have hm1 : 12 * k ≤ M U := by nlinarith [sq_nonneg L]
  have hm2 : L ^ 2 * k < M U := by nlinarith
  have hm3 : 3 * Real.pi ≤ M U := by nlinarith [Real.pi_lt_four]
  have h1 := radial_lower hk40 hrad hm3
  have h2 := hup k (M U) (by linarith) hm1
  rw [← hU.2, energy_excess] at h2
  obtain ⟨m, hm'⟩ : ∃ m, m = M U := ⟨_, rfl⟩
  rw [← hm'] at h1 h2 hm2
  have hm0 : 0 < m := by rw [hm']; exact hU.1
  have hu : 0 < √k := Real.sqrt_pos.2 hk0
  have hv : 0 < √m := Real.sqrt_pos.2 hm0
  have hu2 : √k ^ 2 = k := Real.sq_sqrt hk0.le
  have hv2 : √m ^ 2 = m := Real.sq_sqrt hm0.le
  have h3 : min (k * √m) m ≤ L * (√k * √m) := by
    rw [hL, ← Real.sqrt_mul hk0.le]; linarith
  rcases min_le_iff.1 h3 with h | h
  · have h4 : √k ≤ L := by
      have h5 : √k * (√k * √m) ≤ L * (√k * √m) := by
        calc √k * (√k * √m) = √k ^ 2 * √m := by ring
          _ = k * √m := by rw [hu2]
          _ ≤ _ := h
      exact le_of_mul_le_mul_right h5 (by positivity)
    have h5 := pow_le_pow_left₀ hu.le h4 2
    rw [hu2] at h5; linarith
  · have h4 : √m ≤ L * √k := by
      have h5 : √m * √m ≤ L * √k * √m := by
        calc √m * √m = √m ^ 2 := by ring
          _ = m := hv2
          _ ≤ _ := h
          _ = _ := by ring
      exact le_of_mul_le_mul_right h5 hv
    have h5 := pow_le_pow_left₀ hv.le h4 2
    rw [mul_pow, hu2, hv2] at h5; linarith

/-- Normalized form of the theorem. -/
theorem strong_shell_normalized : ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ k : ℝ, k₀ ≤ k → ∀ U : H2 2, IsMinimizer 1 1 k U →
    ¬ ∀ a, rotU a U = U := by
  obtain ⟨C₃, hC₃, hlarge⟩ := large_not_radial
  obtain ⟨k₁, hk₁, hmid⟩ := mid_not_radial hC₃
  refine ⟨max C₃ k₁, by positivity, fun k hk U hU => ?_⟩
  rcases le_total (M U) (C₃ * k) with h | h
  · exact hmid k ((le_max_right _ _).trans hk) U hU h
  · exact hlarge k ((le_max_left _ _).trans hk) U hU h

/-! ### General parameters -/

/-- `U` is radially symmetric about some point. -/
def RadialAboutPoint (U : H2 2) : Prop := ∃ y : R2, ∀ a : ℝ, rotU a (translate y U) = translate y U

theorem isMinimizer_translate {U : H2 2} (hU : IsMinimizer β γ k U) (y : R2) : IsMinimizer β γ k (translate y U) := by
  refine ⟨by rw [M_translate]; exact hU.1, ?_⟩
  rw [energy_translate, M_translate]; exact hU.2

/-- **GC18 (strong shell).** There is an absolute `κ₀ > 0` such that whenever `κ₀β² ≤ k⁴γ`, no minimizer of any mass
is radially symmetric about any point. -/
theorem strong_shell : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ β γ k : ℝ, 0 < β → 0 < γ → κ₀ * β ^ 2 ≤ k ^ 4 * γ →
    ∀ U : H2 2, IsMinimizer β γ k U → ¬ RadialAboutPoint U := by
  obtain ⟨k₀, hk₀, h⟩ := strong_shell_normalized
  refine ⟨k₀ ^ 4, by positivity, fun β γ k hβ hγ hk U hU => ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨W, hW⟩ : ∃ W, W = translate y U := ⟨_, rfl⟩
  have hWm : IsMinimizer β γ k W := by rw [hW]; exact isMinimizer_translate hU y
  rw [← hW] at hy
  -- scaling to `β = γ = 1`
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = √(√γ)⁻¹ := ⟨_, rfl⟩
  have hsγ : 0 < √γ := Real.sqrt_pos.2 hγ
  have hA0 : 0 < A := by rw [hA]; positivity
  have hA2 : A ^ 2 = (√γ)⁻¹ := by rw [hA]; exact Real.sq_sqrt (by positivity)
  have hA4 : A ^ 4 = γ⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hA2, inv_pow, Real.sq_sqrt hγ.le]
  obtain ⟨lam, hl⟩ : ∃ lam : ℝ, lam = √(β * A ^ 2) := ⟨_, rfl⟩
  have hl0 : 0 < lam := by rw [hl]; positivity
  have hl2 : lam ^ 2 = β * A ^ 2 := by rw [hl]; exact Real.sq_sqrt (by positivity)
  have hl4 : lam ^ 4 = β ^ 2 / γ := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hl2, mul_pow, ← pow_mul, hA4]; field_simp
  have e1 : β * A ^ 2 / lam ^ 2 = 1 := by rw [hl2]; exact div_self (by positivity)
  have e2 : γ * A ^ 4 = 1 := by rw [hA4]; exact mul_inv_cancel₀ hγ.ne'
  -- replace `k` by `|k|`
  have hT : ∀ V : H2 2, energy β γ |k| V = energy β γ k V := fun V => by
    rw [energy_eq, energy_eq, T_eq, T_eq, sq_abs, show |k| ^ 4 = k ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
  have hI : ∀ μ, Imin β γ |k| μ = Imin β γ k μ := fun μ => by
    unfold Imin; congr 1; exact Set.image_congr fun V _ => hT V
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = |k| / lam := ⟨_, rfl⟩
  have hκ0 : k₀ ≤ κ := by
    have h1 : k₀ ^ 4 ≤ κ ^ 4 := by
      rw [hκ, div_pow, hl4, show |k| ^ 4 = k ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul], div_div_eq_mul_div, le_div_iff₀ (by positivity)]
      exact hk
    exact (pow_le_pow_iff_left₀ hk₀.le (by rw [hκ]; positivity) four_ne_zero).1 h1
  obtain ⟨V, hV⟩ : ∃ V, V = smul ((A⁻¹ : ℝ) : ℂ) (dil (inv_pos.2 hl0) W) := ⟨_, rfl⟩
  have hMV : M V = A⁻¹ ^ 2 * M W := by rw [hV, M_smul, M_dil]; simp
  have hEV : energy 1 1 κ V = A⁻¹ ^ 2 * lam⁻¹ ^ 4 * energy β γ |k| W := by
    rw [hV, GC06Classification.energy_scaled (inv_pos.2 hl0)]
    congr 2
    · rw [one_mul, inv_pow, inv_pow, hl2]; field_simp
    · rw [one_mul, inv_pow, hA4, inv_inv]
    · rw [hκ]; field_simp
  have hMV0 : 0 < M V := by rw [hMV]; have := hWm.1; positivity
  have hIV : Imin β γ |k| (M W) = A ^ 2 * lam ^ 4 * Imin 1 1 κ (M V) := by
    have h1 := GC06Classification.Imin_scaled hβ hγ hA0 hl0 |k| hMV0
    rw [e1, e2, ← hκ] at h1
    rw [← h1, hMV]; congr 1; field_simp
  have hVm : IsMinimizer 1 1 κ V := by
    refine ⟨hMV0, ?_⟩
    rw [hEV, hT, hWm.2, ← hI, hIV]; field_simp
  refine h κ hκ0 V hVm fun a => ?_
  rw [hV, rotU_smul, rotU_dil, hy a]

end ReyesMath.GC18
