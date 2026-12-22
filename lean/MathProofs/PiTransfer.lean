import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Where a factor π can enter a ratio of log frequencies

Kernel-checked core of `papers/pi-derivation`. A log-periodic mode with log period
`P` has log frequency `k = 2π / P`. The proposed transfer `k_A = π k_G` is the
statement `P_G = π P_A`. We prove that it cannot hold when both periods are rational
multiples of one log step (rung-defined domains, rational-degree observables, or
multiplicatively dependent spectral ratios), record the exact chain constants, show
that fixed-offset transitions and chirp masses preserve a ladder's ratio, compute the
modulus of a complex power under rotation, and exclude the algebraic scaling
exponents of the WCT functional as the hypothesized frequency.

No physical premise is formalized. Transcendence of `log (3/2)` (Hermite–Lindemann)
is not available in this Mathlib release and is not used.
-/

namespace ReyesMath.PiTransfer

open Real

/-- Log frequency of a mode with log period `P`. -/
noncomputable def freq (P : ℝ) : ℝ := 2 * π / P

/-- `k_A = π k_G` is exactly `P_G = π P_A`. -/
theorem freq_eq_pi_mul_iff {PA PG : ℝ} (hA : PA ≠ 0) (hG : PG ≠ 0) :
    freq PA = π * freq PG ↔ PG = π * PA := by
  unfold freq
  have h2π : (2 * π) ≠ 0 := by positivity
  rw [← mul_div_assoc, div_eq_div_iff hA hG]
  constructor
  · intro h
    apply mul_left_cancel₀ h2π
    linear_combination h
  · intro h
    rw [h]
    ring

/-- Active-domain closure `k_i L_i = 2π n_i` gives `k_A n_G L_A = k_G n_A L_G`. -/
theorem closure_cross {kA kG LA LG nA nG : ℝ}
    (hA : kA * LA = 2 * π * nA) (hG : kG * LG = 2 * π * nG) :
    kA * (nG * LA) = kG * (nA * LG) := by
  linear_combination nG * hA - nA * hG

/-- `π` times a nonzero rational is never rational. -/
theorem pi_mul_rat_ne (a b : ℚ) (ha : a ≠ 0) : π * (a : ℝ) ≠ (b : ℝ) := by
  intro h
  have ha' : (a : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha
  have hπ : π = (b : ℝ) / a := by
    rw [← h]
    exact (mul_div_cancel_right₀ π ha').symm
  exact irrational_pi.ne_rat (b / a) (by rw [Rat.cast_div]; exact hπ)

/-- Domains whose endpoints are rungs of a common log step `P` (widths `D_A P`,
`D_G P`) with integer windings cannot carry `k_A = π k_G`. -/
theorem not_pi_of_rung_domains {kA kG P : ℝ} {DA DG nA nG : ℕ}
    (hkG : kG ≠ 0) (hP : P ≠ 0) (hDA : DA ≠ 0) (hnG : nG ≠ 0)
    (hA : kA * (DA * P) = 2 * π * nA) (hG : kG * (DG * P) = 2 * π * nG) :
    kA ≠ π * kG := by
  intro h
  have key := closure_cross hA hG
  rw [h] at key
  have h2 : (kG * P) * (π * ((nG : ℝ) * DA)) = (kG * P) * ((nA : ℝ) * DG) := by
    linear_combination key
  have h3 := mul_left_cancel₀ (mul_ne_zero hkG hP) h2
  have hne : ((nG * DA : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero hnG hDA
  exact pi_mul_rat_ne _ ((nA * DG : ℕ) : ℚ) hne (by push_cast; linarith [h3])

/-- Log periods that are rational multiples of the logarithms of two multiplicatively
dependent ratios (`r_G ^ m = r_A ^ n`, `m ≠ 0`) never differ by a factor π. This covers
every power-law observable of rational degree read on one geometric ladder. -/
theorem not_pi_of_dependent_bases {rA rG : ℝ} {m n : ℕ} {qA qG : ℚ}
    (hm : m ≠ 0) (hqA : qA ≠ 0) (hlog : Real.log rA ≠ 0)
    (hdep : rG ^ m = rA ^ n) :
    (qG : ℝ) * Real.log rG ≠ π * ((qA : ℝ) * Real.log rA) := by
  intro h
  have hl : (m : ℝ) * Real.log rG = n * Real.log rA := by
    rw [← Real.log_pow, ← Real.log_pow, hdep]
  have h3 : ((qG : ℝ) * n) * Real.log rA = (π * ((qA : ℝ) * m)) * Real.log rA := by
    linear_combination (m : ℝ) * h - (qG : ℝ) * hl
  have h4 := mul_right_cancel₀ hlog h3
  have hne : qA * (m : ℚ) ≠ 0 := mul_ne_zero hqA (by exact_mod_cast hm)
  exact pi_mul_rat_ne (qA * m) (qG * n) hne (by push_cast; linarith [h4])

/-- The chain constants: with `λ_A = √(3/2)`, `k_A = 2π / log λ_A = 4π / log (3/2)`,
the hypothesized `k_G = 4 / log (3/2)` advances exactly two radians of phase per
atomic step, and `k_A` exactly `2π`. -/
theorem chain_constants :
    (4 / Real.log (3 / 2)) * Real.log (Real.sqrt (3 / 2)) = 2 ∧
    (4 * π / Real.log (3 / 2)) * Real.log (Real.sqrt (3 / 2)) = 2 * π ∧
    (4 * π / Real.log (3 / 2)) = π * (4 / Real.log (3 / 2)) := by
  have hpos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hne : Real.log (3 / 2) ≠ 0 := hpos.ne'
  rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    try ring
  · field_simp
    try ring
  · ring

/-- Fixed-offset transitions of a geometric ladder `x j = x₀ λ^j` form a geometric
sequence with the same ratio `λ`. -/
theorem transitions_geometric (x₀ l : ℝ) (j Δ : ℕ) :
    x₀ * l ^ (j + 1 + Δ) - x₀ * l ^ (j + 1) = l * (x₀ * l ^ (j + Δ) - x₀ * l ^ j) := by
  ring

/-- Chirp mass. -/
noncomputable def chirp (m₁ m₂ : ℝ) : ℝ :=
  (m₁ * m₂) ^ ((3 : ℝ) / 5) / (m₁ + m₂) ^ ((1 : ℝ) / 5)

/-- The chirp mass is homogeneous of degree one. -/
theorem chirp_homogeneous {s m₁ m₂ : ℝ} (hs : 0 < s) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    chirp (s * m₁) (s * m₂) = s * chirp m₁ m₂ := by
  unfold chirp
  have e1 : s * m₁ * (s * m₂) = (s * s) * (m₁ * m₂) := by ring
  have e2 : s * m₁ + s * m₂ = s * (m₁ + m₂) := by ring
  have a1 : ((s * s) * (m₁ * m₂)) ^ ((3 : ℝ) / 5) = (s * s) ^ ((3 : ℝ) / 5) * (m₁ * m₂) ^ ((3 : ℝ) / 5) :=
    Real.mul_rpow (by positivity) (by positivity)
  have a2 : (s * s) ^ ((3 : ℝ) / 5) = s ^ ((3 : ℝ) / 5) * s ^ ((3 : ℝ) / 5) := Real.mul_rpow hs.le hs.le
  have a3 : (s * (m₁ + m₂)) ^ ((1 : ℝ) / 5) = s ^ ((1 : ℝ) / 5) * (m₁ + m₂) ^ ((1 : ℝ) / 5) :=
    Real.mul_rpow hs.le (by positivity)
  rw [e1, e2, a1, a2, a3]
  have hss : s ^ ((3 : ℝ) / 5) * s ^ ((3 : ℝ) / 5) = s * s ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_add hs, show (3 : ℝ) / 5 + 3 / 5 = 1 + 1 / 5 by norm_num,
      Real.rpow_add hs, Real.rpow_one]
  rw [hss]
  have h5 : 0 < s ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hs _
  rw [mul_div_mul_comm, mul_div_assoc, div_self h5.ne', mul_one]

/-- A positive single-valued quantity on a closed loop has zero net log increment. -/
theorem closed_loop_log_increment {X : ℝ → ℝ} {T : ℝ} (hper : ∀ t, X (t + T) = X t) (t : ℝ) :
    Real.log (X (t + T)) - Real.log (X t) = 0 := by
  rw [hper, sub_self]

/-- Modulus of the complex power `exp((s + iν)(L + iθ))` is `exp(sL - νθ)`: an angle
becomes a real log increment only through the imaginary exponent `ν`. -/
theorem monodromy_modulus (s ν L θ : ℝ) :
    ‖Complex.exp ((s + ν * Complex.I) * (L + θ * Complex.I))‖ = Real.exp (s * L - ν * θ) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

/-- A half turn `θ ↦ θ + π` multiplies that modulus by `exp(-νπ)`. -/
theorem half_turn_factor (s ν L θ : ℝ) :
    ‖Complex.exp ((s + ν * Complex.I) * (L + ((θ + π : ℝ) : ℂ) * Complex.I))‖ =
      Real.exp (-(ν * π)) * ‖Complex.exp ((s + ν * Complex.I) * (L + θ * Complex.I))‖ := by
  rw [monodromy_modulus, monodromy_modulus, ← Real.exp_add]
  congr 1
  ring

/-- Linearizing the `d = 3` singular profile (phase mode) gives the indicial polynomial
`p⁴ - 2p³ - p² + 2p - 24 = (p + 2)(p - 3)(p² - p + 4)`. -/
theorem indicial_d3_phase (p : ℝ) :
    p ^ 4 - 2 * p ^ 3 - p ^ 2 + 2 * p - 24 = (p + 2) * (p - 3) * (p ^ 2 - p + 4) := by
  ring

/-- Its quadratic factor has no real root; its roots are `1/2 ± i√15/2`. -/
theorem indicial_d3_quadratic_pos (p : ℝ) : 0 < p ^ 2 - p + 4 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- The hypothesized gravitational frequency exceeds 8. -/
theorem kG_ge_eight : 8 ≤ 4 / Real.log (3 / 2) := by
  have hpos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hle : Real.log (3 / 2) ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    linarith
  rw [le_div_iff₀ hpos]
  linarith

/-- The imaginary scaling exponents of the WCT functional (`√15/2` for the `d = 3`
phase mode, and any exponent below 3) are not the hypothesized frequency. -/
theorem exponent_ne_kG {ν : ℝ} (hν : ν < 3) : ν ≠ 4 / Real.log (3 / 2) := by
  have := kG_ge_eight
  intro h
  linarith

theorem sqrt15_half_lt_three : Real.sqrt 15 / 2 < 3 := by
  have h : Real.sqrt 15 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- For every triangle group the vertex angles `π/p` sum to `π` times the sum of the
reciprocal orders; for `(2,3,6)` they are `π` and `1`. -/
theorem triangle_236 : (1 : ℝ) / 2 + 1 / 3 + 1 / 6 = 1 ∧ π / 2 + π / 3 + π / 6 = π := by
  constructor <;> ring

end ReyesMath.PiTransfer
#print axioms ReyesMath.PiTransfer.freq_eq_pi_mul_iff
#print axioms ReyesMath.PiTransfer.closure_cross
#print axioms ReyesMath.PiTransfer.pi_mul_rat_ne
#print axioms ReyesMath.PiTransfer.not_pi_of_rung_domains
#print axioms ReyesMath.PiTransfer.not_pi_of_dependent_bases
#print axioms ReyesMath.PiTransfer.chain_constants
#print axioms ReyesMath.PiTransfer.transitions_geometric
#print axioms ReyesMath.PiTransfer.chirp_homogeneous
#print axioms ReyesMath.PiTransfer.closed_loop_log_increment
#print axioms ReyesMath.PiTransfer.monodromy_modulus
#print axioms ReyesMath.PiTransfer.half_turn_factor
#print axioms ReyesMath.PiTransfer.indicial_d3_phase
#print axioms ReyesMath.PiTransfer.indicial_d3_quadratic_pos
#print axioms ReyesMath.PiTransfer.kG_ge_eight
#print axioms ReyesMath.PiTransfer.exponent_ne_kG
#print axioms ReyesMath.PiTransfer.sqrt15_half_lt_three
#print axioms ReyesMath.PiTransfer.triangle_236
