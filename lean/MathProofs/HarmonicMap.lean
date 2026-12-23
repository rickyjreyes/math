import Mathlib

/-!
# The original WCT harmonic–subharmonic map and the double-cover torus sectors

Exact statements behind `papers/harmonic-map/`.

* The topological correction of the original mass map, `((n mod 3) − 1)(−1)ⁿ`, is a
  function on `ℤ/6`: antiperiodic under `n ↦ n + 3`, periodic under `n ↦ n + 6`.
* `ℤ/6` has no element of order 4 or 5, so the subharmonic depth set `{1,…,6}` is not
  the set of orders of the hexagonal rotation group.
* The harmonic base term `h/(h+1)` lies in `[1/2, 1)` for `h ≥ 1`.
* Integer phase winding is `2π`-periodic, including both components of the manuscript's
  two-layer construction; only half-integer winding is antiperiodic.
* Cyclic lifts: `ω³ = 1`, `ζ³ = −1`, `ζ⁶ = 1`, `ζ̃⁶ = −1`, `ζ̃¹² = 1`.
* The four spin-structure sectors of `N = a² + 2b²`: in units of `N/4` their spectra
  lie in fixed residue classes, which fixes their lowest transitions
  (`2`, `9`, `3`, `11/3`).
* Multiplicative independence of the candidate branch ratios `3/2`, `11/3`, `6`, so no
  rational relation `k = (n/j) k₀` connects their log-frequencies.

None of these theorems selects a sector or a branch for a physical system.
-/

namespace ReyesMath.HarmonicMap

open Real Complex

/-- `Δ_topo / β` of the original map at a natural index. -/
def topo (n : ℕ) : ℤ := (((n % 3 : ℕ) : ℤ) - 1) * (-1) ^ n

/-- One period of `Δ_topo / β`: `−1, 0, 1, 1, 0, −1`. -/
theorem topo_values :
    topo 0 = -1 ∧ topo 1 = 0 ∧ topo 2 = 1 ∧ topo 3 = 1 ∧ topo 4 = 0 ∧ topo 5 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [topo]

/-- `Δ_topo` changes sign under a shift of three. -/
theorem topo_antiperiodic (n : ℕ) : topo (n + 3) = -topo n := by
  unfold topo
  rw [Nat.add_mod_right, pow_add]
  ring

/-- Hence `Δ_topo` has period six: it is a function on `ℤ/6`. -/
theorem topo_period_six (n : ℕ) : topo (n + 6) = topo n := by
  rw [show n + 6 = n + 3 + 3 by omega, topo_antiperiodic, topo_antiperiodic, neg_neg]

/-- No element of `ℤ/6` has order 4 or 5. -/
theorem zmod_six_no_order_four_or_five (x : ZMod 6) :
    (4 * x = 0 → 2 * x = 0) ∧ (5 * x = 0 → x = 0) := by
  revert x
  decide

/-- The harmonic base factor `h/(h+1)` of the original map lies in `[1/2, 1)` for `h ≥ 1`. -/
theorem harmonic_base_bounded {h : ℝ} (hh : 1 ≤ h) : 1 / 2 ≤ h / (h + 1) ∧ h / (h + 1) < 1 := by
  have hp : 0 < h + 1 := by linarith
  constructor
  · rw [le_div_iff₀ hp]
    linarith
  · rw [div_lt_one hp]
    linarith

/-- Integer phase winding is `2π`-periodic. -/
theorem integer_winding_periodic (m : ℤ) (θ : ℝ) :
    Complex.exp (I * ((m : ℂ) * ((θ : ℂ) + 2 * (π : ℂ)))) = Complex.exp (I * ((m : ℂ) * (θ : ℂ))) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨m, by ring⟩

/-- First component of the manuscript's two-layer construction (§61.4). -/
noncomputable def psiPlus (A : ℂ) (m : ℤ) (ω t θ : ℝ) : ℂ :=
  A * Complex.exp (I * ((m : ℂ) * (θ : ℂ) - (ω : ℂ) * (t : ℂ)))

/-- Second component, with winding `m + 1` and constant offset `π`. -/
noncomputable def psiMinus (A : ℂ) (m : ℤ) (ω t θ : ℝ) : ℂ :=
  A * Complex.exp (I * (((m : ℂ) + 1) * (θ : ℂ) - (ω : ℂ) * (t : ℂ) + (π : ℂ)))

/-- Both components of the two-layer construction return to themselves after `2π`:
the construction is periodic, not antiperiodic. -/
theorem two_layer_periodic (A : ℂ) (m : ℤ) (ω t θ : ℝ) :
    psiPlus A m ω t (θ + 2 * π) = psiPlus A m ω t θ ∧
    psiMinus A m ω t (θ + 2 * π) = psiMinus A m ω t θ := by
  constructor
  · unfold psiPlus
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩
  · unfold psiMinus
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m + 1, by push_cast; ring⟩

/-- Half-integer winding is antiperiodic: `ψ(θ + 2π) = −ψ(θ)`. -/
theorem half_integer_antiperiodic (m : ℤ) (θ : ℝ) :
    Complex.exp (I * (((m : ℂ) + 1 / 2) * ((θ : ℂ) + 2 * (π : ℂ)))) =
      -Complex.exp (I * (((m : ℂ) + 1 / 2) * (θ : ℂ))) := by
  have h : -Complex.exp (I * (((m : ℂ) + 1 / 2) * (θ : ℂ))) =
      Complex.exp (I * (((m : ℂ) + 1 / 2) * (θ : ℂ)) + (π : ℂ) * I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [h, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨m, by ring⟩

/-- Cyclic lifts: the `A₂` Coxeter rotation `ω = e^{2πi/3}` has `ω³ = 1`; the hexagonal
rotation `ζ = e^{iπ/3}` has `ζ³ = −1` and `ζ⁶ = 1`; its double-cover lift
`ζ̃ = e^{iπ/6}` has `ζ̃⁶ = −1` and `ζ̃¹² = 1`. -/
theorem cyclic_lifts :
    Complex.exp (2 * π * I / 3) ^ 3 = 1 ∧
    Complex.exp (π * I / 3) ^ 3 = -1 ∧ Complex.exp (π * I / 3) ^ 6 = 1 ∧
    Complex.exp (π * I / 6) ^ 6 = -1 ∧ Complex.exp (π * I / 6) ^ 12 = 1 := by
  have h3 : Complex.exp (π * I / 3) ^ 3 = -1 := by
    rw [← Complex.exp_nat_mul]
    have : ((3 : ℕ) : ℂ) * (π * I / 3) = π * I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  have h6 : Complex.exp (π * I / 6) ^ 6 = -1 := by
    rw [← Complex.exp_nat_mul]
    have : ((6 : ℕ) : ℂ) * (π * I / 6) = π * I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  refine ⟨?_, h3, ?_, h6, ?_⟩
  · rw [← Complex.exp_nat_mul]
    have : ((3 : ℕ) : ℂ) * (2 * π * I / 3) = 2 * π * I := by push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  · rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3]
    norm_num
  · rw [show (12 : ℕ) = 6 * 2 from rfl, pow_mul, h6]
    norm_num

/-- AA sector (antiperiodic in both cycles): `4N = (2a+1)² + 2(2b+1)² ≡ 3 (mod 8)`. -/
theorem aa_residue (a b : ℤ) : ((2 * a + 1) ^ 2 + 2 * (2 * b + 1) ^ 2) % 8 = 3 := by
  have h : (((2 * a + 1) ^ 2 + 2 * (2 * b + 1) ^ 2 - 3 : ℤ) : ZMod 8) = 0 := by
    push_cast
    generalize (a : ZMod 8) = x
    generalize (b : ZMod 8) = y
    revert x y
    decide
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h
  push_cast at hd
  generalize (2 * a + 1) ^ 2 + 2 * (2 * b + 1) ^ 2 = v at hd ⊢
  omega

/-- AP sector (antiperiodic in the first cycle): `4N = (2a+1)² + 2(2b)² ≡ 1 (mod 8)`. -/
theorem ap_residue (a b : ℤ) : ((2 * a + 1) ^ 2 + 2 * (2 * b) ^ 2) % 8 = 1 := by
  have h : (((2 * a + 1) ^ 2 + 2 * (2 * b) ^ 2 - 1 : ℤ) : ZMod 8) = 0 := by
    push_cast
    generalize (a : ZMod 8) = x
    generalize (b : ZMod 8) = y
    revert x y
    decide
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h
  push_cast at hd
  generalize (2 * a + 1) ^ 2 + 2 * (2 * b) ^ 2 = v at hd ⊢
  omega

/-- PA sector (antiperiodic in the second cycle): `4N = (2a)² + 2(2b+1)² ≡ 2 (mod 4)`. -/
theorem pa_residue (a b : ℤ) : ((2 * a) ^ 2 + 2 * (2 * b + 1) ^ 2) % 4 = 2 := by
  have h : (((2 * a) ^ 2 + 2 * (2 * b + 1) ^ 2 - 2 : ℤ) : ZMod 4) = 0 := by
    push_cast
    generalize (a : ZMod 4) = x
    generalize (b : ZMod 4) = y
    revert x y
    decide
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h
  push_cast at hd
  generalize (2 * a) ^ 2 + 2 * (2 * b + 1) ^ 2 = v at hd ⊢
  omega

/-- Gaps that fix the lowest transition of each antiperiodic sector:
AA levels are `3` or `≥ 11`, AP levels `1` or `≥ 9`, PA levels `2` or `≥ 6`. -/
theorem antiperiodic_sector_gaps (a b : ℤ) :
    ((2 * a + 1) ^ 2 + 2 * (2 * b + 1) ^ 2 = 3 ∨ 11 ≤ (2 * a + 1) ^ 2 + 2 * (2 * b + 1) ^ 2) ∧
    ((2 * a + 1) ^ 2 + 2 * (2 * b) ^ 2 = 1 ∨ 9 ≤ (2 * a + 1) ^ 2 + 2 * (2 * b) ^ 2) ∧
    ((2 * a) ^ 2 + 2 * (2 * b + 1) ^ 2 = 2 ∨ 6 ≤ (2 * a) ^ 2 + 2 * (2 * b + 1) ^ 2) := by
  have r1 := aa_residue a b
  have r2 := ap_residue a b
  have r3 := pa_residue a b
  have p1 : 0 ≤ (2 * a + 1) ^ 2 + 2 * (2 * b + 1) ^ 2 := by positivity
  have p2 : 0 ≤ (2 * a + 1) ^ 2 + 2 * (2 * b) ^ 2 := by positivity
  have p3 : 0 ≤ (2 * a) ^ 2 + 2 * (2 * b + 1) ^ 2 := by positivity
  generalize (2 * a + 1) ^ 2 + 2 * (2 * b + 1) ^ 2 = u at *
  generalize (2 * a + 1) ^ 2 + 2 * (2 * b) ^ 2 = v at *
  generalize (2 * a) ^ 2 + 2 * (2 * b + 1) ^ 2 = w at *
  omega

/-- The levels just named are attained: AA `3 = 1²+2·1²` and `11 = 3²+2·1²`;
AP `1` and `9 = 3²`; PA `2` and `6 = 2²+2·1²`. -/
theorem sector_levels_attained :
    (1 : ℤ) ^ 2 + 2 * 1 ^ 2 = 3 ∧ (3 : ℤ) ^ 2 + 2 * 1 ^ 2 = 11 ∧
    (1 : ℤ) ^ 2 + 2 * 0 ^ 2 = 1 ∧ (3 : ℤ) ^ 2 + 2 * 0 ^ 2 = 9 ∧
    (0 : ℤ) ^ 2 + 2 * 1 ^ 2 = 2 ∧ (2 : ℤ) ^ 2 + 2 * 1 ^ 2 = 6 := by
  norm_num

/-- `(11/3)^p ≠ (3/2)^q` for `q > 0`: in integers, `11^p 2^q ≠ 3^(p+q)`. -/
theorem gwtc_fe_branches_independent (p q : ℕ) (hq : 0 < q) : 11 ^ p * 2 ^ q ≠ 3 ^ (p + q) := by
  intro h
  have h1 : Even (11 ^ p * 2 ^ q) := (Nat.even_pow.mpr ⟨even_two, hq.ne'⟩).mul_left _
  have h2 : Odd (3 ^ (p + q)) := Odd.pow ⟨1, by norm_num⟩
  rw [h] at h1
  exact (Nat.not_even_iff_odd.mpr h2) h1

/-- `6^p ≠ (3/2)^q` unless `p = q = 0`: in integers, `2^(p+q) 3^p ≠ 3^q`. -/
theorem cms_fe_branches_independent (p q : ℕ) (hpq : 0 < p + q) : 2 ^ (p + q) * 3 ^ p ≠ 3 ^ q := by
  intro h
  have h1 : Even (2 ^ (p + q) * 3 ^ p) := (Nat.even_pow.mpr ⟨even_two, hpq.ne'⟩).mul_right _
  have h2 : Odd (3 ^ q) := Odd.pow ⟨1, by norm_num⟩
  rw [h] at h1
  exact (Nat.not_even_iff_odd.mpr h2) h1

/-- `(11/3)^p ≠ 6^q` for `q > 0`: in integers, `11^p ≠ 2^q 3^(p+q)`. -/
theorem gwtc_cms_branches_independent (p q : ℕ) (hq : 0 < q) : 11 ^ p ≠ 2 ^ q * 3 ^ (p + q) := by
  intro h
  have h1 : Even (2 ^ q * 3 ^ (p + q)) := (Nat.even_pow.mpr ⟨even_two, hq.ne'⟩).mul_right _
  have h2 : Odd (11 ^ p) := Odd.pow ⟨5, by norm_num⟩
  rw [← h] at h1
  exact (Nat.not_even_iff_odd.mpr h2) h1

end ReyesMath.HarmonicMap

#print axioms ReyesMath.HarmonicMap.topo_values
#print axioms ReyesMath.HarmonicMap.topo_antiperiodic
#print axioms ReyesMath.HarmonicMap.topo_period_six
#print axioms ReyesMath.HarmonicMap.zmod_six_no_order_four_or_five
#print axioms ReyesMath.HarmonicMap.harmonic_base_bounded
#print axioms ReyesMath.HarmonicMap.integer_winding_periodic
#print axioms ReyesMath.HarmonicMap.two_layer_periodic
#print axioms ReyesMath.HarmonicMap.half_integer_antiperiodic
#print axioms ReyesMath.HarmonicMap.cyclic_lifts
#print axioms ReyesMath.HarmonicMap.aa_residue
#print axioms ReyesMath.HarmonicMap.ap_residue
#print axioms ReyesMath.HarmonicMap.pa_residue
#print axioms ReyesMath.HarmonicMap.antiperiodic_sector_gaps
#print axioms ReyesMath.HarmonicMap.sector_levels_attained
#print axioms ReyesMath.HarmonicMap.gwtc_fe_branches_independent
#print axioms ReyesMath.HarmonicMap.cms_fe_branches_independent
#print axioms ReyesMath.HarmonicMap.gwtc_cms_branches_independent
