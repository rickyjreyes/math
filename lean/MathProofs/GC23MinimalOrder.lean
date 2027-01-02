import Mathlib

/-!
# GC23: minimal derivative order for a finite-wavenumber minimum

A translation-invariant quadratic scalar theory on `ℝ^d` has Hamiltonian
`H = ½ ∫ π a(∂)π + 2 π b(∂)φ + φ c(∂)φ` with real polynomials `a, b, c`; its order is the largest
number of spatial derivatives.  `Positive` says that `H ≥ 0` mode by mode and `IsFrequency` is the
existence of a nonzero plane-wave solution `e^{i(q·x - ωt)}` of Hamilton's equations.

* `frequency_iff`: the frequencies at `q` are the solutions of `(ω + Im b)² = a c - (Re b)²`.
* `minimal_order`: if `ω²` is a function `W` of `q` (which holds for every isotropic or
  reflection-symmetric theory), the minimal order for which `W > 0` has its unique global minimum at
  some `|q| = k > 0` is four, attained by `ω² = (|q|² - 1)² + 1`.
* `minimal_order_branch`: if the two branches of frequencies may have different squares, which
  requires a parity-violating term `π b(∂)φ` of odd order, the minimal order for a single branch
  `ω(q)` is two, attained by a Galilean-tilted Klein–Gordon theory.
-/

open MvPolynomial Set
noncomputable section
namespace ReyesMath.GC23

/-- Quadratic scalar Hamiltonians with real constant-coefficient differential operators. -/
structure Theory (d : ℕ) where
  a : MvPolynomial (Fin d) ℝ
  b : MvPolynomial (Fin d) ℝ
  c : MvPolynomial (Fin d) ℝ

variable {d : ℕ}

/-- The symbol `p(iq)` of `p(∂)`. -/
def symbol (p : MvPolynomial (Fin d) ℝ) (q : Fin d → ℝ) : ℂ :=
  aeval (fun j => Complex.I * (q j : ℂ)) p

namespace Theory

/-- At most `n` spatial derivatives occur in the Hamiltonian. -/
def OrderLE (T : Theory d) (n : ℕ) : Prop :=
  T.a.totalDegree ≤ n ∧ T.b.totalDegree ≤ n ∧ T.c.totalDegree ≤ n

/-- The symmetric parts of `π a(∂)π` and `φ c(∂)φ`; skew parts are total derivatives. -/
def A (T : Theory d) (q : Fin d → ℝ) : ℝ := (symbol T.a q).re
def C (T : Theory d) (q : Fin d → ℝ) : ℝ := (symbol T.c q).re
def B (T : Theory d) (q : Fin d → ℝ) : ℂ := symbol T.b q

/-- The Hamiltonian of the Fourier mode `q` with amplitudes `φ, π`. -/
def modeEnergy (T : Theory d) (q : Fin d → ℝ) (φ π : ℂ) : ℝ :=
  T.A q * ‖π‖ ^ 2 + 2 * ((starRingEnd ℂ) π * T.B q * φ).re + T.C q * ‖φ‖ ^ 2

/-- Positive Hamiltonian. -/
def Positive (T : Theory d) : Prop := ∀ q φ π, 0 ≤ T.modeEnergy q φ π

/-- Hamilton's equations `φ_t = a π + b φ`, `π_t = -b* π - c φ` have a nonzero solution
proportional to `e^{i(q·x - ωt)}`. -/
def IsFrequency (T : Theory d) (q : Fin d → ℝ) (ω : ℝ) : Prop :=
  ∃ φ π : ℂ, (φ ≠ 0 ∨ π ≠ 0) ∧ -Complex.I * ω * φ = T.A q * π + T.B q * φ ∧
    -Complex.I * ω * π = -(starRingEnd ℂ) (T.B q) * π - T.C q * φ

theorem frequency_iff (T : Theory d) (q : Fin d → ℝ) (ω : ℝ) :
    T.IsFrequency q ω ↔ (ω + (T.B q).im) ^ 2 = T.A q * T.C q - (T.B q).re ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = T.A q := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = T.C q := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = T.B q := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = B.re := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = B.im := ⟨_, rfl⟩
  have hBe : B = (x : ℂ) + y * Complex.I := by rw [hx, hy]; exact (Complex.re_add_im B).symm
  have hBc : (starRingEnd ℂ) B = (x : ℂ) - y * Complex.I := by
    rw [hBe]
    simp [sub_eq_add_neg]
  have key : (((ω + y) ^ 2 : ℝ) : ℂ) = ((A * C - x ^ 2 : ℝ) : ℂ) ↔
      (-Complex.I * ω - B) * (-Complex.I * ω + (starRingEnd ℂ) B) + A * C = 0 := by
    rw [hBc, hBe]
    push_cast
    constructor
    · intro h
      linear_combination (-1 : ℂ) * h + (ω + y) ^ 2 * Complex.I_sq
    · intro h
      linear_combination (-1 : ℂ) * h + (ω + y) ^ 2 * Complex.I_sq
  rw [IsFrequency, ← hA, ← hB, ← hC, ← hx, ← hy, ← Complex.ofReal_inj, key]
  constructor
  · rintro ⟨φ, π, hne, h1, h2⟩
    have e1 : ((-Complex.I * ω - B) * (-Complex.I * ω + (starRingEnd ℂ) B) + A * C) * φ = 0 := by
      linear_combination (-Complex.I * ω + (starRingEnd ℂ) B) * h1 + A * h2
    have e2 : ((-Complex.I * ω - B) * (-Complex.I * ω + (starRingEnd ℂ) B) + A * C) * π = 0 := by
      linear_combination (-Complex.I * ω - B) * h2 - C * h1
    rcases hne with h | h
    · exact (mul_eq_zero.1 e1).resolve_right h
    · exact (mul_eq_zero.1 e2).resolve_right h
  · intro h
    by_cases hz : A = 0 ∧ -Complex.I * ω - B = 0
    · by_cases hw : -Complex.I * ω + (starRingEnd ℂ) B = 0
      · refine ⟨0, 1, Or.inr one_ne_zero, by rw [hz.1]; simp, by linear_combination hw⟩
      · refine ⟨-Complex.I * ω + (starRingEnd ℂ) B, -C, Or.inl hw, ?_, by ring⟩
        rw [hz.1, Complex.ofReal_zero]
        linear_combination (-Complex.I * ω + (starRingEnd ℂ) B) * hz.2
    · refine ⟨A, -Complex.I * ω - B, ?_, by ring, by linear_combination h⟩
      by_contra hcon
      push_neg at hcon
      exact hz ⟨Complex.ofReal_eq_zero.1 hcon.1, hcon.2⟩

theorem positive_det {T : Theory d} (h : T.Positive) (q : Fin d → ℝ) :
    0 ≤ T.A q ∧ 0 ≤ T.C q ∧ ‖T.B q‖ ^ 2 ≤ T.A q * T.C q := by
  have hA : 0 ≤ T.A q := by simpa [modeEnergy] using h q 0 1
  have hC : 0 ≤ T.C q := by simpa [modeEnergy] using h q 1 0
  refine ⟨hA, hC, ?_⟩
  have h1 : ∀ t : ℝ, 0 ≤ T.A q * ‖T.B q‖ ^ 2 * (t * t) + 2 * ‖T.B q‖ ^ 2 * t + T.C q := by
    intro t
    have h2 := h q 1 ((t : ℂ) * T.B q)
    have h3 : ((starRingEnd ℂ) ((t : ℂ) * T.B q) * T.B q * 1).re = t * ‖T.B q‖ ^ 2 := by
      rw [map_mul, Complex.conj_ofReal, mul_one, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [modeEnergy, h3, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_one] at h2
    linarith
  have h4 := discrim_le_zero h1
  rw [discrim] at h4
  by_cases hz : ‖T.B q‖ ^ 2 = 0
  · rw [hz]; positivity
  · have h5 : 0 < ‖T.B q‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
    have h6 : ‖T.B q‖ ^ 2 * (‖T.B q‖ ^ 2) ≤ ‖T.B q‖ ^ 2 * (T.A q * T.C q) := by linarith
    exact le_of_mul_le_mul_left h6 h5

end Theory

/-! ### Symbols of low order -/

/-- The value of the degree-`k` homogeneous part. -/
def comp (p : MvPolynomial (Fin d) ℝ) (k : ℕ) (q : Fin d → ℝ) : ℝ :=
  eval q (homogeneousComponent k p)

theorem aeval_homogeneous {R : Type*} [CommRing R] [Algebra ℝ R] {p : MvPolynomial (Fin d) ℝ} {k : ℕ}
    (hp : p.IsHomogeneous k) (c : R) (x : Fin d → R) :
    aeval (fun j => c * x j) p = c ^ k * aeval x p := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∑ i, m i = k := by
    have := hp (mem_support_iff.1 hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

theorem aeval_real (p : MvPolynomial (Fin d) ℝ) (q : Fin d → ℝ) : aeval q p = eval q p :=
  congrArg (fun φ : MvPolynomial (Fin d) ℝ →+* ℝ => φ p) (coe_aeval_eq_eval q)

theorem comp_smul (p : MvPolynomial (Fin d) ℝ) (k : ℕ) (t : ℝ) (q : Fin d → ℝ) :
    comp p k (t • q) = t ^ k * comp p k q := by
  have h := aeval_homogeneous (homogeneousComponent_isHomogeneous k p) t q
  rw [aeval_real, aeval_real] at h
  exact h

theorem symbol_eq {p : MvPolynomial (Fin d) ℝ} {n : ℕ} (hp : p.totalDegree ≤ n) (q : Fin d → ℝ) :
    symbol p q = ∑ k ∈ Finset.range (n + 1), Complex.I ^ k * (comp p k q : ℂ) := by
  have h1 : p = ∑ k ∈ Finset.range (n + 1), homogeneousComponent k p := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    exact homogeneousComponent_eq_zero _ _ (by simpa using hk)
  conv_lhs => rw [symbol, h1, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aeval_homogeneous (homogeneousComponent_isHomogeneous k p) Complex.I fun j => (q j : ℂ)]
  congr 1
  have h2 := aeval_algebraMap_apply (A := ℝ) ℂ q (homogeneousComponent k p)
  rw [aeval_real] at h2
  exact h2

/-- Symbols of order at most three: the even part is `p₀ - p₂(q)`. -/
theorem symbol_low {p : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ 3) (q : Fin d → ℝ) (t : ℝ) :
    (symbol p (t • q)).re = comp p 0 q + t ^ 2 * -comp p 2 q := by
  rw [symbol_eq hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, comp_smul]
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [h3, Complex.I_sq]
  have e : 0 + Complex.I ^ 0 * ((t ^ 0 * comp p 0 q : ℝ) : ℂ) +
      Complex.I ^ 1 * ((t ^ 1 * comp p 1 q : ℝ) : ℂ) + -1 * ((t ^ 2 * comp p 2 q : ℝ) : ℂ) +
      -Complex.I * ((t ^ 3 * comp p 3 q : ℝ) : ℂ) =
      ((comp p 0 q + t ^ 2 * -comp p 2 q : ℝ) : ℂ) +
        ((t * comp p 1 q - t ^ 3 * comp p 3 q : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, Complex.ofReal_re]

/-! ### The lower bound -/

theorem slope_nonneg {u v : ℝ} (h : ∀ s : ℝ, 0 ≤ s → 0 ≤ u + s * v) : 0 ≤ v := by
  by_contra hv
  push_neg at hv
  have h1 := h ((|u| + 1) / (-v)) (by
    have : 0 < -v := by linarith
    positivity)
  have h2 : (|u| + 1) / (-v) * v = -(|u| + 1) := by
    have : -v ≠ 0 := by linarith
    have h3 := div_mul_cancel₀ (|u| + 1) this
    linarith
  rw [h2] at h1
  linarith [le_abs_self u]

theorem leading_nonneg {u v w : ℝ} (h : ∀ s : ℝ, 0 ≤ s → 0 ≤ u + s * v + s ^ 2 * w) : 0 ≤ w := by
  by_contra hw
  push_neg at hw
  obtain ⟨r, hr⟩ : ∃ r, r = (|u| + |v|) / (-w) + 1 := ⟨_, rfl⟩
  have hw' : 0 < -w := by linarith
  have hr1 : 1 ≤ r := by
    have : 0 ≤ (|u| + |v|) / (-w) := by positivity
    linarith
  have h2 : r * (-w) = |u| + |v| + -w := by
    rw [hr, add_mul, div_mul_cancel₀ _ hw'.ne', one_mul]
  have h1 := h r (by linarith)
  have h3 : u ≤ r * |u| := by
    have := mul_le_mul_of_nonneg_right hr1 (abs_nonneg u)
    linarith [le_abs_self u]
  have h4 : r * v ≤ r * |v| := mul_le_mul_of_nonneg_left (le_abs_self v) (by linarith)
  have h5 : r ^ 2 * w = -(r * (|u| + |v| + -w)) := by rw [← h2]; ring
  have h6 : 0 < r * -w := by positivity
  linarith

/-- The determinant of an affine family of nonnegative `2 × 2` matrices is nondecreasing. -/
theorem det_mono {a₀ a₂ b₀ b₂ c₀ c₂ : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → 0 ≤ a₀ + s * a₂ ∧ 0 ≤ c₀ + s * c₂ ∧
      (b₀ + s * b₂) ^ 2 ≤ (a₀ + s * a₂) * (c₀ + s * c₂)) :
    a₀ * c₀ - b₀ ^ 2 ≤ (a₀ + a₂) * (c₀ + c₂) - (b₀ + b₂) ^ 2 := by
  have ha0 : 0 ≤ a₀ := by simpa using (h 0 le_rfl).1
  have hc0 : 0 ≤ c₀ := by simpa using (h 0 le_rfl).2.1
  have hd0 : b₀ ^ 2 ≤ a₀ * c₀ := by simpa using (h 0 le_rfl).2.2
  have ha2 : 0 ≤ a₂ := slope_nonneg fun s hs => (h s hs).1
  have hc2 : 0 ≤ c₂ := slope_nonneg fun s hs => (h s hs).2.1
  have hd2 : 0 ≤ a₂ * c₂ - b₂ ^ 2 := leading_nonneg (u := a₀ * c₀ - b₀ ^ 2)
    (v := a₀ * c₂ + a₂ * c₀ - 2 * b₀ * b₂) fun s hs => by nlinarith [(h s hs).2.2]
  have hm : 2 * b₀ * b₂ ≤ a₀ * c₂ + a₂ * c₀ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : b₀ ^ 2 * b₂ ^ 2 ≤ (a₀ * c₀) * (a₂ * c₂) :=
      mul_le_mul hd0 (by linarith) (by positivity) (by positivity)
    nlinarith [sq_nonneg (a₀ * c₂ - a₂ * c₀)]
  nlinarith

/-- `W` is the squared frequency as a function of the wave vector. -/
def Dispersion (T : Theory d) (W : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ q, 0 < W q ∧ ∀ ω, T.IsFrequency q ω ↔ ω ^ 2 = W q

theorem dispersion_eq {T : Theory d} {W : (Fin d → ℝ) → ℝ} (h : Dispersion T W) (q : Fin d → ℝ) :
    (T.B q).im = 0 ∧ W q = T.A q * T.C q - (T.B q).re ^ 2 := by
  obtain ⟨hW, hω⟩ := h q
  have hs : 0 < Real.sqrt (W q) := Real.sqrt_pos.2 hW
  have h1 := (T.frequency_iff q _).1 ((hω (Real.sqrt (W q))).2 (Real.sq_sqrt hW.le))
  have h2 := (T.frequency_iff q _).1 ((hω (-Real.sqrt (W q))).2 (by
    rw [neg_sq]; exact Real.sq_sqrt hW.le))
  have h3 : Real.sqrt (W q) * (T.B q).im = 0 := by linear_combination (h1 - h2) / 4
  have h4 := (mul_eq_zero.1 h3).resolve_left hs.ne'
  refine ⟨h4, ?_⟩
  rw [h4, add_zero, Real.sq_sqrt hW.le] at h1
  exact h1

/-- **Order at most three forces the minimum at `q = 0`.** -/
theorem min_at_zero {T : Theory d} (hT : T.OrderLE 3) (hpos : T.Positive) {W : (Fin d → ℝ) → ℝ}
    (hW : Dispersion T W) (q : Fin d → ℝ) : W 0 ≤ W q := by
  have h1 : ∀ t : ℝ, T.A (t • q) = comp T.a 0 q + t ^ 2 * -comp T.a 2 q := symbol_low hT.1 q
  have h2 : ∀ t : ℝ, (T.B (t • q)).re = comp T.b 0 q + t ^ 2 * -comp T.b 2 q := symbol_low hT.2.1 q
  have h3 : ∀ t : ℝ, T.C (t • q) = comp T.c 0 q + t ^ 2 * -comp T.c 2 q := symbol_low hT.2.2 q
  have hdet := det_mono (a₀ := comp T.a 0 q) (a₂ := -comp T.a 2 q) (b₀ := comp T.b 0 q)
    (b₂ := -comp T.b 2 q) (c₀ := comp T.c 0 q) (c₂ := -comp T.c 2 q) fun s hs => by
      obtain ⟨e1, e2, e3⟩ := Theory.positive_det hpos (Real.sqrt s • q)
      rw [h1, Real.sq_sqrt hs] at e1
      rw [h3, Real.sq_sqrt hs] at e2
      refine ⟨e1, e2, ?_⟩
      have e4 := h2 (Real.sqrt s)
      rw [Real.sq_sqrt hs] at e4
      rw [h1, h3, Real.sq_sqrt hs] at e3
      rw [← e4]
      refine le_trans ?_ e3
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [mul_self_nonneg (T.B (Real.sqrt s • q)).im]
  have z1 := h1 0
  have z2 := h2 0
  have z3 := h3 0
  have o1 := h1 1
  have o2 := h2 1
  have o3 := h3 1
  simp only [zero_smul, one_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    add_zero, one_pow, one_mul] at z1 z2 z3 o1 o2 o3
  rw [(dispersion_eq hW 0).2, (dispersion_eq hW q).2, z1, z2, z3, o1, o2, o3]
  exact hdet

/-! ### Examples and the two minimal orders -/

/-- `|q|²`. -/
def nsq (q : Fin d → ℝ) : ℝ := ∑ j, q j ^ 2

/-- The Laplacian as a polynomial in `∂`. -/
def lap (d : ℕ) : MvPolynomial (Fin d) ℝ := ∑ j, X j ^ 2

theorem symbol_lap (q : Fin d → ℝ) : symbol (lap d) q = ((-nsq q : ℝ) : ℂ) := by
  simp only [symbol, lap, nsq, map_sum, map_pow, aeval_X, mul_pow, Complex.I_sq]
  push_cast
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem totalDegree_lap : (lap d).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_pow _ _).trans (by simp)

/-- Positivity from the determinant when `a = 1`. -/
theorem positive_of_det {T : Theory d} (hA : ∀ q, T.A q = 1) (h : ∀ q, ‖T.B q‖ ^ 2 ≤ T.C q) :
    T.Positive := by
  intro q φ π
  have h1 : |((starRingEnd ℂ) π * T.B q * φ).re| ≤ ‖π‖ * ‖T.B q‖ * ‖φ‖ := by
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
  have h2 := neg_le_of_abs_le h1
  rw [Theory.modeEnergy, hA]
  nlinarith [sq_nonneg (‖π‖ - ‖T.B q‖ * ‖φ‖), mul_le_mul_of_nonneg_right (h q) (sq_nonneg ‖φ‖)]

/-- The theory `H = ½∫ π² + ((Δ + 1)φ)² + φ²`. -/
def swiftHohenberg (d : ℕ) : Theory d := ⟨1, 0, (lap d + 1) ^ 2 + 1⟩

theorem sh_facts (q : Fin d → ℝ) : (swiftHohenberg d).A q = 1 ∧ (swiftHohenberg d).B q = 0 ∧
    (swiftHohenberg d).C q = (nsq q - 1) ^ 2 + 1 := by
  refine ⟨by simp [Theory.A, swiftHohenberg, symbol], by simp [Theory.B, swiftHohenberg, symbol], ?_⟩
  have h : symbol ((lap d + 1) ^ 2 + 1) q = (((nsq q - 1) ^ 2 + 1 : ℝ) : ℂ) := by
    have h1 := symbol_lap q
    unfold symbol at h1 ⊢
    rw [map_add, map_pow, map_add, h1, map_one]
    push_cast
    ring
  show (symbol ((lap d + 1) ^ 2 + 1) q).re = _
  rw [h, Complex.ofReal_re]

/-- The admissible orders when `ω²` is a function of the wave vector with its unique global minimum
on a sphere `|q| = k > 0`. -/
def SingleValued (d n : ℕ) : Prop :=
  ∃ (T : Theory d) (W : (Fin d → ℝ) → ℝ), T.OrderLE n ∧ T.Positive ∧ Dispersion T W ∧
    ∃ k > 0, ∃ m, (∀ q, nsq q = k ^ 2 → W q = m) ∧ ∀ q, nsq q ≠ k ^ 2 → m < W q

/-- **GC23.** The minimal derivative order is four. -/
theorem minimal_order (hd : 0 < d) : IsLeast {n | SingleValued d n} 4 := by
  constructor
  · refine ⟨swiftHohenberg d, fun q => (nsq q - 1) ^ 2 + 1, ⟨by simp [swiftHohenberg],
      by simp [swiftHohenberg], ?_⟩, positive_of_det (fun q => (sh_facts q).1) fun q => ?_,
      fun q => ⟨by positivity, fun ω => ?_⟩, 1, one_pos, 1, fun q hq => ?_, fun q hq => ?_⟩
    · refine (totalDegree_add _ _).trans (max_le ((totalDegree_pow _ _).trans ?_) (by simp))
      have h1 : (lap d + 1 : MvPolynomial (Fin d) ℝ).totalDegree ≤ 2 :=
        (totalDegree_add _ _).trans (max_le totalDegree_lap (by simp))
      omega
    · rw [(sh_facts q).2.1, (sh_facts q).2.2]
      simp
      positivity
    · rw [Theory.frequency_iff, (sh_facts q).1, (sh_facts q).2.1, (sh_facts q).2.2]
      simp
    · simp only [hq]; norm_num
    · have h1 : nsq q - 1 ≠ 0 := fun h => hq (by linarith)
      have h2 : 0 < (nsq q - 1) ^ 2 := by positivity
      linarith
  · rintro n ⟨T, W, hT, hpos, hW, k, hk, m, h1, h2⟩
    by_contra hn
    have hn' : n ≤ 3 := by omega
    have hT3 : T.OrderLE 3 := ⟨hT.1.trans hn', hT.2.1.trans hn', hT.2.2.trans hn'⟩
    have h3 := min_at_zero hT3 hpos hW (Pi.single ⟨0, hd⟩ k)
    have h4 : nsq (Pi.single (⟨0, hd⟩ : Fin d) k) = k ^ 2 := by
      rw [nsq, Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    have h5 : nsq (0 : Fin d → ℝ) ≠ k ^ 2 := by
      simp only [nsq, Pi.zero_apply]
      simp
      exact (pow_pos hk 2).ne
    rw [h1 _ h4] at h3
    linarith [h2 0 h5]

/-- Order at most one: `ω²` does not depend on the wave vector. -/
theorem order_one {T : Theory d} (hT : T.OrderLE 1) (hpos : T.Positive) {q q' : Fin d → ℝ}
    {ω ω' : ℝ} (h : T.IsFrequency q ω) (h' : T.IsFrequency q' ω') : ω ^ 2 = ω' ^ 2 := by
  have hs : ∀ (p : MvPolynomial (Fin d) ℝ), p.totalDegree ≤ 1 → ∀ q,
      symbol p q = (comp p 0 q : ℂ) + Complex.I * comp p 1 q := fun p hp q => by
    rw [symbol_eq hp]
    simp [Finset.sum_range_succ]
  have h0 : ∀ (p : MvPolynomial (Fin d) ℝ) q, comp p 0 q = comp p 0 0 := fun p q => by
    have h1 := comp_smul p 0 0 q
    rw [zero_smul, pow_zero, one_mul] at h1
    exact h1.symm
  have hA : ∀ q, T.A q = comp T.a 0 0 := fun q => by
    rw [Theory.A, hs _ hT.1, ← h0 _ q]; simp
  have hC : ∀ q, T.C q = comp T.c 0 0 := fun q => by
    rw [Theory.C, hs _ hT.2.2, ← h0 _ q]; simp
  have hBre : ∀ q, (T.B q).re = comp T.b 0 0 := fun q => by
    rw [Theory.B, hs _ hT.2.1, ← h0 _ q]; simp
  have hBim : ∀ q, (T.B q).im = comp T.b 1 q := fun q => by
    rw [Theory.B, hs _ hT.2.1]; simp
  have hB0 : ∀ q, comp T.b 1 q = 0 := fun q => by
    by_contra hne
    have h1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ comp T.a 0 0 * comp T.c 0 0 + s * -(comp T.b 1 q) ^ 2 := by
      intro s hs'
      have h2 := (Theory.positive_det hpos (Real.sqrt s • q)).2.2
      rw [hA, hC, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hBim, comp_smul, pow_one] at h2
      have h3 : Real.sqrt s * comp T.b 1 q * (Real.sqrt s * comp T.b 1 q) =
          s * comp T.b 1 q ^ 2 := by
        rw [show Real.sqrt s * comp T.b 1 q * (Real.sqrt s * comp T.b 1 q) =
          (Real.sqrt s * Real.sqrt s) * comp T.b 1 q ^ 2 by ring, Real.mul_self_sqrt hs']
      rw [h3] at h2
      nlinarith [mul_self_nonneg (T.B (Real.sqrt s • q)).re]
    have h4 := slope_nonneg h1
    have h5 : 0 < comp T.b 1 q ^ 2 := by positivity
    linarith
  rw [Theory.frequency_iff, hBim, hB0, add_zero, hA, hC, hBre] at h h'
  rw [h, h']

/-- The theory `H = ½∫ π² + |∇φ|² + φ² + π ∂₀φ`, a Klein–Gordon field in a uniformly moving
frame. -/
def tilted (d : ℕ) : Theory (d + 1) := ⟨1, MvPolynomial.C (1 / 2) * X 0, 1 - lap (d + 1)⟩

theorem tilted_facts (q : Fin (d + 1) → ℝ) : (tilted d).A q = 1 ∧
    (tilted d).B q = ((q 0 / 2 : ℝ) : ℂ) * Complex.I ∧ (tilted d).C q = 1 + nsq q := by
  refine ⟨by simp [Theory.A, tilted, symbol], ?_, ?_⟩
  · simp only [Theory.B, tilted, symbol, map_mul, aeval_X, aeval_C]
    simp
    ring
  · have h : symbol (1 - lap (d + 1)) q = ((1 + nsq q : ℝ) : ℂ) := by
      have h1 := symbol_lap q
      unfold symbol at h1 ⊢
      rw [map_sub, h1, map_one]
      push_cast
      ring
    show (symbol (1 - lap (d + 1)) q).re = _
    rw [h, Complex.ofReal_re]

/-- The admissible orders when only one continuous branch `ω(q)` of frequencies is required to have
`ω² > 0` with a unique global minimum at a nonzero wave vector. -/
def Branch (d n : ℕ) : Prop :=
  ∃ (T : Theory d) (ω : (Fin d → ℝ) → ℝ), T.OrderLE n ∧ T.Positive ∧ Continuous ω ∧
    (∀ q, T.IsFrequency q (ω q) ∧ 0 < ω q ^ 2) ∧ ∃ q₀ ≠ 0, ∀ q, q ≠ q₀ → ω q₀ ^ 2 < ω q ^ 2

/-- **GC23 for single branches.** Without reflection symmetry the minimal order is two. -/
theorem minimal_order_branch : IsLeast {n | Branch (d + 1) n} 2 := by
  constructor
  · have hn : ∀ q : Fin (d + 1) → ℝ, q 0 ^ 2 ≤ nsq q := fun q =>
      Finset.single_le_sum (f := fun j => q j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ 0)
    have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    obtain ⟨r, hrdef⟩ : ∃ r, r = Real.sqrt 3 := ⟨_, rfl⟩
    rw [← hrdef] at hr hr0
    have hmin : ∀ q : Fin (d + 1) → ℝ, q ≠ Pi.single 0 (r / 3) →
        r / 2 < Real.sqrt (1 + nsq q) - q 0 / 2 := by
      intro q hq
      have h1 : 0 < (nsq q - q 0 ^ 2) + (r * q 0 / 2 - 1 / 2) ^ 2 := by
        rcases (hn q).lt_or_eq with h | h
        · have := sq_nonneg (r * q 0 / 2 - 1 / 2)
          linarith
        · have h2 : q 0 ≠ r / 3 := by
            intro h0
            refine hq (funext fun j => ?_)
            by_cases hj : j = 0
            · rw [hj, h0]; simp
            · rw [Pi.single_eq_of_ne hj]
              have h3 : q 0 ^ 2 + q j ^ 2 ≤ nsq q := by
                have := Finset.add_le_sum (f := fun j => q j ^ 2) (s := Finset.univ)
                  (fun j _ => sq_nonneg _) (Finset.mem_univ 0) (Finset.mem_univ j) (Ne.symm hj)
                exact this
              have h4 : q j ^ 2 ≤ 0 := by linarith
              exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))
          have h3 : r * q 0 / 2 - 1 / 2 ≠ 0 := fun h0 => h2 (by nlinarith)
          have h4 : 0 < (r * q 0 / 2 - 1 / 2) ^ 2 := by positivity
          linarith
      have h2 : (r / 2 + q 0 / 2) ^ 2 < 1 + nsq q := by nlinarith
      have h3 : r / 2 + q 0 / 2 < Real.sqrt (1 + nsq q) := Real.lt_sqrt_of_sq_lt h2
      linarith
    have hval : Real.sqrt (1 + nsq (Pi.single (0 : Fin (d + 1)) (r / 3))) -
        (Pi.single (0 : Fin (d + 1)) (r / 3) : Fin (d + 1) → ℝ) 0 / 2 = r / 2 := by
      have h1 : nsq (Pi.single (0 : Fin (d + 1)) (r / 3)) = 1 / 3 := by
        rw [nsq, Finset.sum_eq_single 0]
        · rw [Pi.single_eq_same]; nlinarith
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · simp
      have h2 : Real.sqrt (1 + 1 / 3) = 2 * r / 3 := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
        nlinarith
      rw [h1, h2, Pi.single_eq_same]
      ring
    have hlow : ∀ q : Fin (d + 1) → ℝ, r / 2 ≤ Real.sqrt (1 + nsq q) - q 0 / 2 := fun q => by
      by_cases h : q = Pi.single 0 (r / 3)
      · rw [h, hval]
      · exact (hmin q h).le
    refine ⟨tilted d, fun q => Real.sqrt (1 + nsq q) - q 0 / 2, ⟨by simp [tilted], ?_, ?_⟩,
      positive_of_det (fun q => (tilted_facts q).1) fun q => ?_, ?_, fun q => ⟨?_, ?_⟩,
      Pi.single 0 (r / 3), ?_, fun q hq => ?_⟩
    · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_sub _ _).trans (max_le (by simp) totalDegree_lap)
    · rw [(tilted_facts q).2.1, (tilted_facts q).2.2, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [hn q, sq_nonneg (q 0)]
    · unfold nsq
      fun_prop
    · have h1 : 0 ≤ 1 + nsq q := by nlinarith [hn q, sq_nonneg (q 0)]
      rw [Theory.frequency_iff, (tilted_facts q).1, (tilted_facts q).2.1, (tilted_facts q).2.2]
      have h2 : (((q 0 / 2 : ℝ) : ℂ) * Complex.I).im = q 0 / 2 := by
        rw [Complex.mul_I_im, Complex.ofReal_re]
      have h3 : (((q 0 / 2 : ℝ) : ℂ) * Complex.I).re = 0 := by
        rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [h2, h3, sub_add_cancel, Real.sq_sqrt h1]
      ring
    · have := hlow q
      have h1 : 0 < Real.sqrt (1 + nsq q) - q 0 / 2 := by linarith
      positivity
    · intro h
      have := congrFun h 0
      rw [Pi.single_eq_same, Pi.zero_apply] at this
      linarith
    · simp only
      rw [hval]
      exact pow_lt_pow_left₀ (hmin q hq) (by positivity) two_ne_zero
  · rintro n ⟨T, ω, hT, hpos, _, hω, q₀, hq₀, h⟩
    by_contra hn
    have hn' : n ≤ 1 := by
      have : n < 2 := not_le.1 hn
      omega
    have hT1 : T.OrderLE 1 := ⟨hT.1.trans hn', hT.2.1.trans hn', hT.2.2.trans hn'⟩
    have h1 := order_one hT1 hpos (hω 0).1 (hω q₀).1
    exact absurd h1 (h 0 (Ne.symm hq₀)).ne'

end ReyesMath.GC23
