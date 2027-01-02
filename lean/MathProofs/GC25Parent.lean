import MathProofs.GC25Vacuum

/-!
# GC25: a Lorentz-invariant parent of every stable quartic dispersion relation

Three scalar fields `θ, φ, χ` with the Lorentz-invariant first-derivative Lagrangian `parent`.  The
stationary solution `θ = t` breaks boosts spontaneously.  The quadratic Lagrangian of the
fluctuations around it (`parent_expansion`) has kernel `kern`, whose modes are
`ω² = |q|²` and `ω² = m² + c|q|² + s²|q|⁴` exactly and at all wave numbers (`parent_modes`), and its
Hamiltonian, after solving the constraint for the auxiliary field `χ`, is the sum of two
nonnegative terms when the dispersion relation is nonnegative (`parent_energy`).

`unstable_of_negative` shows that nonnegativity is necessary: if `f(q₀) < 0` at one wave number, any
polynomial characteristic equation containing the branch `ω² = f(q)` on an infinite set of wave
numbers has an exponentially growing mode at `q₀`.
-/

open Set
noncomputable section
namespace ReyesMath.GC25

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The Minkowski product. -/
def mink (p q : Mom d) : ℝ := p.1 * q.1 - inner ℝ p.2 q.2

/-- The parent Lagrangian as a function of `φ, χ` and the gradients `∂θ, ∂φ, ∂χ`. -/
def parent (msq c s : ℝ) (φ χ : ℝ) (dθ dφ dχ : Mom d) : ℝ :=
  1 / 2 * mink dθ dθ + 1 / 2 * mink dθ dφ ^ 2 -
    c / 2 * (mink dθ dφ ^ 2 - mink dθ dθ * mink dφ dφ) +
    s * (mink dθ dφ * mink dθ dχ - mink dθ dθ * mink dφ dχ) + 1 / 2 * χ ^ 2 - msq / 2 * φ ^ 2

/-- Lorentz invariance, including reflections. -/
theorem parent_lorentz (msq c s φ χ : ℝ) {Λ : Mom d → Mom d}
    (hΛ : ∀ p q, mink (Λ p) (Λ q) = mink p q) (dθ dφ dχ : Mom d) :
    parent msq c s φ χ (Λ dθ) (Λ dφ) (Λ dχ) = parent msq c s φ χ dθ dφ dχ := by
  simp only [parent, hΛ]

/-- The quadratic Lagrangian of fluctuations. -/
def quad (msq c s : ℝ) (φ χ : ℝ) (dϑ dφ dχ : Mom d) : ℝ :=
  1 / 2 * (dϑ.1 ^ 2 - ‖dϑ.2‖ ^ 2) + 1 / 2 * dφ.1 ^ 2 - c / 2 * ‖dφ.2‖ ^ 2 +
    s * inner ℝ dφ.2 dχ.2 + 1 / 2 * χ ^ 2 - msq / 2 * φ ^ 2

/-- Expansion around the solution `θ = t`, `φ = χ = 0`.  The linear term is a total derivative. -/
theorem parent_expansion (msq c s φ χ : ℝ) (dϑ dφ dχ : Mom d) :
    ∃ r₃ r₄ : ℝ, ∀ ε : ℝ,
      parent msq c s (ε * φ) (ε * χ) ((1, 0) + ε • dϑ) (ε • dφ) (ε • dχ) =
        1 / 2 + ε * dϑ.1 + ε ^ 2 * quad msq c s φ χ dϑ dφ dχ + ε ^ 3 * r₃ + ε ^ 4 * r₄ := by
  have e1 : ∀ (ε : ℝ) (p : Mom d), mink ((1, 0) + ε • dϑ) (ε • p) = ε * p.1 + ε ^ 2 * mink dϑ p := by
    intro ε p
    simp only [mink, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      inner_add_left, inner_zero_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have e2 : ∀ ε : ℝ, mink ((1, 0) + ε • dϑ) ((1, 0) + ε • dϑ) =
      1 + 2 * ε * dϑ.1 + ε ^ 2 * mink dϑ dϑ := by
    intro ε
    simp only [mink, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      inner_add_left, inner_add_right, inner_zero_left, inner_zero_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    ring
  have e3 : ∀ (ε : ℝ) (p q : Mom d), mink (ε • p) (ε • q) = ε ^ 2 * mink p q := by
    intro ε p q
    simp only [mink, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    ring
  have q1 : ‖dϑ.2‖ ^ 2 = dϑ.1 * dϑ.1 - mink dϑ dϑ := by
    rw [mink, real_inner_self_eq_norm_sq]; ring
  have q2 : ‖dφ.2‖ ^ 2 = dφ.1 * dφ.1 - mink dφ dφ := by
    rw [mink, real_inner_self_eq_norm_sq]; ring
  have q3 : inner ℝ dφ.2 dχ.2 = dφ.1 * dχ.1 - mink dφ dχ := by
    rw [mink]; ring
  refine ⟨(1 - c) * dφ.1 * mink dϑ dφ + c * dϑ.1 * mink dφ dφ +
      s * (dφ.1 * mink dϑ dχ + dχ.1 * mink dϑ dφ - 2 * dϑ.1 * mink dφ dχ),
    (1 - c) / 2 * mink dϑ dφ ^ 2 + c / 2 * mink dϑ dϑ * mink dφ dφ +
      s * (mink dϑ dφ * mink dϑ dχ - mink dϑ dϑ * mink dφ dχ), fun ε => ?_⟩
  rw [parent, quad, e1, e1, e2, e3, e3, q1, q2, q3]
  ring

/-- The kernel of the fluctuation Lagrangian at the momentum `(ω, q)`. -/
def kern (msq c s : ℝ) (p : Mom d) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ), 0, 0;
    0, ((p.1 ^ 2 - c * ‖p.2‖ ^ 2 - msq : ℝ) : ℂ), ((s * ‖p.2‖ ^ 2 : ℝ) : ℂ);
    0, ((s * ‖p.2‖ ^ 2 : ℝ) : ℂ), 1]

/-- The gradient of `Re (v e^{i(q·x - ωt)})` at a point where the exponential equals `z`. -/
def waveGrad (p : Mom d) (v z : ℂ) : Mom d :=
  (-p.1 * (Complex.I * v * z).re, (Complex.I * v * z).re • p.2)

/-- `kern` is the kernel of `quad`: the Lagrangian of the real plane wave with amplitudes `v`,
summed over two phases in quadrature, is `½ v* K v`. -/
theorem quad_wave (msq c s : ℝ) (p : Mom d) (v : Fin 3 → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    quad msq c s (v 1 * z).re (v 2 * z).re (waveGrad p (v 0) z) (waveGrad p (v 1) z)
        (waveGrad p (v 2) z) +
      quad msq c s (v 1 * (Complex.I * z)).re (v 2 * (Complex.I * z)).re
        (waveGrad p (v 0) (Complex.I * z)) (waveGrad p (v 1) (Complex.I * z))
        (waveGrad p (v 2) (Complex.I * z)) =
      1 / 2 * (star v ⬝ᵥ (kern msq c s p).mulVec v).re := by
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at h
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = ‖p.2‖ ^ 2 := ⟨_, rfl⟩
  have hn : ∀ t : ℝ, ‖t • p.2‖ ^ 2 = t ^ 2 * r := fun t => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hr]
  have hi : ∀ t t' : ℝ, inner ℝ (t • p.2) (t' • p.2) = t * t' * r := fun t t' => by
    rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, ← hr]
    simp
    ring
  simp only [quad, waveGrad, hn, hi, kern, ← hr]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val, Pi.star_apply, Complex.star_def,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im]
  linear_combination (1 / 2 * (p.1 ^ 2 - r) * ((v 0).re ^ 2 + (v 0).im ^ 2) +
    1 / 2 * (p.1 ^ 2 - c * r - msq) * ((v 1).re ^ 2 + (v 1).im ^ 2) +
    s * r * ((v 1).re * (v 2).re + (v 1).im * (v 2).im) +
    1 / 2 * ((v 2).re ^ 2 + (v 2).im ^ 2)) * hz2

theorem det_kern (msq c s : ℝ) (p : Mom d) : (kern msq c s p).det =
    (((p.1 ^ 2 - ‖p.2‖ ^ 2) * (p.1 ^ 2 - (msq + c * ‖p.2‖ ^ 2 + s ^ 2 * ‖p.2‖ ^ 4)) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_three]
  simp only [kern, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
    Matrix.cons_val]
  push_cast
  ring

/-- **The modes of the parent theory around `θ = t`.** -/
theorem parent_modes (msq c s : ℝ) (p : Mom d) : PhysicalMode (kern msq c s) p ↔
    p.1 ^ 2 = ‖p.2‖ ^ 2 ∨ p.1 ^ 2 = msq + c * ‖p.2‖ ^ 2 + s ^ 2 * ‖p.2‖ ^ 4 := by
  have hfull : ∀ p : Mom d, (kern msq c s p).det ≠ 0 → (kern msq c s p).rank = 3 := fun p h => by
    have := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
    simpa using this
  have hle : ∀ p : Mom d, (kern msq c s p).rank ≤ 3 := fun p => by
    simpa using Matrix.rank_le_card_width (kern msq c s p)
  have hdet : (kern msq c s p).det = 0 ↔
      p.1 ^ 2 = ‖p.2‖ ^ 2 ∨ p.1 ^ 2 = msq + c * ‖p.2‖ ^ 2 + s ^ 2 * ‖p.2‖ ^ 4 := by
    rw [det_kern, Complex.ofReal_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rw [← hdet]
  constructor
  · rintro ⟨p', h⟩
    by_contra hne
    have h1 := hfull p hne
    have h2 := hle p'
    omega
  · intro h0
    obtain ⟨p', hp'⟩ : ∃ p' : Mom d, (kern msq c s p').det ≠ 0 := by
      refine ⟨(|msq| + 1, 0), ?_⟩
      rw [det_kern, Complex.ofReal_ne_zero]
      have h1 := abs_nonneg msq
      have h2 := le_abs_self msq
      have h3 : 0 < (|msq| + 1) ^ 2 - msq := by nlinarith
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, sub_zero]
      positivity
    refine ⟨p', ?_⟩
    rw [hfull p' hp']
    refine lt_of_le_of_ne (hle p) fun h3 => ?_
    have h4 : IsUnit (kern msq c s p) := by
      have hli := Matrix.rank_eq_finrank_span_cols (kern msq c s p)
      rw [h3] at hli
      have h5 : LinearIndependent ℂ (kern msq c s p).col := by
        rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← hli]
        simp
      exact Matrix.linearIndependent_cols_iff_isUnit.1 h5
    exact (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 h4)) h0

/-- The canonical Hamiltonian of the fluctuations in the Fourier mode `q`, with `r = |q|²`; `χ` has
no conjugate momentum. -/
def modeH (msq c s r : ℝ) (πϑ ϑ π φ χ : ℝ) : ℝ :=
  1 / 2 * πϑ ^ 2 + r / 2 * ϑ ^ 2 + 1 / 2 * π ^ 2 + (c * r + msq) / 2 * φ ^ 2 - s * r * φ * χ -
    1 / 2 * χ ^ 2

/-- **Positive energy.** The constraint `∂H/∂χ = 0` has the unique solution `χ = -s|q|²φ`, and on it
the Hamiltonian is `½π_ϑ² + ½|q|²ϑ² + ½π² + ½ f(q) φ²`, which is nonnegative if `f(q) ≥ 0`. -/
theorem parent_energy (msq c s : ℝ) {r : ℝ} (hr : 0 ≤ r) (πϑ ϑ π φ χ : ℝ)
    (hf : 0 ≤ msq + c * r + s ^ 2 * r ^ 2) :
    (deriv (fun χ => modeH msq c s r πϑ ϑ π φ χ) χ = 0 ↔ χ = -s * r * φ) ∧
      modeH msq c s r πϑ ϑ π φ (-s * r * φ) =
        1 / 2 * πϑ ^ 2 + r / 2 * ϑ ^ 2 + 1 / 2 * π ^ 2 +
          (msq + c * r + s ^ 2 * r ^ 2) / 2 * φ ^ 2 ∧
      0 ≤ modeH msq c s r πϑ ϑ π φ (-s * r * φ) := by
  have h2 : modeH msq c s r πϑ ϑ π φ (-s * r * φ) =
      1 / 2 * πϑ ^ 2 + r / 2 * ϑ ^ 2 + 1 / 2 * π ^ 2 +
        (msq + c * r + s ^ 2 * r ^ 2) / 2 * φ ^ 2 := by
    rw [modeH]; ring
  refine ⟨?_, h2, by rw [h2]; positivity⟩
  have h1 : HasDerivAt (fun χ => modeH msq c s r πϑ ϑ π φ χ) (-(s * r * φ) - χ) χ := by
    have h := (((hasDerivAt_id χ).const_mul (s * r * φ)).const_sub
      (1 / 2 * πϑ ^ 2 + r / 2 * ϑ ^ 2 + 1 / 2 * π ^ 2 + (c * r + msq) / 2 * φ ^ 2)).sub
        (((hasDerivAt_id χ).pow 2).const_mul (1 / 2 : ℝ))
    refine (h.congr_deriv ?_)
    simp
  rw [h1.deriv]
  constructor <;> intro h <;> linarith

/-! ### Necessity of a nonnegative dispersion relation -/

open Polynomial in
/-- **Exponentially growing modes.** Let `D(ω, q)` be a real polynomial, for instance the
characteristic determinant of a finite local linear theory, that vanishes at `(√f(q), q)` for
infinitely many `q` with `f(q) ≥ 0`.  If `f(q₀) < 0`, then `D` has the root
`ω = i√(-f(q₀))` at `q₀`. -/
theorem unstable_of_negative (D : Polynomial (Polynomial ℝ)) (f : Polynomial ℝ) {Q : Set ℝ}
    (hQ : Q.Infinite) (h : ∀ q ∈ Q, 0 ≤ f.eval q ∧ (D.map (evalRingHom q)).eval (√(f.eval q)) = 0)
    {q₀ : ℝ} (h0 : f.eval q₀ < 0) :
    (D.map ((algebraMap ℝ ℂ).comp (evalRingHom q₀))).eval (Complex.I * √(-f.eval q₀)) = 0 := by
  have hm : (X ^ 2 - C f : Polynomial (Polynomial ℝ)).Monic := monic_X_pow_sub_C f two_ne_zero
  obtain ⟨R, hR⟩ : ∃ R, R = D %ₘ (X ^ 2 - C f) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = D /ₘ (X ^ 2 - C f) := ⟨_, rfl⟩
  have hdiv : D = R + (X ^ 2 - C f) * S := by rw [hR, hS]; exact (modByMonic_add_div D hm).symm
  have hdeg : R.degree ≤ 1 := by
    have h1 : R.degree < (X ^ 2 - C f : Polynomial (Polynomial ℝ)).degree := by
      rw [hR]; exact degree_modByMonic_lt D hm
    rw [degree_X_pow_sub_C two_pos] at h1
    exact Order.lt_succ_iff.1 h1
  obtain ⟨a, b, hRab⟩ : ∃ a b : Polynomial ℝ, R = C b * X + C a :=
    ⟨_, _, eq_X_add_C_of_degree_le_one hdeg⟩
  -- `a² = f b²`
  have hsq : a ^ 2 = f * b ^ 2 := by
    refine eq_of_infinite_eval_eq _ _ (hQ.mono fun q hq => ?_)
    obtain ⟨hf, hz⟩ := h q hq
    rw [hdiv, hRab] at hz
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      map_X, map_C, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, coe_evalRingHom,
      Real.sq_sqrt hf, sub_self, zero_mul, add_zero] at hz
    simp only [mem_setOf_eq, eval_pow, eval_mul]
    have h2 : a.eval q = -(b.eval q * √(f.eval q)) := by linarith
    rw [h2, neg_sq, mul_pow, Real.sq_sqrt hf]
    ring
  have hev : ∀ᶠ q in nhds q₀, f.eval q < 0 := f.continuous.continuousAt.eventually_lt_const h0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hinf : (Metric.ball q₀ ε).Infinite := by
    rw [Real.ball_eq_Ioo]; exact Ioo_infinite (by linarith)
  have hab : ∀ q ∈ Metric.ball q₀ ε, a.eval q = 0 ∧ b.eval q = 0 := by
    intro q hq
    have h1 := congrArg (Polynomial.eval q) hsq
    simp only [eval_pow, eval_mul] at h1
    have h2 := hball q hq
    have h3 : b.eval q = 0 := by
      by_contra hne
      have h4 : 0 < b.eval q ^ 2 := by positivity
      nlinarith [sq_nonneg (a.eval q)]
    rw [h3] at h1
    exact ⟨by simpa using h1, h3⟩
  have ha : a = 0 := eq_zero_of_infinite_isRoot a (hinf.mono fun q hq => (hab q hq).1)
  have hb : b = 0 := eq_zero_of_infinite_isRoot b (hinf.mono fun q hq => (hab q hq).2)
  have h5 : (Complex.I * (√(-f.eval q₀) : ℂ)) ^ 2 = ((f.eval q₀ : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  rw [hdiv, hRab, ha, hb]
  simp only [map_zero, zero_mul, zero_add, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_pow, map_X, map_C, eval_mul, eval_sub, eval_pow, eval_X, eval_C,
    RingHom.comp_apply, coe_evalRingHom, h5]
  simp

/-- **GC25.** Let `f(q) = m² + c q² + λ q⁴` with `λ ≠ 0`.

1. Around a Lorentz-invariant state no finite local theory has modes `ω² = f(q)` on an infinite set
   of wave numbers, in particular on an interval.
2. If `f ≥ 0`, the Lorentz-invariant Lagrangian `parent` with `s = √λ` has, around its solution
   `θ = t`, exactly the modes `ω² = f(|q|)` and `ω² = |q|²`, with nonnegative energy. -/
theorem gc25 {msq c lam : ℝ} (hlam : lam ≠ 0) :
    (∀ (d n : ℕ) (K : Mom d → Matrix (Fin n) (Fin n) ℂ), (∀ i j, PolyFun fun p => K p i j) →
      Covariant K → ∀ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 → ∀ Q : Set ℝ, Q.Infinite →
        ¬ ∀ q ∈ Q, ∃ ω : ℝ, ω ^ 2 = msq + c * q ^ 2 + lam * q ^ 4 ∧ PhysicalMode K (ω, q • e)) ∧
    ((∀ q : ℝ, 0 ≤ msq + c * q ^ 2 + lam * q ^ 4) → ∀ d : ℕ,
      (∀ p : Mom d, PhysicalMode (kern msq c √lam) p ↔
        p.1 ^ 2 = ‖p.2‖ ^ 2 ∨ p.1 ^ 2 = msq + c * ‖p.2‖ ^ 2 + lam * ‖p.2‖ ^ 4) ∧
      ∀ (q : EuclideanSpace ℝ (Fin d)) (πϑ ϑ π φ : ℝ),
        0 ≤ modeH msq c √lam (‖q‖ ^ 2) πϑ ϑ π φ (-√lam * ‖q‖ ^ 2 * φ)) := by
  refine ⟨fun d n K hK hcov e he Q hQ h => hlam (no_quartic hK hcov he hQ h).1, fun hf d => ?_⟩
  have hl : 0 ≤ lam := by
    by_contra hneg
    push_neg at hneg
    have h1 := hf (√((|msq| + |c| + 1) / (-lam) + 1))
    have hpos : 0 ≤ (|msq| + |c| + 1) / (-lam) := by
      have : 0 < -lam := by linarith
      positivity
    obtain ⟨r, hr⟩ : ∃ r, r = (|msq| + |c| + 1) / (-lam) + 1 := ⟨_, rfl⟩
    have hr1 : 1 ≤ r := by linarith
    have h4 : √r ^ 4 = r ^ 2 := by
      rw [show √r ^ 4 = (√r ^ 2) ^ 2 by ring, Real.sq_sqrt (by linarith)]
    rw [← hr, h4, Real.sq_sqrt (by linarith)] at h1
    have h5 : lam * r = -(|msq| + |c| + 1) + lam := by
      rw [hr, mul_add, mul_one]
      congr 1
      field_simp
    have h6 : lam * r ^ 2 = r * (-(|msq| + |c| + 1) + lam) := by rw [← h5]; ring
    rw [h6] at h1
    have h7 : msq ≤ r * |msq| := (le_abs_self msq).trans (le_mul_of_one_le_left (abs_nonneg _) hr1)
    have h8 : r * c ≤ r * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) (by linarith)
    have h9 : 0 < r * -lam := mul_pos (by linarith) (by linarith)
    have h10 : r * (-(|msq| + |c| + 1) + lam) = -(r * |msq|) - r * |c| - r - r * -lam := by ring
    rw [h10] at h1
    linarith
  have hs : √lam ^ 2 = lam := Real.sq_sqrt hl
  refine ⟨fun p => by rw [parent_modes, hs], fun q πϑ ϑ π φ => ?_⟩
  refine (parent_energy msq c √lam (sq_nonneg ‖q‖) πϑ ϑ π φ 0 ?_).2.2
  have := hf ‖q‖
  rw [hs]
  linarith [show lam * (‖q‖ ^ 2) ^ 2 = lam * ‖q‖ ^ 4 by ring]

end ReyesMath.GC25
