import MathProofs.MRDP
import MathProofs.GC41Stability
import Mathlib.Computability.Halting
import Mathlib.NumberTheory.SumFourSquares

/-!
# GC41: orbital stability of semilinear polynomial equations on `𝕋^d` is undecidable

A halting problem is turned into a Diophantine equation `P(c, t) = 0`, `t ∈ ℕ^m`, with `P` fixed.  On the torus of
dimension `d ≥ 4m` the equation

`∂_t u = u/2 - P(c, -Δ₁, …, -Δ_m)² u - |u|²u`

(`Δ_i` is the Laplacian in the `i`-th block of four variables; further variables do not occur) has the stationary solution `0`.  The symbol of the
linear part is `1/2 - P(c, |n₁|², …, |n_m|²)²`.  By Lagrange's four-square theorem it takes the value `1/2` if the
Diophantine equation is solvable, and it is at most `-1/2` otherwise.  So `0` is stable in `H^s` exactly when the
`c`-th program does not halt.
-/

open Filter Topology Complex Set
noncomputable section
namespace ReyesMath.GC41

/-! ### The family of equations -/

/-- Code of the term `z c^k ∂^{2e}`, for an integer `z`. -/
def termCode (z : ℤ) (k : ℕ) (e : List ℕ) (c : ℕ) : RatCode × List ℕ := (((z.toNat * c ^ k, (-z).toNat * c ^ k), 0), e)

theorem val_termCode (z : ℤ) (k : ℕ) (e : List ℕ) (c : ℕ) :
    ((RatCode.val (termCode z k e c).1 : ℚ) : ℂ) = (z : ℂ) * (c : ℂ) ^ k := by
  have h : ((z.toNat : ℤ) : ℚ) - (((-z).toNat : ℤ) : ℚ) = z := by exact_mod_cast Int.toNat_sub_toNat_neg z
  simp only [termCode, RatCode.val]
  push_cast
  push_cast at h
  have h' : ((z.toNat : ℂ)) - ((-z).toNat : ℂ) = z := by exact_mod_cast h
  rw [← h']; ring

variable {m d : ℕ} (hd : m * 4 ≤ d)

/-- The `i`-th block of four variables. -/
def idx (i : Fin m) (j : Fin 4) : Fin d := Fin.castLE hd (finProdFinEquiv (i, j))

/-- `-P(c, -(Y_{i1} + Y_{i2} + Y_{i3} + Y_{i4}))²`, where `Y` stands for the squares of the derivatives. -/
def Qpoly (P : MvPolynomial (Option (Fin m)) ℤ) : MvPolynomial (Option (Fin d)) ℤ :=
  -(MvPolynomial.bind₁ (fun o : Option (Fin m) => o.elim (MvPolynomial.X none)
    fun i => -∑ j, MvPolynomial.X (some (idx hd i j))) P) ^ 2

/-- The linear part. -/
def linPart (P : MvPolynomial (Option (Fin m)) ℤ) (c : ℕ) : List (RatCode × List ℕ) :=
  (((1, 0), 1), []) :: (Qpoly hd P).support.toList.map fun e =>
    termCode ((Qpoly hd P).coeff e) (e none) (List.ofFn fun l : Fin d => 2 * e (some l)) c

/-- The equation with parameter `c`. -/
def eqn (P : MvPolynomial (Option (Fin m)) ℤ) (c : ℕ) : PDE := (linPart hd P c, cubicTerm)

/-- `|n_i|²`, the sum of the squares of the `i`-th block. -/
def blk (n : Fin d → ℤ) (i : Fin m) : ℤ := ∑ j, n (idx hd i j) ^ 2

theorem eval_Qpoly (P : MvPolynomial (Option (Fin m)) ℤ) (c : ℕ) (n : Fin d → ℤ) :
    (Qpoly hd P).eval (fun o => o.elim (c : ℤ) fun l => -(n l) ^ 2) =
      -(P.eval fun o => o.elim (c : ℤ) fun i => blk hd n i) ^ 2 := by
  rw [Qpoly, map_neg, map_pow]
  congr 2
  have h := MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℤ) (fun o : Option (Fin d) => o.elim (c : ℤ) fun l => -(n l) ^ 2)
    (fun o : Option (Fin m) => o.elim (MvPolynomial.X none) fun i => -∑ j, MvPolynomial.X (some (idx hd i j))) P
  refine h.trans ?_
  show MvPolynomial.eval _ P = MvPolynomial.eval _ P
  congr 2
  funext o
  rcases o with _ | i
  · show MvPolynomial.eval _ (MvPolynomial.X none) = _
    simp
  · show MvPolynomial.eval _ (-∑ j, MvPolynomial.X (some (idx hd i j))) = _
    simp [blk]

theorem symb_eqn (P : MvPolynomial (Option (Fin m)) ℤ) (c : ℕ) (n : Fin d → ℤ) :
    symb (eqn hd P c) n = ((1 / 2 - ((P.eval fun o => o.elim (c : ℤ) fun i => blk hd n i : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) := by
  have h1 : symb (eqn hd P c) n = 1 / 2 + (((Qpoly hd P).eval (fun o => o.elim (c : ℤ) fun l => -(n l) ^ 2) : ℤ) : ℂ) := by
    rw [symb, eqn, linPart, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    · have : ((RatCode.val ((1, 0), 1) : ℚ) : ℂ) = 1 / 2 := by rw [RatCode.val]; norm_num
      simp [this]
    · rw [Finset.sum_map_toList, MvPolynomial.eval_eq', Int.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Function.comp_apply]
      rw [val_termCode, Fintype.prod_option, Int.cast_mul, Int.cast_mul, mul_assoc]
      congr 2
      · simp
      · rw [Int.cast_prod]
        refine Finset.prod_congr rfl fun l _ => ?_
        have h2 : (termCode ((Qpoly hd P).coeff e) (e none) (List.ofFn fun l : Fin d => 2 * e (some l)) c).2.getD l 0 =
            2 * e (some l) := by
          show (List.ofFn fun l : Fin d => 2 * e (some l)).getD l 0 = _
          rw [List.getD_eq_getElem _ _ (by simp)]; simp
        rw [h2, pow_mul, mul_pow, Complex.I_sq]
        simp
  rw [h1, eval_Qpoly]; push_cast; ring

/-! ### Computability of the family -/

theorem primrec_pow (k : ℕ) : Primrec fun c : ℕ => c ^ k := by
  induction k with
  | zero => simpa using Primrec.const 1
  | succ k ih => exact (Primrec.nat_mul.comp ih Primrec.id).of_eq fun c => (pow_succ c k).symm

theorem primrec_termCode (z : ℤ) (k : ℕ) (e : List ℕ) : Primrec (termCode z k e) :=
  (((Primrec.nat_mul.comp (Primrec.const _) (primrec_pow k)).pair
    (Primrec.nat_mul.comp (Primrec.const _) (primrec_pow k))).pair (Primrec.const 0)).pair (Primrec.const e)

theorem primrec_map {ι : Type*} {α : Type*} [Primcodable α] (f : ι → ℕ → α) (hf : ∀ i, Primrec (f i)) (l : List ι) :
    Primrec fun c => l.map fun i => f i c := by
  induction l with
  | nil => exact Primrec.const []
  | cons i l ih => exact Primrec.list_cons.comp (hf i) ih

theorem primrec_eqn (P : MvPolynomial (Option (Fin m)) ℤ) : Primrec (eqn hd P) :=
  (Primrec.list_cons.comp (Primrec.const _) (primrec_map _ (fun e => primrec_termCode _ _ _) _)).pair
    (Primrec.const cubicTerm)

/-! ### The dichotomy -/

theorem exists_blk (t : Fin m → ℕ) : ∃ n : Fin d → ℤ, ∀ i, blk hd n i = t i := by
  choose a b c e h using fun i => Nat.sum_four_squares (t i)
  refine ⟨fun l => if hl : (l : ℕ) < m * 4 then
    ![(a (finProdFinEquiv.symm ⟨l, hl⟩).1 : ℤ), b (finProdFinEquiv.symm ⟨l, hl⟩).1, c (finProdFinEquiv.symm ⟨l, hl⟩).1,
      e (finProdFinEquiv.symm ⟨l, hl⟩).1] (finProdFinEquiv.symm ⟨l, hl⟩).2 else 0, fun i => ?_⟩
  have key : ∀ j, (⟨((idx hd i j : Fin d) : ℕ), (finProdFinEquiv (i, j)).2⟩ : Fin (m * 4)) = finProdFinEquiv (i, j) :=
    fun j => rfl
  have hlt : ∀ j, ((idx hd i j : Fin d) : ℕ) < m * 4 := fun j => (finProdFinEquiv (i, j)).2
  simp only [blk, dif_pos (hlt _), key, Equiv.symm_apply_apply, Fin.sum_univ_four]
  have := h i
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  exact_mod_cast this

theorem blk_nonneg (n : Fin d → ℤ) (i : Fin m) : 0 ≤ blk hd n i := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Stability of `0` is equivalent to unsolvability of the Diophantine equation.** -/
theorem stable_iff (P : MvPolynomial (Option (Fin m)) ℤ) (c : ℕ) {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    OrbStable (d := d) (eqn hd P c) s 0 ↔
      ¬ ∃ t : Fin m → ℕ, P.eval (fun o => o.elim (c : ℤ) fun i => (t i : ℤ)) = 0 := by
  have hs0 : 0 ≤ s := by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _; linarith
  constructor
  · rintro hst ⟨t, ht⟩
    obtain ⟨n, hn⟩ := exists_blk hd t
    refine unstable hs0 (n₀ := n) ?_ hst
    rw [show (linPart hd P c, cubicTerm) = eqn hd P c from rfl, symb_eqn]
    have : (fun o : Option (Fin m) => o.elim (c : ℤ) fun i => blk hd n i) = fun o => o.elim (c : ℤ) fun i => (t i : ℤ) := by
      funext o; cases o <;> simp [hn]
    rw [this, ht]; norm_num
  · intro h
    refine stable hs (lam := fun n => 1 / 2 - ((P.eval fun o => o.elim (c : ℤ) fun i => blk hd n i : ℤ) : ℝ) ^ 2)
      (fun n => ?_) fun n => symb_eqn hd P c n
    have h1 : (P.eval fun o => o.elim (c : ℤ) fun i => blk hd n i) ≠ 0 := fun h0 => h ⟨fun i => (blk hd n i).toNat, by
      have : (fun o : Option (Fin m) => o.elim (c : ℤ) fun i => (((blk hd n i).toNat : ℕ) : ℤ)) =
          fun o => o.elim (c : ℤ) fun i => blk hd n i := by
        funext o; cases o <;> simp [Int.toNat_of_nonneg (blk_nonneg hd n _)]
      rw [this]; exact h0⟩
    have h2 : (1 : ℤ) ≤ (P.eval fun o => o.elim (c : ℤ) fun i => blk hd n i) ^ 2 := by
      have := sq_nonneg (P.eval fun o => o.elim (c : ℤ) fun i => blk hd n i)
      have := pow_ne_zero 2 h1
      omega
    have h3 : (1 : ℝ) ≤ ((P.eval fun o => o.elim (c : ℤ) fun i => blk hd n i : ℤ) : ℝ) ^ 2 := by exact_mod_cast h2
    linarith

/-! ### Undecidability -/

/-- **Reduction.** For every recursively enumerable `p` there is `d₀` such that in every dimension `d ≥ d₀` there is a
computable family of equations on `𝕋^d`, all with the stationary solution `0`, for which `0` is stable exactly when
`p` fails. -/
theorem reduction {p : ℕ → Prop} (hp : REPred p) : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ e : ℕ → PDE, Computable e ∧
    (∀ c s, IsSol (d := d) (e c) s fun _ => 0) ∧
    ∀ s : ℝ, (d : ℝ) / 2 < s → ∀ c, OrbStable (d := d) (e c) s 0 ↔ ¬ p c := by
  obtain ⟨m, P, hP⟩ := MRDP.mrdp hp
  exact ⟨m * 4, fun d hd => ⟨eqn hd P, (primrec_eqn hd P).to_comp, fun c s => zero_isSol _ s,
    fun s hs c => by rw [stable_iff hd P c hs, hP c]⟩⟩

theorem re_comp {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop} (hp : REPred p) {f : α → β}
    (hf : Computable f) : REPred fun a => p (f a) := Partrec.comp hp hf

/-- Halting of the `c`-th program on input `0`. -/
def Halts (c : ℕ) : Prop := (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) 0).Dom

theorem re_halts : REPred Halts := by
  exact re_comp (ComputablePred.halting_problem_re 0) (Computable.ofNat Nat.Partrec.Code)

theorem not_re_not_halts : ¬ REPred fun c => ¬ Halts c := by
  intro h
  refine ComputablePred.halting_problem_not_re 0 ?_
  have h1 : Computable (Encodable.encode : Nat.Partrec.Code → ℕ) := Computable.encode
  refine (re_comp h h1).of_eq fun c => ?_
  rw [Halts, Denumerable.ofNat_encode]

/-- **GC41.** There is `d₀` such that for every `d ≥ d₀` and every `s > d/2` there is no algorithm that decides from
the code of a semilinear polynomial equation with rational coefficients on `𝕋^d` whether the stationary solution `0`
is orbitally stable in `H^s`.  The stable equations are not even recursively enumerable. -/
theorem gc41 : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ s : ℝ, (d : ℝ) / 2 < s →
    (¬ ComputablePred fun e : PDE => OrbStable (d := d) e s 0) ∧ ¬ REPred fun e : PDE => OrbStable (d := d) e s 0 := by
  obtain ⟨d₀, h₀⟩ := reduction re_halts
  refine ⟨d₀, fun d hd s hs => ?_⟩
  obtain ⟨e, he, -, h⟩ := h₀ d hd
  have h1 : ¬ REPred fun e : PDE => OrbStable (d := d) e s 0 := fun hre =>
    not_re_not_halts ((re_comp hre he).of_eq fun c => h s hs c)
  exact ⟨fun hc => h1 hc.to_re, h1⟩


/-- No semidecision procedure even with a promise. Its behaviour on codes for
which zero is not stationary is completely unrestricted. -/
theorem no_stationary_semidecider : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ s : ℝ, (d : ℝ) / 2 < s →
    ¬ ∃ accepts : PDE → Prop, REPred accepts ∧ ∀ e : PDE,
      IsSol (d := d) e s (fun _ => 0) → (accepts e ↔ OrbStable (d := d) e s 0) := by
  obtain ⟨d₀, h₀⟩ := reduction re_halts
  refine ⟨d₀, fun d hd s hs => ?_⟩
  obtain ⟨e, he, hz, h⟩ := h₀ d hd
  rintro ⟨accepts, ha, correct⟩
  exact not_re_not_halts ((re_comp ha he).of_eq fun c =>
    (correct (e c) (hz c s)).trans (h s hs c))

#print axioms no_stationary_semidecider

end ReyesMath.GC41
