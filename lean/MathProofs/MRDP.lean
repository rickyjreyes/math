import Mathlib.NumberTheory.Dioph
import Mathlib.Logic.Godel.GodelBetaFunction
import Mathlib.Computability.Halting
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Recursively enumerable sets are Diophantine

The theorem of Davis, Putnam, Robinson and Matiyasevich.  Mathlib proves that exponentiation is Diophantine; this
file adds binomial coefficients, factorials, bounded universal quantifiers, and the induction over partial recursive
functions.

The bounded quantifier is eliminated as by Davis (1973), with one simplification.  The moduli are `1 + a / k` for
`k = 1, …, n`, where `a = (Q!)²`, and their product is the binomial coefficient `(a + n).choose n`, so no separate
product formula is needed.
-/

open Dioph Fin2
open scoped Nat Dioph

namespace ReyesMath.MRDP

/-! ### Binomial coefficients and factorials -/

theorem digit_sum {u : ℕ} : ∀ (k n : ℕ) (f : ℕ → ℕ), (∀ i, f i < u) →
    (∑ i ∈ Finset.range n, f i * u ^ i) / u ^ k % u = if k < n then f k else 0
  | k, 0, f, h => by simp
  | 0, n + 1, f, h => by
    have hu : 0 < u := (Nat.zero_le _).trans_lt (h 0)
    rw [Finset.sum_range_succ', if_pos (Nat.succ_pos n), pow_zero, Nat.div_one, mul_one]
    have : ∑ i ∈ Finset.range n, f (i + 1) * u ^ (i + 1) = u * ∑ i ∈ Finset.range n, f (i + 1) * u ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (h 0)]
  | k + 1, n + 1, f, h => by
    have hu : 0 < u := (Nat.zero_le _).trans_lt (h 0)
    rw [Finset.sum_range_succ', pow_zero, mul_one]
    have : ∑ i ∈ Finset.range n, f (i + 1) * u ^ (i + 1) = u * ∑ i ∈ Finset.range n, f (i + 1) * u ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hu, Nat.div_eq_of_lt (h 0), add_zero,
      digit_sum k n (fun i => f (i + 1)) fun i => h _]
    simp

theorem choose_eq (n k : ℕ) : n.choose k = (2 ^ n + 1 + 1) ^ n / (2 ^ n + 1) ^ k % (2 ^ n + 1) := by
  have h : ∀ i, n.choose i < 2 ^ n + 1 := fun i => by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rcases i with _ | i <;> simp
    · exact (Nat.choose_le_two_pow n i h0).trans (Nat.lt_succ_self _)
  rw [add_pow]
  have := digit_sum k (n + 1) (fun i => n.choose i) h
  simp only [one_pow, mul_one, Nat.cast_id]
  rw [Finset.sum_congr rfl fun i _ => mul_comm ((2 ^ n + 1) ^ i) (n.choose i), this]
  split_ifs with hk
  · rfl
  · exact Nat.choose_eq_zero_of_lt (by omega)

theorem choose_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => (f v).choose (g v) := by
  have h : DiophFn fun v => (2 ^ f v + 1 + 1) ^ f v / (2 ^ f v + 1) ^ g v % (2 ^ f v + 1) :=
    have b : DiophFn fun v => 2 ^ f v + 1 := (pow_dioph (D.2) df) D+ D.1
    mod_dioph (div_dioph (pow_dioph (b D+ D.1) df) (pow_dioph b dg)) b
  have e : (fun v => (f v).choose (g v)) =
      fun v => (2 ^ f v + 1 + 1) ^ f v / (2 ^ f v + 1) ^ g v % (2 ^ f v + 1) := funext fun v => choose_eq _ _
  rw [e]; exact h

theorem pow_le_desc (r : ℕ) : ∀ n ≤ r, r * r ^ n ≤ r * r.descFactorial n + n ^ 2 * r ^ n
  | 0, _ => by simp
  | n + 1, h => by
    have h1 := pow_le_desc r n (by omega)
    have h2 := Nat.descFactorial_le_pow r n
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show n ≤ r by omega)
    have h3 : r - n = q := by omega
    rw [Nat.descFactorial_succ, h3]
    generalize r.descFactorial n = D at *
    generalize hP : r ^ n = P at *
    rw [pow_succ, hP]
    have h4 : r * (r * P) ≤ r * (r * D + n ^ 2 * P) := Nat.mul_le_mul_left _ h1
    have h5 : r * n * D ≤ r * n * P := Nat.mul_le_mul_left _ h2
    have h6 : r * (r * D) = r * (q * D) + r * n * D := by
      have : r * (r * D) = r * ((n + q) * D) := by rw [← hq]
      rw [this]; ring
    have h7 : (n + 1) ^ 2 * (P * r) = r * (n ^ 2 * P) + r * n * P + r * n * P + P * r := by ring
    have h8 : r * (P * r) = r * (r * P) := by ring
    have h9 : r * (r * D + n ^ 2 * P) = r * (r * D) + r * (n ^ 2 * P) := by ring
    rw [h7, h8]
    omega

theorem factorial_eq (n : ℕ) : n ! =
    (n ^ 2 * (n ^ n + 1) + n + 1) ^ n / (n ^ 2 * (n ^ n + 1) + n + 1).choose n := by
  obtain ⟨r, hr⟩ : ∃ r, r = n ^ 2 * (n ^ n + 1) + n + 1 := ⟨_, rfl⟩
  rw [← hr]
  have hnr : n ≤ r := by rw [hr]; omega
  have hr0 : 0 < r := by omega
  have hc : 0 < r.choose n := Nat.choose_pos hnr
  have hd := Nat.descFactorial_eq_factorial_mul_choose r n
  refine (Nat.div_eq_of_lt_le ?_ ?_).symm
  · rw [← hd]; exact Nat.descFactorial_le_pow r n
  · have h1 := pow_le_desc r n hnr
    have h2 : n ! ≤ n ^ n := Nat.factorial_le_pow n
    have hP : 0 < r ^ n := by positivity
    rw [add_mul, one_mul, ← hd]
    have hC : 1 ≤ r.choose n := hc
    generalize hD : r.descFactorial n = D at *
    generalize hPe : r ^ n = P at *
    generalize hce : r.choose n = C at *
    generalize hFe : n ! = F at *
    -- `F * P < (F + 1) * D`, with `D = F * C`
    have hF : 0 < F := by rw [← hFe]; exact Nat.factorial_pos n
    have h3 : n ^ 2 * (F + 1) < r := by
      rw [hr]; have := Nat.mul_le_mul_left (n ^ 2) (Nat.add_le_add_right h2 1); omega
    have h4 : n ^ 2 * (F + 1) * P < r * P := Nat.mul_lt_mul_of_pos_right h3 hP
    have h5 : r * (F * P) < r * (F * (D + C)) := by
      have h6 : F * (r * P) ≤ F * (r * D + n ^ 2 * P) := Nat.mul_le_mul_left _ h1
      have h7 : F * (D + C) = F * D + D := by rw [hd]; ring
      rw [h7]
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left h5)

theorem factorial_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) : DiophFn fun v => (f v)! := by
  have r : DiophFn fun v => f v ^ 2 * (f v ^ f v + 1) + f v + 1 :=
    ((pow_dioph df (D.2)) D* ((pow_dioph df df) D+ D.1)) D+ df D+ D.1
  have h := div_dioph (pow_dioph r df) (choose_dioph r df)
  have e : (fun v => (f v)!) = fun v => (f v ^ 2 * (f v ^ f v + 1) + f v + 1) ^ f v /
      (f v ^ 2 * (f v ^ f v + 1) + f v + 1).choose (f v) := funext fun v => factorial_eq _
  rw [e]; exact h

/-! ### Polynomials: finite support, bounds, congruences -/

theorem poly_support {γ : Type} (p : Poly γ) : ∃ l : List γ, ∀ v w : γ → ℕ, (∀ i ∈ l, v i = w i) → p v = p w := by
  obtain ⟨f, hf⟩ := p
  show ∃ l : List γ, ∀ v w : γ → ℕ, (∀ i ∈ l, v i = w i) → f v = f w
  induction hf with
  | proj i => exact ⟨[i], fun v w h => by beta_reduce; rw [h i (by simp)]⟩
  | const n => exact ⟨[], fun v w h => rfl⟩
  | sub hf hg ihf ihg =>
    obtain ⟨l, hl⟩ := ihf
    obtain ⟨l', hl'⟩ := ihg
    exact ⟨l ++ l', fun v w h => by
      beta_reduce
      rw [hl v w fun i hi => h i (by simp [hi]), hl' v w fun i hi => h i (by simp [hi])]⟩
  | mul hf hg ihf ihg =>
    obtain ⟨l, hl⟩ := ihf
    obtain ⟨l', hl'⟩ := ihg
    exact ⟨l ++ l', fun v w h => by
      beta_reduce
      rw [hl v w fun i hi => h i (by simp [hi]), hl' v w fun i hi => h i (by simp [hi])]⟩

theorem poly_bound {γ : Type} (p : Poly γ) : ∃ B : Poly γ, ∀ v w : γ → ℕ, (∀ i, v i ≤ w i) → |p v| ≤ B w := by
  obtain ⟨f, hf⟩ := p
  show ∃ B : Poly γ, ∀ v w : γ → ℕ, (∀ i, v i ≤ w i) → |f v| ≤ B w
  induction hf with
  | proj i => exact ⟨Poly.proj i, fun v w h => by rw [Poly.proj_apply]; simpa using h i⟩
  | const n => exact ⟨Poly.const |n|, fun v w h => by rw [Poly.const_apply]⟩
  | sub hf hg ihf ihg =>
    obtain ⟨B, hB⟩ := ihf
    obtain ⟨B', hB'⟩ := ihg
    exact ⟨B + B', fun v w h => by
      rw [Poly.add_apply]; exact (abs_sub _ _).trans (add_le_add (hB v w h) (hB' v w h))⟩
  | mul hf hg ihf ihg =>
    obtain ⟨B, hB⟩ := ihf
    obtain ⟨B', hB'⟩ := ihg
    exact ⟨B * B', fun v w h => by
      rw [Poly.mul_apply, abs_mul]
      exact mul_le_mul (hB v w h) (hB' v w h) (abs_nonneg _) ((abs_nonneg _).trans (hB v w h))⟩

theorem poly_congr {γ : Type} (p : Poly γ) {m : ℤ} {v w : γ → ℕ} (h : ∀ i, m ∣ (v i : ℤ) - w i) :
    m ∣ p v - p w := by
  obtain ⟨f, hf⟩ := p
  show m ∣ f v - f w
  induction hf with
  | proj i => exact h i
  | const n => simp
  | @sub f g hf hg ihf ihg =>
    have := dvd_sub ihf ihg
    rwa [show f v - f w - (g v - g w) = (f v - g v) - (f w - g w) by ring] at this
  | @mul f g hf hg ihf ihg =>
    have := dvd_add (ihf.mul_right (g v)) (ihg.mul_left (f w))
    rwa [show (f v - f w) * g v + f w * (g v - g w) = f v * g v - f w * g w by ring] at this

/-! ### The moduli -/

theorem moduli_prod {a : ℕ} : ∀ n : ℕ, (∀ k, 1 ≤ k → k ≤ n → k ∣ a) →
    ∏ k ∈ Finset.range n, (1 + a / (k + 1)) = (a + n).choose n
  | 0, _ => by simp
  | n + 1, h => by
    rw [Finset.prod_range_succ, moduli_prod n fun k h1 h2 => h k h1 (by omega)]
    obtain ⟨q, hq⟩ := h (n + 1) (by omega) le_rfl
    have h1 := Nat.succ_mul_choose_eq (a + n) n
    have h2 : a / (n + 1) = q := by rw [hq]; exact Nat.mul_div_cancel_left _ (by omega)
    rw [h2]
    refine Nat.eq_of_mul_eq_mul_left (show 0 < n + 1 by omega) ?_
    have h3 : (a + n).succ = (n + 1) * (1 + q) := by rw [Nat.succ_eq_add_one, hq]; ring
    rw [h3] at h1
    calc (n + 1) * ((a + n).choose n * (1 + q)) = (n + 1) * (1 + q) * (a + n).choose n := by ring
      _ = _ := by rw [h1, ← h3, show a + (n + 1) = (a + n).succ by omega, Nat.succ_eq_add_one n, mul_comm]

theorem moduli_prime {Q n k q : ℕ} (hn : n ≤ Q) (hk : k < n) (hq : q.Prime)
    (hd : q ∣ 1 + (Q !) ^ 2 / (k + 1)) : Q < q := by
  by_contra hcon
  push_neg at hcon
  have h1 : k + 1 ∣ Q ! := Nat.dvd_factorial (by omega) (by omega)
  have h2 : q ∣ Q ! := Nat.dvd_factorial hq.pos hcon
  have h3 : (Q !) ^ 2 / (k + 1) = Q ! / (k + 1) * Q ! := by rw [sq, Nat.mul_div_right_comm h1]
  rw [h3] at hd
  have h4 := (Nat.dvd_add_left (h2.mul_left (Q ! / (k + 1)))).1 hd
  exact hq.one_lt.ne' (Nat.dvd_one.1 h4)

theorem moduli_dvd {a k : ℕ} (h : k + 1 ∣ a) : 1 + a / (k + 1) ∣ a + 1 + k := by
  obtain ⟨q, hq⟩ := h
  rw [hq, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
  exact ⟨k + 1, by ring⟩

theorem moduli_coprime {Q n j k : ℕ} (hn : n ≤ Q) (hj : j < n) (hk : k < n) (hne : j ≠ k) :
    Nat.Coprime (1 + (Q !) ^ 2 / (j + 1)) (1 + (Q !) ^ 2 / (k + 1)) := by
  refine Nat.coprime_of_dvd fun q hq h1 h2 => ?_
  have hQ := moduli_prime hn hj hq h1
  have h1' : j + 1 ∣ (Q !) ^ 2 := (Nat.dvd_factorial (by omega) (by omega)).trans (dvd_pow_self _ two_ne_zero)
  have h2' : k + 1 ∣ (Q !) ^ 2 := (Nat.dvd_factorial (by omega) (by omega)).trans (dvd_pow_self _ two_ne_zero)
  have h3 := h1.trans (moduli_dvd h1')
  have h4 := h2.trans (moduli_dvd h2')
  rcases lt_or_gt_of_ne hne with h | h
  · have h5 := (Nat.dvd_sub h4 h3)
    rw [show (Q !) ^ 2 + 1 + k - ((Q !) ^ 2 + 1 + j) = k - j by omega] at h5
    have := Nat.le_of_dvd (by omega) h5
    omega
  · have h5 := (Nat.dvd_sub h3 h4)
    rw [show (Q !) ^ 2 + 1 + j - ((Q !) ^ 2 + 1 + k) = j - k by omega] at h5
    have := Nat.le_of_dvd (by omega) h5
    omega

/-- Simultaneous congruences. -/
theorem crt {n : ℕ} (s : ℕ → ℕ) (hs : ∀ j k, j < n → k < n → j ≠ k → Nat.Coprime (s j) (s k)) (t : ℕ → ℕ) :
    ∃ x : ℕ, ∀ k < n, x ≡ t k [MOD s k] := by
  have h : (List.range n).Pairwise (Function.onFun Nat.Coprime s) := by
    refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun j hj k hk hne => ?_
    exact hs j k (List.mem_range.1 hj) (List.mem_range.1 hk) hne
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfList t s (List.range n) h
  exact ⟨x, fun k hk => hx k (List.mem_range.2 hk)⟩

local infixr:65 " ::ₒ " => Option.elim'
local infixr:65 " ⊗ " => Sum.elim

/-- **Arithmetization of a bounded universal quantifier.** -/
theorem ball_iff {σ β : Type} (p : Poly (Option σ ⊕ β)) (l : List β)
    (hl : ∀ (w : Option σ → ℕ) (t t' : β → ℕ), (∀ i ∈ l, t i = t' i) → p (w ⊗ t) = p (w ⊗ t'))
    (B : Poly (Option σ ⊕ β)) (hB : ∀ v w : Option σ ⊕ β → ℕ, (∀ i, v i ≤ w i) → |p v| ≤ B w)
    (n : ℕ) (v : σ → ℕ) :
    (∀ x < n, ∃ t, p ((x ::ₒ v) ⊗ t) = 0) ↔
      ∃ (u : ℕ) (a : β → ℕ) (Q M : ℕ), Q = (B ((n ::ₒ v) ⊗ fun _ => u)).natAbs + u + n ∧
        M = ((Q !) ^ 2 + n).choose n ∧
        M ∣ (p (((M * ((Q !) ^ 2 + 1) - ((Q !) ^ 2 + 1)) ::ₒ v) ⊗ a)).natAbs ∧
        ∀ i ∈ l, M ∣ (a i).choose (u + 1) * (u + 1)! := by
  classical
  constructor
  · intro h
    choose! t ht using h
    -- a common bound for the witnesses
    obtain ⟨u, hu⟩ : ∃ u, ∀ x < n, ∀ i ∈ l, t x i ≤ u := by
      refine ⟨∑ x ∈ Finset.range n, ∑ i ∈ l.toFinset, t x i, fun x hx i hi => ?_⟩
      exact (Finset.single_le_sum (f := fun i => t x i) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.2 hi)).trans
        (Finset.single_le_sum (f := fun x => ∑ i ∈ l.toFinset, t x i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hx))
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = (B ((n ::ₒ v) ⊗ fun _ => u)).natAbs + u + n := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = (Q !) ^ 2 := ⟨_, rfl⟩
    have hnQ : n ≤ Q := by omega
    have hdvd : ∀ k, 1 ≤ k → k ≤ n → k ∣ A := fun k h1 h2 => by
      rw [hA]; exact (Nat.dvd_factorial h1 (by omega)).trans (dvd_pow_self _ two_ne_zero)
    have hcop : ∀ j k, j < n → k < n → j ≠ k → Nat.Coprime (1 + A / (j + 1)) (1 + A / (k + 1)) :=
      fun j k hj hk hne => by rw [hA]; exact moduli_coprime hnQ hj hk hne
    choose a ha using fun i => crt (fun k => 1 + A / (k + 1)) hcop fun k => t k i
    obtain ⟨M, hM⟩ : ∃ M, M = (A + n).choose n := ⟨_, rfl⟩
    have hM2 := moduli_prod n hdvd
    rw [← hM] at hM2
    have hall : ∀ z : ℕ, (∀ k < n, 1 + A / (k + 1) ∣ z) → M ∣ z := fun z hz => by
      rw [← hM2]
      refine Finset.prod_dvd_of_isRelPrime (fun j hj k hk hne => ?_) fun k hk => hz k (Finset.mem_range.1 hk)
      have := hcop j k (Finset.mem_range.1 hj) (Finset.mem_range.1 hk) hne
      exact Nat.coprime_iff_isRelPrime.1 this
    have hkM : ∀ k < n, 1 + A / (k + 1) ∣ M := fun k hk => by
      rw [← hM2]; exact Finset.dvd_prod_of_mem (fun k => 1 + A / (k + 1)) (Finset.mem_range.2 hk)
    have hM0 : 1 ≤ M := by rw [hM]; exact Nat.choose_pos (by omega)
    refine ⟨u, a, Q, M, hQ, by rw [hM, hA], ?_, fun i hi => ?_⟩
    · rw [← hA]
      refine hall _ fun k hk => ?_
      obtain ⟨s, hs⟩ : ∃ s, s = 1 + A / (k + 1) := ⟨_, rfl⟩
      rw [← hs, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
      have h1 : (s : ℤ) ∣ p (((M * (A + 1) - (A + 1)) ::ₒ v) ⊗ a) - p ((k ::ₒ v) ⊗ a) := by
        refine poly_congr p fun i => ?_
        rcases i with (_ | i) | i
        · show (s : ℤ) ∣ ((M * (A + 1) - (A + 1) : ℕ) : ℤ) - (k : ℤ)
          rw [Nat.cast_sub (by nlinarith)]
          have h2 : (s : ℤ) ∣ ((A + 1 + k : ℕ) : ℤ) := by
            rw [hs]; exact Int.natCast_dvd_natCast.2 (moduli_dvd (hdvd (k + 1) (by omega) (by omega)))
          have h3 : (s : ℤ) ∣ ((M : ℕ) : ℤ) := by rw [hs]; exact Int.natCast_dvd_natCast.2 (hkM k hk)
          have h4 := dvd_sub (h3.mul_right ((A : ℤ) + 1)) h2
          push_cast at h4 ⊢
          rwa [show (M : ℤ) * (A + 1) - (A + 1) - k = M * (A + 1) - (A + 1 + k) by ring]
        · show (s : ℤ) ∣ (v i : ℤ) - v i
          simp
        · show (s : ℤ) ∣ (a i : ℤ) - a i
          simp
      have h5 : (s : ℤ) ∣ p ((k ::ₒ v) ⊗ a) - p ((k ::ₒ v) ⊗ t k) := by
        refine poly_congr p fun i => ?_
        rcases i with (_ | i) | i
        · show (s : ℤ) ∣ (k : ℤ) - k
          simp
        · show (s : ℤ) ∣ (v i : ℤ) - v i
          simp
        · show (s : ℤ) ∣ (a i : ℤ) - t k i
          have := (Nat.modEq_iff_dvd.1 (ha i k hk).symm)
          rw [hs]; exact this
      rw [ht k hk, sub_zero] at h5
      have h6 := dvd_add h1 h5
      rwa [sub_add_cancel] at h6
    · have h0 : (a i).choose (u + 1) * (u + 1)! = (a i).descFactorial (u + 1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      rw [h0]
      refine hall _ fun k hk => ?_
      have h1 := ha i k hk
      have h2 := hu k hk i hi
      rcases le_or_gt (a i) u with h3 | h3
      · rw [Nat.descFactorial_of_lt (by omega)]; exact dvd_zero _
      · rw [Nat.descFactorial_eq_prod_range]
        refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem (fun j => a i - j)
          (Finset.mem_range.2 (show t k i < u + 1 by omega)))
        exact (Nat.modEq_iff_dvd' (by omega)).1 h1.symm
  · rintro ⟨u, a, Q, M, hQ, hM, h1, h2⟩ x hx
    obtain ⟨A, hA⟩ : ∃ A, A = (Q !) ^ 2 := ⟨_, rfl⟩
    rw [← hA] at hM h1
    have hnQ : n ≤ Q := by omega
    have hdvd : ∀ k, 1 ≤ k → k ≤ n → k ∣ A := fun k h1 h2 => by
      rw [hA]; exact (Nat.dvd_factorial h1 (by omega)).trans (dvd_pow_self _ two_ne_zero)
    have hM2 := moduli_prod n hdvd
    rw [← hM] at hM2
    have hxM : 1 + A / (x + 1) ∣ M := by
      rw [← hM2]; exact Finset.dvd_prod_of_mem (fun k => 1 + A / (k + 1)) (Finset.mem_range.2 hx)
    have hne : 1 + A / (x + 1) ≠ 1 := by
      have h3 : 0 < A / (x + 1) := Nat.div_pos (Nat.le_of_dvd (by rw [hA]; positivity)
        (hdvd (x + 1) (by omega) (by omega))) (by omega)
      omega
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hQq : Q < q := moduli_prime hnQ hx hq (by rw [← hA]; exact hqd)
    have hqM := hqd.trans hxM
    have hM0 : 1 ≤ M := by rw [hM]; exact Nat.choose_pos (by omega)
    obtain ⟨t, ht⟩ : ∃ t : β → ℕ, t = fun i => if i ∈ l then a i % q else 0 := ⟨_, rfl⟩
    have htu : ∀ i, t i ≤ u := fun i => by
      rw [ht]; beta_reduce
      split_ifs with hi
      · have h3 := hqM.trans (h2 i hi)
        rw [show (a i).choose (u + 1) * (u + 1)! = (a i).descFactorial (u + 1) by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]] at h3
        rcases le_or_gt (a i) u with h4 | h4
        · exact (Nat.mod_le _ _).trans h4
        · rw [Nat.descFactorial_eq_prod_range, hq.prime.dvd_finset_prod_iff] at h3
          obtain ⟨j, hj, h5⟩ := h3
          rw [Finset.mem_range] at hj
          have h6 := (Nat.modEq_iff_dvd' (by omega : j ≤ a i)).2 h5
          have h7 : a i % q = j % q := h6.symm
          rw [h7]
          exact (Nat.mod_le _ _).trans (by omega)
      · exact Nat.zero_le _
    refine ⟨t, ?_⟩
    have h3 : (q : ℤ) ∣ p (((M * (A + 1) - (A + 1)) ::ₒ v) ⊗ a) := by
      rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]; exact hqM.trans h1
    have h4 : (q : ℤ) ∣ p (((M * (A + 1) - (A + 1)) ::ₒ v) ⊗ a) - p ((x ::ₒ v) ⊗ fun i => a i % q) := by
      refine poly_congr p fun i => ?_
      rcases i with (_ | i) | i
      · show (q : ℤ) ∣ ((M * (A + 1) - (A + 1) : ℕ) : ℤ) - (x : ℤ)
        rw [Nat.cast_sub (by nlinarith)]
        have h5 : (q : ℤ) ∣ ((A + 1 + x : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.2 (hqd.trans (moduli_dvd (hdvd (x + 1) (by omega) (by omega))))
        have h6 : (q : ℤ) ∣ ((M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hqM
        have h7 := dvd_sub (h6.mul_right ((A : ℤ) + 1)) h5
        push_cast at h7 ⊢
        rwa [show (M : ℤ) * (A + 1) - (A + 1) - x = M * (A + 1) - (A + 1 + x) by ring]
      · show (q : ℤ) ∣ (v i : ℤ) - v i
        simp
      · show (q : ℤ) ∣ (a i : ℤ) - ((a i % q : ℕ) : ℤ)
        rw [Int.natCast_mod]; exact Int.dvd_self_sub_emod
    have h5 : p ((x ::ₒ v) ⊗ fun i => a i % q) = p ((x ::ₒ v) ⊗ t) :=
      hl _ _ _ fun i hi => by rw [ht]; beta_reduce; rw [if_pos hi]
    rw [h5] at h4
    have h6 : (q : ℤ) ∣ p ((x ::ₒ v) ⊗ t) := by
      have := dvd_sub h3 h4; rwa [sub_sub_cancel] at this
    have h7 : |p ((x ::ₒ v) ⊗ t)| ≤ B ((n ::ₒ v) ⊗ fun _ => u) := by
      refine hB _ _ fun i => ?_
      rcases i with (_ | i) | i
      · exact hx.le
      · exact le_rfl
      · exact htu i
    refine Int.eq_zero_of_abs_lt_dvd h6 (h7.trans_lt ?_)
    have h8 : B ((n ::ₒ v) ⊗ fun _ => u) ≤ ((B ((n ::ₒ v) ⊗ fun _ => u)).natAbs : ℤ) := Int.le_natAbs
    have h9 : (B ((n ::ₒ v) ⊗ fun _ => u)).natAbs ≤ Q := by omega
    have h10 : ((B ((n ::ₒ v) ⊗ fun _ => u)).natAbs : ℤ) < (q : ℤ) := by exact_mod_cast h9.trans_lt hQq
    linarith

/-! ### Bounded universal quantification -/

theorem ball_var_dioph {σ : Type} {S : Set (Option σ → ℕ)} (d : Dioph S) :
    Dioph {w : Option σ → ℕ | ∀ x < w none, x ::ₒ (w ∘ some) ∈ S} := by
  obtain ⟨β, p, hp⟩ := d
  obtain ⟨l₀, hl₀⟩ := poly_support p
  obtain ⟨B, hB⟩ := poly_bound p
  obtain ⟨l, hl⟩ : ∃ l : List β, ∀ i, Sum.inr i ∈ l₀ → i ∈ l :=
    ⟨l₀.filterMap Sum.getRight?, fun i hi => List.mem_filterMap.2 ⟨_, hi, rfl⟩⟩
  have hl' : ∀ (w : Option σ → ℕ) (t t' : β → ℕ), (∀ i ∈ l, t i = t' i) → p (w ⊗ t) = p (w ⊗ t') := by
    intro w t t' h
    refine hl₀ _ _ fun i hi => ?_
    rcases i with i | i
    · rfl
    · exact h i (hl i hi)
  -- variables: `u`, `n`, the parameters, and the residues
  let γ : Type := Option (Option σ) ⊕ β
  let Bu : Poly γ := B.map (Sum.elim (fun o => Sum.inl (some o)) fun _ => Sum.inl none)
  let Qf : (γ → ℕ) → ℕ := fun w => (Bu w).natAbs + w (Sum.inl none) + w (Sum.inl (some none))
  let Af : (γ → ℕ) → ℕ := fun w => (Qf w)! ^ 2
  let Mf : (γ → ℕ) → ℕ := fun w => (Af w + w (Sum.inl (some none))).choose (w (Sum.inl (some none)))
  let Cf : (γ → ℕ) → ℕ := fun w => Mf w * (Af w + 1) - (Af w + 1)
  have dn : DiophFn fun w : γ → ℕ => w (Sum.inl (some none)) := proj_dioph _
  have du : DiophFn fun w : γ → ℕ => w (Sum.inl none) := proj_dioph _
  have dQ : DiophFn Qf := add_dioph (add_dioph (abs_poly_dioph Bu) du) dn
  have dA : DiophFn Af := pow_dioph (factorial_dioph dQ) (const_dioph 2)
  have dM : DiophFn Mf := choose_dioph (add_dioph dA dn) dn
  have dA1 : DiophFn fun w => Af w + 1 := add_dioph dA (const_dioph 1)
  have dC : DiophFn Cf := sub_dioph (mul_dioph dM dA1) dA1
  let P' : Poly (Option γ) := p.map (Sum.elim (fun o => o.elim none fun i => some (Sum.inl (some (some i))))
    fun i => some (Sum.inr i))
  have d1 : Dioph {w : γ → ℕ | Mf w ∣ (P' (Cf w ::ₒ w)).natAbs} := by
    have h1 : Dioph {z : Option γ → ℕ | Mf (z ∘ some) ∣ (P' z).natAbs} :=
      dvd_dioph (reindex_diophFn some dM) (abs_poly_dioph P')
    exact diophFn_comp1 h1 dC
  have d2 : Dioph {w : γ → ℕ | ∀ i ∈ l, Mf w ∣ (w (Sum.inr i)).choose (w (Sum.inl none) + 1) *
      (w (Sum.inl none) + 1)!} := by
    have h1 := DiophList.forall (l.map fun i => {w : γ → ℕ | Mf w ∣
      (w (Sum.inr i)).choose (w (Sum.inl none) + 1) * (w (Sum.inl none) + 1)!}) (by
        rw [List.forall_iff_forall_mem]
        intro s hs
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
        have du1 : DiophFn fun w : γ → ℕ => w (Sum.inl none) + 1 := add_dioph du (const_dioph 1)
        exact dvd_dioph dM (mul_dioph (choose_dioph (proj_dioph _) du1) (factorial_dioph du1)))
    refine Dioph.ext h1 fun w => ?_
    show List.Forall _ _ ↔ _
    rw [List.forall_iff_forall_mem]
    constructor
    · intro h i hi
      exact h _ (List.mem_map.2 ⟨i, hi, rfl⟩)
    · intro h s hs
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
      exact h i hi
  refine Dioph.ext (ex1_dioph (ex_dioph (d1.inter d2))) fun w => ?_
  have key := ball_iff p l hl' B hB (w none) (w ∘ some)
  have e1 : (w none ::ₒ (w ∘ some)) = w := by funext o; cases o <;> rfl
  rw [e1] at key
  show (∃ u, ∃ a : β → ℕ, _) ↔ _
  have h2 : (∀ x < w none, x ::ₒ (w ∘ some) ∈ S) ↔
      ∀ x < w none, ∃ t, p ((x ::ₒ (w ∘ some)) ⊗ t) = 0 :=
    forall_congr' fun x => imp_congr_right fun _ => hp _
  show _ ↔ ∀ x < w none, x ::ₒ (w ∘ some) ∈ S
  rw [h2, key]
  have hBu : ∀ u (a : β → ℕ), Bu ((u ::ₒ w) ⊗ a) = B (w ⊗ fun _ => u) := fun u a => by
    show B _ = B _
    congr 1; funext i; rcases i with i | i <;> rfl
  have hP : ∀ c u (a : β → ℕ), P' (c ::ₒ ((u ::ₒ w) ⊗ a)) = p ((c ::ₒ (w ∘ some)) ⊗ a) := fun c u a => by
    show p _ = p _
    congr 1; funext i; rcases i with (_ | i) | i <;> rfl
  constructor
  · rintro ⟨u, a, h3, h4⟩
    refine ⟨u, a, Qf ((u ::ₒ w) ⊗ a), Mf ((u ::ₒ w) ⊗ a), ?_, rfl, ?_, h4⟩
    · show (Bu _).natAbs + u + w none = _
      rw [hBu]
    · rw [← hP _ u a]; exact h3
  · rintro ⟨u, a, Q, M, hQ, hM, h3, h4⟩
    have eQ : Qf ((u ::ₒ w) ⊗ a) = Q := by
      rw [hQ]; show (Bu _).natAbs + u + w none = _
      rw [hBu]
    have eM : Mf ((u ::ₒ w) ⊗ a) = M := by
      rw [hM, ← eQ]; rfl
    have eC : Cf ((u ::ₒ w) ⊗ a) = M * (Q ! ^ 2 + 1) - (Q ! ^ 2 + 1) := by
      rw [← eM, ← eQ]
    refine ⟨u, a, ?_, ?_⟩
    · show Mf _ ∣ (P' _).natAbs
      rw [eC, eM, hP]; exact h3
    · show ∀ i ∈ l, Mf _ ∣ _
      rw [eM]; exact h4

/-- **Diophantine sets are closed under bounded universal quantification.** -/
theorem ball_dioph {σ : Type} {S : Set (Option σ → ℕ)} (d : Dioph S) {f : (σ → ℕ) → ℕ} (df : DiophFn f) :
    Dioph {v | ∀ x < f v, x ::ₒ v ∈ S} :=
  diophFn_comp1 (ball_var_dioph d) df

/-! ### Partial recursive functions -/

open scoped Vector3 in
theorem comp2 {σ : Type} {R : ℕ → ℕ → Prop} (d : Dioph fun v : Vector3 ℕ 2 => R (v &0) (v &1))
    {f g : (σ → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) : Dioph {v | R (f v) (g v)} :=
  dioph_comp2 df dg d

theorem pair_dioph {σ : Type} {f g : (σ → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.pair (f v) (g v) := by
  have df' := reindex_diophFn some df
  have dg' := reindex_diophFn some dg
  have z : DiophFn fun v : Option σ → ℕ => v none := proj_dioph none
  refine Dioph.ext (((lt_dioph df' dg').inter (eq_dioph z (add_dioph (mul_dioph dg' dg') df'))).union
    ((le_dioph dg' df').inter (eq_dioph z (add_dioph (add_dioph (mul_dioph df' df') df') dg')))) fun v => ?_
  show (f (v ∘ some) < g (v ∘ some) ∧ v none = g (v ∘ some) * g (v ∘ some) + f (v ∘ some)) ∨
    (g (v ∘ some) ≤ f (v ∘ some) ∧ v none = f (v ∘ some) * f (v ∘ some) + f (v ∘ some) + g (v ∘ some)) ↔
    Nat.pair (f (v ∘ some)) (g (v ∘ some)) = v none
  rw [Nat.pair]
  split_ifs with h
  · constructor
    · rintro (h1 | h1)
      · exact h1.2.symm
      · exact absurd h (not_lt.2 h1.1)
    · intro h1; exact Or.inl ⟨h, h1.symm⟩
  · constructor
    · rintro (h1 | h1)
      · exact absurd h1.1 h
      · exact h1.2.symm
    · intro h1; exact Or.inr ⟨not_lt.1 h, h1.symm⟩

/-- The graph of `f`, with arguments replaced by Diophantine functions. -/
def Gr (f : ℕ →. ℕ) : Prop :=
  ∀ {σ : Type} {a b : (σ → ℕ) → ℕ}, DiophFn a → DiophFn b → Dioph {v | b v ∈ f (a v)}

theorem gr_fn {f : ℕ → ℕ} (h : ∀ {σ : Type} {a b : (σ → ℕ) → ℕ}, DiophFn a → DiophFn b → Dioph {v | f (a v) = b v}) :
    Gr (f : ℕ →. ℕ) := fun da db => Dioph.ext (h da db) fun v => by
  show f _ = _ ↔ _ ∈ (f : ℕ →. ℕ) _
  rw [PFun.coe_val, Part.mem_some_iff, eq_comm]

/-- **Graphs of partial recursive functions are Diophantine.** -/
theorem gr_partrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) : Gr f := by
  induction hf with
  | zero =>
    intro σ a b da db
    refine Dioph.ext (eq_dioph db (const_dioph 0)) fun v => ?_
    show b v = 0 ↔ b v ∈ (Part.some 0 : Part ℕ)
    rw [Part.mem_some_iff]
  | succ => exact gr_fn fun da db => eq_dioph (add_dioph da (const_dioph 1)) db
  | left =>
    refine gr_fn fun {σ a b} da db => ?_
    refine Dioph.ext (ex1_dioph (S := {w | Nat.pair (b (w ∘ some)) (w none) = a (w ∘ some)})
      (eq_dioph (pair_dioph (reindex_diophFn some db) (proj_dioph none)) (reindex_diophFn some da))) fun v => ?_
    show (∃ x, Nat.pair (b v) x = a v) ↔ (a v).unpair.1 = b v
    constructor
    · rintro ⟨x, hx⟩; rw [← hx, Nat.unpair_pair]
    · intro h; exact ⟨(a v).unpair.2, by rw [← h, Nat.pair_unpair]⟩
  | right =>
    refine gr_fn fun {σ a b} da db => ?_
    refine Dioph.ext (ex1_dioph (S := {w | Nat.pair (w none) (b (w ∘ some)) = a (w ∘ some)})
      (eq_dioph (pair_dioph (proj_dioph none) (reindex_diophFn some db)) (reindex_diophFn some da))) fun v => ?_
    show (∃ x, Nat.pair x (b v) = a v) ↔ (a v).unpair.2 = b v
    constructor
    · rintro ⟨x, hx⟩; rw [← hx, Nat.unpair_pair]
    · intro h; exact ⟨(a v).unpair.1, by rw [← h, Nat.pair_unpair]⟩
  | @pair f g _ _ ihf ihg =>
    intro σ a b da db
    have x : DiophFn fun w : Option (Option σ) → ℕ => w none := proj_dioph none
    have y : DiophFn fun w : Option (Option σ) → ℕ => w (some none) := proj_dioph _
    have da' := reindex_diophFn (fun i => some (some i)) da
    have db' := reindex_diophFn (fun i => some (some i)) db
    refine Dioph.ext (ex1_dioph (ex1_dioph (((ihf da' x).inter (ihg da' y)).inter
      (eq_dioph (pair_dioph x y) db')))) fun v => ?_
    show (∃ y x, (x ∈ f (a v) ∧ y ∈ g (a v)) ∧ Nat.pair x y = b v) ↔
      b v ∈ (Nat.pair <$> f (a v) <*> g (a v) : Part ℕ)
    simp only [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff]
    constructor
    · rintro ⟨y, x, ⟨h1, h2⟩, h3⟩
      exact ⟨_, ⟨x, h1, rfl⟩, y, h2, h3⟩
    · rintro ⟨_, ⟨x, h1, rfl⟩, y, h2, h3⟩
      exact ⟨y, x, ⟨h1, h2⟩, h3⟩
  | @comp f g _ _ ihf ihg =>
    intro σ a b da db
    have x : DiophFn fun w : Option σ → ℕ => w none := proj_dioph none
    refine Dioph.ext (ex1_dioph ((ihg (reindex_diophFn some da) x).inter
      (ihf x (reindex_diophFn some db)))) fun v => ?_
    show (∃ x, x ∈ g (a v) ∧ b v ∈ f x) ↔ b v ∈ (g (a v) >>= f)
    rw [Part.bind_eq_bind, Part.mem_bind_iff]
  | @prec f g _ _ ihf ihg =>
    intro σ a b da db
    -- a β-function code `(c, d)` for the sequence of values
    have hseq : ∀ x n z : ℕ, z ∈ (Nat.rec (f x) (fun y IH => do let i ← IH; g (Nat.pair x (Nat.pair y i))) n : Part ℕ) ↔
        ∃ c e, (c % (e + 1) ∈ f x ∧ c % ((n + 1) * e + 1) = z) ∧
          ∀ y < n, c % ((y + 1 + 1) * e + 1) ∈ g (Nat.pair x (Nat.pair y (c % ((y + 1) * e + 1)))) := by
      intro x n z
      constructor
      · intro hz
        have h1 : ∀ n z, z ∈ (Nat.rec (f x) (fun y IH => do let i ← IH; g (Nat.pair x (Nat.pair y i))) n : Part ℕ) →
            ∃ s : ℕ → ℕ, s 0 ∈ f x ∧ s n = z ∧ ∀ y < n, s (y + 1) ∈ g (Nat.pair x (Nat.pair y (s y))) := by
          intro n
          induction n with
          | zero => intro z hz; exact ⟨fun _ => z, hz, rfl, fun y hy => absurd hy (Nat.not_lt_zero _)⟩
          | succ n ih =>
            intro z hz
            simp only [Part.bind_eq_bind, Part.mem_bind_iff] at hz
            obtain ⟨i, hi, hz⟩ := hz
            obtain ⟨s, s0, sn, hs⟩ := ih i hi
            refine ⟨fun j => if j ≤ n then s j else z, by simpa using s0, by simp, fun y hy => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hy with h | h
            · simp only [show y + 1 ≤ n by omega, show y ≤ n by omega, if_true]; exact hs y h
            · subst h
              simp only [le_refl, if_true, show ¬ (y + 1 ≤ y) by omega, if_false, sn]; exact hz
        obtain ⟨s, s0, sn, hs⟩ := h1 n z hz
        obtain ⟨N, hN⟩ : ∃ N, N = Nat.unbeta ((List.range (n + 1)).map s) := ⟨_, rfl⟩
        have h2 : ∀ i ≤ n, N.unpair.1 % ((i + 1) * N.unpair.2 + 1) = s i := fun i hi => by
          have h3 := Nat.beta_unbeta_coe ((List.range (n + 1)).map s) ⟨i, by simp; omega⟩
          rw [← hN] at h3
          simpa [Nat.beta] using h3
        refine ⟨N.unpair.1, N.unpair.2, ⟨?_, by rw [h2 n le_rfl, sn]⟩, fun y hy => ?_⟩
        · have := h2 0 (Nat.zero_le _); rw [zero_add, one_mul] at this; rw [this]; exact s0
        · rw [h2 (y + 1) (by omega), h2 y (by omega)]; exact hs y hy
      · rintro ⟨c, e, ⟨h0, rfl⟩, h⟩
        have h1 : ∀ i ≤ n, c % ((i + 1) * e + 1) ∈
            (Nat.rec (f x) (fun y IH => do let i ← IH; g (Nat.pair x (Nat.pair y i))) i : Part ℕ) := by
          intro i
          induction i with
          | zero => intro _; rw [zero_add, one_mul]; exact h0
          | succ i ih =>
            intro hi
            simp only [Part.bind_eq_bind, Part.mem_bind_iff]
            exact ⟨_, ih (by omega), h i (by omega)⟩
        exact h1 n le_rfl
    -- variables `c, e, x, n`
    let τ : Type := Option (Option (Option (Option σ)))
    have vc : DiophFn fun w : τ → ℕ => w none := proj_dioph none
    have ve : DiophFn fun w : τ → ℕ => w (some none) := proj_dioph _
    have vx : DiophFn fun w : τ → ℕ => w (some (some none)) := proj_dioph _
    have vn : DiophFn fun w : τ → ℕ => w (some (some (some none))) := proj_dioph _
    have da' := reindex_diophFn (β := τ) (fun i => some (some (some (some i)))) da
    have db' := reindex_diophFn (β := τ) (fun i => some (some (some (some i)))) db
    have one : DiophFn fun _ : τ → ℕ => 1 := const_dioph 1
    have dS : Dioph {w : Option τ → ℕ | (w (some none)) % ((w none + 1 + 1) * w (some (some none)) + 1) ∈
        g (Nat.pair (w (some (some (some none)))) (Nat.pair (w none)
          ((w (some none)) % ((w none + 1) * w (some (some none)) + 1))))} := by
      have y : DiophFn fun w : Option τ → ℕ => w none := proj_dioph none
      have c : DiophFn fun w : Option τ → ℕ => w (some none) := proj_dioph _
      have e : DiophFn fun w : Option τ → ℕ => w (some (some none)) := proj_dioph _
      have x : DiophFn fun w : Option τ → ℕ => w (some (some (some none))) := proj_dioph _
      have o : DiophFn fun _ : Option τ → ℕ => 1 := const_dioph 1
      have y1 := add_dioph y o
      exact ihg (pair_dioph x (pair_dioph y (mod_dioph c (add_dioph (mul_dioph y1 e) o))))
        (mod_dioph c (add_dioph (mul_dioph (add_dioph y1 o) e) o))
    have d := ((eq_dioph (pair_dioph vx vn) da').inter
      ((ihf vx (mod_dioph vc (add_dioph ve one))).inter
        (eq_dioph (mod_dioph vc (add_dioph (mul_dioph (add_dioph vn one) ve) one)) db'))).inter (ball_dioph dS vn)
    refine Dioph.ext (ex1_dioph (ex1_dioph (ex1_dioph (ex1_dioph d)))) fun v => ?_
    show (∃ n x e c, (Nat.pair x n = a v ∧ (c % (e + 1) ∈ f x ∧ c % ((n + 1) * e + 1) = b v)) ∧
      ∀ y < n, c % ((y + 1 + 1) * e + 1) ∈ g (Nat.pair x (Nat.pair y (c % ((y + 1) * e + 1))))) ↔
      b v ∈ (Nat.unpaired fun a n => Nat.rec (motive := fun _ => Part ℕ) (f a) (fun y IH => do let i ← IH; g (Nat.pair a (Nat.pair y i))) n) (a v)
    rw [Nat.unpaired, hseq]
    constructor
    · rintro ⟨n, x, e, c, ⟨h1, h2⟩, h3⟩
      rw [← h1, Nat.unpair_pair]; exact ⟨c, e, h2, h3⟩
    · rintro ⟨c, e, h2, h3⟩
      exact ⟨_, _, e, c, ⟨Nat.pair_unpair _, h2⟩, h3⟩
  | @rfind f _ ihf =>
    intro σ a b da db
    have dS : Dioph {w : Option σ → ℕ | ∃ x, x ≠ 0 ∧ x ∈ f (Nat.pair (a (w ∘ some)) (w none))} := by
      have x : DiophFn fun w : Option (Option σ) → ℕ => w none := proj_dioph none
      have m : DiophFn fun w : Option (Option σ) → ℕ => w (some none) := proj_dioph _
      exact ex1_dioph ((ne_dioph x (const_dioph 0)).inter
        (ihf (pair_dioph (reindex_diophFn (fun i => some (some i)) da) m) x))
    refine Dioph.ext ((ihf (pair_dioph da db) (const_dioph 0)).inter (ball_dioph dS db)) fun v => ?_
    show (0 ∈ f (Nat.pair (a v) (b v)) ∧ ∀ m < b v, ∃ x, x ≠ 0 ∧ x ∈ f (Nat.pair (a v) m)) ↔
      b v ∈ Nat.rfind fun n => (fun m => decide (m = 0)) <$> f (Nat.pair (a v) n)
    rw [Nat.mem_rfind]
    simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq, exists_eq_right, decide_eq_false_iff_not]
    refine and_congr_right fun _ => forall_congr' fun m => imp_congr_right fun _ => exists_congr fun x => and_comm

/-- **Every recursively enumerable set of natural numbers is Diophantine.** -/
theorem re_dioph {p : ℕ → Prop} (hp : REPred p) {σ : Type} {a : (σ → ℕ) → ℕ} (da : DiophFn a) :
    Dioph {v | p (a v)} := by
  have h1 : Nat.Partrec fun n => (Part.assert (p n) fun _ => Part.some 0 : Part ℕ) := by
    have h0 : Computable₂ fun (_ : ℕ) (_ : Unit) => (0 : ℕ) := Computable.const 0
    have h2 := Partrec.map hp h0
    refine Partrec.nat_iff.1 (h2.of_eq fun n => ?_)
    ext x
    simp [Part.mem_map_iff, Part.mem_assert_iff, eq_comm]
  refine Dioph.ext (gr_partrec h1 da (const_dioph 0)) fun v => ?_
  show 0 ∈ Part.assert (p (a v)) _ ↔ p (a v)
  rw [Part.mem_assert_iff]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, Part.mem_some _⟩

theorem poly_mv {γ : Type} (p : Poly γ) : ∃ q : MvPolynomial γ ℤ, ∀ x : γ → ℕ, p x = q.eval fun i => (x i : ℤ) := by
  obtain ⟨f, hf⟩ := p
  show ∃ q : MvPolynomial γ ℤ, ∀ x : γ → ℕ, f x = q.eval fun i => (x i : ℤ)
  induction hf with
  | proj i => exact ⟨MvPolynomial.X i, fun x => by simp⟩
  | const n => exact ⟨MvPolynomial.C n, fun x => by simp⟩
  | sub _ _ ihf ihg =>
    obtain ⟨q, hq⟩ := ihf
    obtain ⟨q', hq'⟩ := ihg
    exact ⟨q - q', fun x => by beta_reduce; rw [map_sub, hq, hq']⟩
  | mul _ _ ihf ihg =>
    obtain ⟨q, hq⟩ := ihf
    obtain ⟨q', hq'⟩ := ihg
    exact ⟨q * q', fun x => by beta_reduce; rw [map_mul, hq, hq']⟩

/-- **The theorem of Davis, Putnam, Robinson and Matiyasevich**: every recursively enumerable set of natural numbers
is the set of parameters for which one fixed integer polynomial, in finitely many unknowns, has a zero in natural
numbers. -/
theorem mrdp {p : ℕ → Prop} (hp : REPred p) : ∃ (m : ℕ) (P : MvPolynomial (Option (Fin m)) ℤ),
    ∀ c, p c ↔ ∃ t : Fin m → ℕ, P.eval (fun o => o.elim (c : ℤ) fun i => (t i : ℤ)) = 0 := by
  classical
  obtain ⟨β, q, hq⟩ := re_dioph hp (σ := Unit) (proj_dioph ())
  obtain ⟨q', hq'⟩ := poly_mv q
  obtain ⟨m, f, hf, r, hr⟩ := q'.exists_fin_rename
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Option (Fin m)) ℤ,
    P = MvPolynomial.rename (fun j => match f j with | Sum.inl _ => none | Sum.inr _ => some j) r := ⟨_, rfl⟩
  have key : ∀ (c : ℕ) (t : Fin m → ℕ) (s : β → ℕ), (∀ j i, f j = Sum.inr i → t j = s i) →
      P.eval (fun o => o.elim (c : ℤ) fun i => (t i : ℤ)) = q ((fun _ : Unit => c) ⊗ s) := by
    intro c t s h
    rw [hP, MvPolynomial.eval_rename, hq', hr, MvPolynomial.eval_rename]
    congr 2; funext j
    simp only [Function.comp_apply]
    rcases hj : f j with i | i
    · simp
    · simp [h j i hj]
  refine ⟨m, P, fun c => ?_⟩
  have h1 : p c ↔ ∃ t, q ((fun _ : Unit => c) ⊗ t) = 0 := hq fun _ => c
  rw [h1]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun j => match f j with | Sum.inl _ => 0 | Sum.inr i => s i, ?_⟩
    rw [key c _ s fun j i hj => by simp [hj]]; exact hs
  · rintro ⟨t, ht⟩
    refine ⟨fun i => if h : ∃ j, f j = Sum.inr i then t h.choose else 0, ?_⟩
    rw [← key c t _ fun j i hj => ?_]; · exact ht
    have h : ∃ j, f j = Sum.inr i := ⟨j, hj⟩
    rw [dif_pos h]
    exact congrArg t (hf (hj.trans h.choose_spec.symm))

end ReyesMath.MRDP
