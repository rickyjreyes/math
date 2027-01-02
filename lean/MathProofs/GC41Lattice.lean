import Mathlib

/-!
# The algebra `H^s(𝕋^d)`, `s > d/2`, on Fourier coefficients

`E d = ℓ²(ℤ^d)`.  A function with Fourier coefficients `a` is represented by `n ↦ (1 + |n|²)^{s/2} a n`, so the norm of
`E d` is the `H^s` norm.  Multiplication of functions becomes a bounded bilinear map `mulE`.
-/

open Filter Topology Complex Set
open scoped ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC41

variable {d : ℕ}

/-- `|n|²`. -/
def nsq (n : Fin d → ℤ) : ℝ := ∑ j, (n j : ℝ) ^ 2

theorem nsq_nonneg (n : Fin d → ℤ) : 0 ≤ nsq n := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The weight `(1 + |n|²)^{s/2}`. -/
def wt (s : ℝ) (n : Fin d → ℤ) : ℝ := (1 + nsq n) ^ (s / 2)

theorem wt_pos (s : ℝ) (n : Fin d → ℤ) : 0 < wt s n :=
  Real.rpow_pos_of_pos (by linarith [nsq_nonneg n]) _

theorem one_le_wt {s : ℝ} (hs : 0 ≤ s) (n : Fin d → ℤ) : 1 ≤ wt s n :=
  Real.one_le_rpow (by linarith [nsq_nonneg n]) (by linarith)

theorem wt_sq (s : ℝ) (n : Fin d → ℤ) : wt s n ^ 2 = (1 + nsq n) ^ s := by
  rw [wt, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [nsq_nonneg n])]
  congr 1; push_cast; ring

theorem nsq_neg (n : Fin d → ℤ) : nsq (-n) = nsq n := by simp [nsq]

theorem wt_neg (s : ℝ) (n : Fin d → ℤ) : wt s (-n) = wt s n := by rw [wt, wt, nsq_neg]

/-- Peetre-type inequality. -/
theorem wt_le {s : ℝ} (hs : 0 ≤ s) (n m : Fin d → ℤ) :
    wt s n ≤ 4 ^ (s / 2) * (wt s m + wt s (n - m)) := by
  have h1 : 1 + nsq n ≤ 4 * max (1 + nsq m) (1 + nsq (n - m)) := by
    have h2 : nsq n ≤ 2 * nsq m + 2 * nsq (n - m) := by
      simp only [nsq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [Pi.sub_apply]; push_cast
      nlinarith [sq_nonneg (2 * (m j : ℝ) - n j)]
    have h3 := le_max_left (1 + nsq m) (1 + nsq (n - m))
    have h4 := le_max_right (1 + nsq m) (1 + nsq (n - m))
    linarith [nsq_nonneg m]
  have hp := nsq_nonneg m
  have hq := nsq_nonneg (n - m)
  have hm : 0 ≤ max (1 + nsq m) (1 + nsq (n - m)) := le_max_of_le_left (by linarith)
  calc wt s n ≤ (4 * max (1 + nsq m) (1 + nsq (n - m))) ^ (s / 2) :=
        Real.rpow_le_rpow (by linarith [nsq_nonneg n]) h1 (by linarith)
    _ = 4 ^ (s / 2) * max (1 + nsq m) (1 + nsq (n - m)) ^ (s / 2) := Real.mul_rpow (by norm_num) hm
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases max_choice (1 + nsq m) (1 + nsq (n - m)) with h | h
        · rw [h]; exact le_add_of_nonneg_right (wt_pos s _).le
        · rw [h]; exact le_add_of_nonneg_left (wt_pos s _).le

/-- **The lattice sum** `∑ (1 + |n|²)^{-s}` converges for `s > d/2`. -/
theorem summable_wt {s : ℝ} (hs : (d : ℝ) / 2 < s) : Summable fun n : Fin d → ℤ => (wt s n ^ 2)⁻¹ := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0; exact summable_of_finite_support (Set.toFinite _)
  have hd : (0 : ℝ) < d := by exact_mod_cast h0
  have hs0 : 0 < s := by linarith [div_pos hd two_pos]
  obtain ⟨g, hg⟩ : ∃ g : ℤ → ℝ, ∀ k, g k = (1 + (k : ℝ) ^ 2) ^ (-(s / d)) :=
    ⟨fun k => (1 + (k : ℝ) ^ 2) ^ (-(s / d)), fun _ => rfl⟩
  have hg0 : ∀ k, 0 ≤ g k := fun k => by rw [hg]; positivity
  have hgs : Summable g := by
    have h1 : 1 < 2 * s / d := by rw [lt_div_iff₀ hd]; linarith
    have h2 := Real.summable_abs_int_rpow h1
    refine Summable.of_nonneg_of_le hg0 (fun k => ?_) (h2.add (summable_of_ne_finset_zero (s := {(0 : ℤ)})
      (f := fun k : ℤ => if k = 0 then (1 : ℝ) else 0) fun k hk => if_neg (by simpa using hk)))
    rw [hg]
    rcases eq_or_ne k 0 with h | h
    · subst h
      have := Real.rpow_nonneg (abs_nonneg (((0 : ℤ) : ℝ))) (-(2 * s / d))
      simp only [Int.cast_zero, if_true]; norm_num at this ⊢; exact this
    · rw [if_neg h, add_zero]
      have hk : 0 < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast h)
      rw [show -(2 * s / d) = 2 * (-(s / d)) by ring, Real.rpow_mul hk.le]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by
        have := div_pos hs0 hd; linarith)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]; linarith
  refine summable_of_sum_le (c := ∏ _j : Fin d, ∑' k, g k) (fun n => by positivity) fun A => ?_
  have h1 : ∀ n : Fin d → ℤ, (wt s n ^ 2)⁻¹ ≤ ∏ j, g (n j) := fun n => by
    have h2 : ∏ j : Fin d, (1 + (n j : ℝ) ^ 2) ≤ (1 + nsq n) ^ d := by
      calc _ ≤ ∏ _j : Fin d, (1 + nsq n) := by
            refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
            have := Finset.single_le_sum (f := fun j => (n j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
            rw [nsq]; linarith
        _ = _ := by simp
    have h3 : 0 < 1 + nsq n := by linarith [nsq_nonneg n]
    have h4 : 0 < ∏ j : Fin d, (1 + (n j : ℝ) ^ 2) := Finset.prod_pos fun j _ => by positivity
    rw [wt_sq, ← Real.rpow_neg h3.le]
    simp_rw [hg]
    rw [Real.finset_prod_rpow _ _ fun j _ => by positivity]
    have h5 : (1 + nsq n) ^ (-s) = ((1 + nsq n) ^ d) ^ (-(s / d)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h3.le]; congr 1; field_simp
    rw [h5]
    exact Real.rpow_le_rpow_of_nonpos h4 h2 (by have := div_pos hs0 hd; linarith)
  classical
  calc ∑ n ∈ A, (wt s n ^ 2)⁻¹ ≤ ∑ n ∈ A, ∏ j, g (n j) := Finset.sum_le_sum fun n _ => h1 n
    _ ≤ ∑ n ∈ Fintype.piFinset fun j => A.image fun n => n j, ∏ j, g (n j) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
          fun n _ _ => Finset.prod_nonneg fun j _ => hg0 _
        exact Fintype.mem_piFinset.2 fun j => Finset.mem_image_of_mem _ hn
    _ = ∏ j, ∑ k ∈ A.image fun n => n j, g k := (Finset.prod_univ_sum _ _).symm
    _ ≤ _ := Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun _ _ => hg0 _)
        fun j _ => hgs.sum_le_tsum _ fun _ _ => hg0 _

/-! ### Discrete Young inequality -/

theorem young (f g : (Fin d → ℤ) → ℝ≥0∞) :
    ∑' n, (∑' m, g m * f (n - m)) ^ 2 ≤ 2 * ((∑' m, g m) ^ 2 * ∑' n, f n ^ 2) := by
  have hsh : ∀ m, ∑' n, f (n - m) ^ 2 = ∑' n, f n ^ 2 := fun m =>
    (Equiv.subRight m).tsum_eq fun n => f n ^ 2
  have h1 : ∀ n, (∑' m, g m * f (n - m)) ^ 2 ≤
      ∑' m, ∑' l, g m * g l * (f (n - m) ^ 2 + f (n - l) ^ 2) := fun n => by
    rw [sq, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l => ?_
    rw [show g m * f (n - m) * (g l * f (n - l)) = g m * g l * (f (n - m) * f (n - l)) by ring]
    gcongr
    rcases le_total (f (n - m)) (f (n - l)) with h | h
    · calc _ ≤ f (n - l) * f (n - l) := by gcongr
        _ ≤ _ := by rw [← sq]; exact le_add_self
    · calc _ ≤ f (n - m) * f (n - m) := by gcongr
        _ ≤ _ := by rw [← sq]; exact le_self_add
  calc _ ≤ ∑' n, ∑' m, ∑' l, g m * g l * (f (n - m) ^ 2 + f (n - l) ^ 2) := ENNReal.tsum_le_tsum h1
    _ = ∑' m, ∑' l, g m * g l * (2 * ∑' n, f n ^ 2) := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun m => ?_
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun l => ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, hsh, hsh, two_mul]
    _ = _ := by
        simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right]; ring

/-! ### The space -/

/-- `ℓ²(ℤ^d)`. -/
abbrev E (d : ℕ) := lp (fun _ : Fin d → ℤ => ℂ) 2

theorem summable_E (x : E d) : Summable fun n => ‖x n‖ ^ 2 := by
  have h := (lp.memℓp x).summable (by norm_num)
  simpa using h

theorem norm_sq_E (x : E d) : ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  simpa using h

theorem memℓp_iff {f : (Fin d → ℤ) → ℂ} : Memℓp f 2 ↔ Summable fun n => ‖f n‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]; simp

/-- Fourier coefficients of the function represented by `x`. -/
def co (s : ℝ) (x : E d) (n : Fin d → ℤ) : ℂ := x n / wt s n

/-- Product of functions, on Fourier coefficients. -/
def conv (a b : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) : ℂ := ∑' m, a m * b (n - m)

theorem summable_co {s : ℝ} (hs : (d : ℝ) / 2 < s) (x : E d) : Summable fun n => ‖co s x n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ((summable_E x).add (summable_wt hs))
  have hw := wt_pos s n
  rw [co, norm_div, Complex.norm_real, Real.norm_of_nonneg hw.le, div_eq_mul_inv, ← inv_pow]
  nlinarith [sq_nonneg (‖x n‖ - (wt s n)⁻¹), sq_nonneg (‖x n‖), sq_nonneg ((wt s n)⁻¹)]

theorem tsum_co_le {s : ℝ} (hs : (d : ℝ) / 2 < s) (x : E d) :
    ∑' n, ‖co s x n‖ ≤ ‖x‖ * √(∑' n : Fin d → ℤ, (wt s n ^ 2)⁻¹) := by
  refine (summable_co hs x).tsum_le_of_sum_le fun A => ?_
  have h1 : ∑ n ∈ A, ‖co s x n‖ = ∑ n ∈ A, ‖x n‖ * (wt s n)⁻¹ := Finset.sum_congr rfl fun n _ => by
    rw [co, norm_div, Complex.norm_real, Real.norm_of_nonneg (wt_pos s n).le, div_eq_mul_inv]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq A (fun n => ‖x n‖) fun n => (wt s n)⁻¹
  rw [h1]
  refine le_of_sq_le_sq ?_ (by positivity)
  refine h2.trans ?_
  rw [mul_pow, norm_sq_E, Real.sq_sqrt (tsum_nonneg fun n => by positivity)]
  refine mul_le_mul ((summable_E x).sum_le_tsum _ fun _ _ => sq_nonneg _) ?_
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  simp_rw [inv_pow]
  exact (summable_wt hs).sum_le_tsum _ fun n _ => by positivity

theorem ofReal_sq_tsum {f : (Fin d → ℤ) → ℝ} (h0 : ∀ n, 0 ≤ f n) (h : Summable f) :
    ENNReal.ofReal (∑' n, f n) = ∑' n, ENNReal.ofReal (f n) := ENNReal.ofReal_tsum_of_nonneg h0 h

/-- `ℓ¹ * ℓ²`, in real numbers. -/
theorem young_real {f g : (Fin d → ℤ) → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n)
    (hf : Summable fun n => f n ^ 2) (hg : Summable g) :
    (∀ n, Summable fun m => g m * f (n - m)) ∧ (Summable fun n => (∑' m, g m * f (n - m)) ^ 2) ∧
      ∑' n, (∑' m, g m * f (n - m)) ^ 2 ≤ 2 * ((∑' m, g m) ^ 2 * ∑' n, f n ^ 2) := by
  have hfb : ∀ n, f n ≤ 1 + ∑' n, f n ^ 2 := fun n => by
    have h1 := hf.le_tsum n fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg (f n - 1)]
  have hs : ∀ n, Summable fun m => g m * f (n - m) := fun n =>
    Summable.of_nonneg_of_le (fun m => mul_nonneg (hg0 m) (hf0 _))
      (fun m => mul_le_mul_of_nonneg_left (hfb _) (hg0 m)) (hg.mul_right _)
  have hc0 : ∀ n, 0 ≤ ∑' m, g m * f (n - m) := fun n => tsum_nonneg fun m => mul_nonneg (hg0 m) (hf0 _)
  have key := young (fun n => ENNReal.ofReal (f n)) fun n => ENNReal.ofReal (g n)
  have e1 : ∀ n, (∑' m, ENNReal.ofReal (g m) * ENNReal.ofReal (f (n - m))) ^ 2 =
      ENNReal.ofReal ((∑' m, g m * f (n - m)) ^ 2) := fun n => by
    rw [ENNReal.ofReal_pow (hc0 n), ofReal_sq_tsum (fun m => mul_nonneg (hg0 m) (hf0 _)) (hs n)]
    congr 1; exact tsum_congr fun m => (ENNReal.ofReal_mul (hg0 m)).symm
  have e2 : (2 : ℝ≥0∞) * ((∑' m, ENNReal.ofReal (g m)) ^ 2 * ∑' n, ENNReal.ofReal (f n) ^ 2) =
      ENNReal.ofReal (2 * ((∑' m, g m) ^ 2 * ∑' n, f n ^ 2)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow (tsum_nonneg hg0), ofReal_sq_tsum hg0 hg, ofReal_sq_tsum (fun _ => sq_nonneg _) hf]
    norm_num
    congr 2; exact tsum_congr fun n => (ENNReal.ofReal_pow (hf0 n) 2).symm
  simp_rw [e1] at key
  rw [e2] at key
  have hsum : Summable fun n => (∑' m, g m * f (n - m)) ^ 2 := by
    refine summable_of_sum_le (c := 2 * ((∑' m, g m) ^ 2 * ∑' n, f n ^ 2)) (fun _ => sq_nonneg _) fun A => ?_
    have h1 := (ENNReal.sum_le_tsum A).trans key
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by
      have := tsum_nonneg fun n => sq_nonneg (f n); positivity)).1 h1
  refine ⟨hs, hsum, ?_⟩
  rw [← ofReal_sq_tsum (fun _ => sq_nonneg _) hsum] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by
    have := tsum_nonneg fun n => sq_nonneg (f n); positivity)).1 key

/-- The algebra constant. -/
def Cs (d : ℕ) (s : ℝ) : ℝ := 4 * 4 ^ (s / 2) * √(∑' n : Fin d → ℤ, (wt s n ^ 2)⁻¹)

theorem Cs_nonneg (s : ℝ) : 0 ≤ Cs d s := by rw [Cs]; positivity

theorem summable_conv {s : ℝ} (hs : (d : ℝ) / 2 < s) (x y : E d) (n : Fin d → ℤ) :
    Summable fun m => co s x m * co s y (n - m) := by
  have hs0 : 0 ≤ s := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  refine Summable.of_norm_bounded (g := fun m => ‖co s x m‖ * ‖y‖) ((summable_co hs x).mul_right _) fun m => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [co, norm_div, Complex.norm_real, Real.norm_of_nonneg (wt_pos s _).le]
  exact (div_le_self (norm_nonneg _) (one_le_wt hs0 _)).trans (lp.norm_apply_le_norm (by norm_num) y _)

theorem conv_bound {s : ℝ} (hs : (d : ℝ) / 2 < s) (x y : E d) :
    (Summable fun n => ‖(wt s n : ℂ) * conv (co s x) (co s y) n‖ ^ 2) ∧
      ∑' n, ‖(wt s n : ℂ) * conv (co s x) (co s y) n‖ ^ 2 ≤ (Cs d s * ‖x‖ * ‖y‖) ^ 2 := by
  have hs0 : 0 ≤ s := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 ^ (s / 2) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = √(∑' n : Fin d → ℤ, (wt s n ^ 2)⁻¹) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact Real.sqrt_nonneg _
  obtain ⟨a1, a2, a3⟩ := young_real (f := fun n => ‖x n‖) (g := fun n => ‖co s y n‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (summable_E x) (summable_co hs y)
  obtain ⟨b1, b2, b3⟩ := young_real (f := fun n => ‖y n‖) (g := fun n => ‖co s x n‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (summable_E y) (summable_co hs x)
  have hflip : ∀ n, ∑' m, ‖co s y m‖ * ‖x (n - m)‖ = ∑' m, ‖x m‖ * ‖co s y (n - m)‖ := fun n => by
    rw [← (Equiv.subLeft n).tsum_eq]
    exact tsum_congr fun m => by simp [mul_comm]
  have hflips : ∀ n, Summable fun m => ‖x m‖ * ‖co s y (n - m)‖ := fun n => by
    have := (Equiv.subLeft n).summable_iff.2 (a1 n)
    refine this.congr fun m => by simp [mul_comm]
  have hpt : ∀ n, ‖(wt s n : ℂ) * conv (co s x) (co s y) n‖ ≤
      K * (∑' m, ‖co s y m‖ * ‖x (n - m)‖ + ∑' m, ‖co s x m‖ * ‖y (n - m)‖) := fun n => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_pos s n).le, hflip,
      ← (hflips n).tsum_add (b1 n), ← tsum_mul_left]
    have h1 : ‖conv (co s x) (co s y) n‖ ≤ ∑' m, ‖co s x m * co s y (n - m)‖ :=
      norm_tsum_le_tsum_norm (summable_conv hs x y n).norm
    refine (mul_le_mul_of_nonneg_left h1 (wt_pos s n).le).trans ?_
    rw [← tsum_mul_left]
    refine ((summable_conv hs x y n).norm.mul_left _).tsum_le_tsum (fun m => ?_)
      (((hflips n).add (b1 n)).mul_left K)
    have hw1 := wt_pos s m
    have hw2 := wt_pos s (n - m)
    have h2 := wt_le hs0 n m
    rw [← hK] at h2
    have e1 : ‖x m‖ = wt s m * ‖co s x m‖ := by
      rw [co, norm_div, Complex.norm_real, Real.norm_of_nonneg hw1.le]; field_simp
    have e2 : ‖y (n - m)‖ = wt s (n - m) * ‖co s y (n - m)‖ := by
      rw [co, norm_div, Complex.norm_real, Real.norm_of_nonneg hw2.le]; field_simp
    rw [norm_mul, e1, e2]
    calc _ ≤ K * (wt s m + wt s (n - m)) * (‖co s x m‖ * ‖co s y (n - m)‖) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  have hpt2 : ∀ n, ‖(wt s n : ℂ) * conv (co s x) (co s y) n‖ ^ 2 ≤
      2 * K ^ 2 * ((∑' m, ‖co s y m‖ * ‖x (n - m)‖) ^ 2 + (∑' m, ‖co s x m‖ * ‖y (n - m)‖) ^ 2) := fun n => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hpt n) 2).trans ?_
    rw [mul_pow]
    nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg (∑' m, ‖co s y m‖ * ‖x (n - m)‖ - ∑' m, ‖co s x m‖ * ‖y (n - m)‖))]
  have hsum := (a2.add b2).mul_left (2 * K ^ 2)
  refine ⟨Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt2 hsum, ?_⟩
  have hsm := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt2 hsum
  refine (hsm.tsum_le_tsum hpt2 hsum).trans ?_
  rw [tsum_mul_left, a2.tsum_add b2]
  have c1 : (∑' m, ‖co s y m‖) ^ 2 ≤ (‖y‖ * σ) ^ 2 :=
    pow_le_pow_left₀ (tsum_nonneg fun _ => norm_nonneg _) (by rw [hσ]; exact tsum_co_le hs y) 2
  have c2 : (∑' m, ‖co s x m‖) ^ 2 ≤ (‖x‖ * σ) ^ 2 :=
    pow_le_pow_left₀ (tsum_nonneg fun _ => norm_nonneg _) (by rw [hσ]; exact tsum_co_le hs x) 2
  rw [← norm_sq_E] at a3 b3
  have c3 := mul_le_mul_of_nonneg_right c1 (sq_nonneg ‖x‖)
  have c4 := mul_le_mul_of_nonneg_right c2 (sq_nonneg ‖y‖)
  rw [Cs, ← hK, ← hσ]
  have c5 : (∑' n, (∑' m, ‖co s y m‖ * ‖x (n - m)‖) ^ 2) + ∑' n, (∑' m, ‖co s x m‖ * ‖y (n - m)‖) ^ 2 ≤
      4 * (‖x‖ * ‖y‖ * σ) ^ 2 := by nlinarith
  calc _ ≤ 2 * K ^ 2 * (4 * (‖x‖ * ‖y‖ * σ) ^ 2) := mul_le_mul_of_nonneg_left c5 (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg (K * (‖x‖ * ‖y‖ * σ))]

/-- Multiplication, as an element of `ℓ²`. -/
def mulF {s : ℝ} (hs : (d : ℝ) / 2 < s) (x y : E d) : E d :=
  ⟨fun n => (wt s n : ℂ) * conv (co s x) (co s y) n, memℓp_iff.2 (conv_bound hs x y).1⟩

theorem mulF_apply {s : ℝ} (hs : (d : ℝ) / 2 < s) (x y : E d) (n : Fin d → ℤ) :
    mulF hs x y n = (wt s n : ℂ) * conv (co s x) (co s y) n := rfl

theorem co_add (s : ℝ) (x y : E d) (n : Fin d → ℤ) : co s (x + y) n = co s x n + co s y n := by
  simp only [co, lp.coeFn_add, Pi.add_apply, add_div]

theorem co_smul (s : ℝ) (c : ℂ) (x : E d) (n : Fin d → ℤ) : co s (c • x) n = c * co s x n := by
  simp only [co, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

theorem co_sub (s : ℝ) (x y : E d) (n : Fin d → ℤ) : co s (x - y) n = co s x n - co s y n := by
  simp only [co, lp.coeFn_sub, Pi.sub_apply, sub_div]

/-- **Multiplication in `H^s`** as a bounded bilinear map. -/
def mulE {s : ℝ} (hs : (d : ℝ) / 2 < s) : E d →L[ℂ] E d →L[ℂ] E d :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (mulF hs)
      (fun x x' y => by
        ext n
        rw [lp.coeFn_add, Pi.add_apply, mulF_apply, mulF_apply, mulF_apply, ← mul_add]
        congr 1; simp only [conv]
        rw [← (summable_conv hs x y n).tsum_add (summable_conv hs x' y n)]
        exact tsum_congr fun m => by rw [co_add, add_mul])
      (fun c x y => by
        ext n
        rw [lp.coeFn_smul, Pi.smul_apply, mulF_apply, mulF_apply, smul_eq_mul, mul_left_comm]
        congr 1; simp only [conv]
        rw [← tsum_mul_left]
        exact tsum_congr fun m => by rw [co_smul, mul_assoc])
      (fun x y y' => by
        ext n
        rw [lp.coeFn_add, Pi.add_apply, mulF_apply, mulF_apply, mulF_apply, ← mul_add]
        congr 1; simp only [conv]
        rw [← (summable_conv hs x y n).tsum_add (summable_conv hs x y' n)]
        exact tsum_congr fun m => by rw [co_add, mul_add])
      (fun c x y => by
        ext n
        rw [lp.coeFn_smul, Pi.smul_apply, mulF_apply, mulF_apply, smul_eq_mul, mul_left_comm]
        congr 1; simp only [conv]
        rw [← tsum_mul_left]
        exact tsum_congr fun m => by rw [co_smul, mul_left_comm])) (Cs d s) fun x y => by
    refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (Cs_nonneg s) (norm_nonneg _)) (norm_nonneg _))
    rw [norm_sq_E]; exact (conv_bound hs x y).2

theorem co_mulE {s : ℝ} (hs : (d : ℝ) / 2 < s) (x y : E d) (n : Fin d → ℤ) :
    co s (mulE hs x y) n = conv (co s x) (co s y) n := by
  have hw : (wt s n : ℂ) ≠ 0 := by exact_mod_cast (wt_pos s n).ne'
  show (wt s n : ℂ) * conv (co s x) (co s y) n / wt s n = _
  field_simp

theorem norm_mulE_le {s : ℝ} (hs : (d : ℝ) / 2 < s) (x y : E d) : ‖mulE hs x y‖ ≤ Cs d s * ‖x‖ * ‖y‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (Cs_nonneg s) (norm_nonneg _)) (norm_nonneg _))
  rw [norm_sq_E]; exact (conv_bound hs x y).2

/-- Fourier coefficients of the complex conjugate. -/
def cj (a : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) : ℂ := conj (a (-n))

/-- Complex conjugation of functions. -/
def cjE (x : E d) : E d := ⟨fun n => conj (x (-n)), memℓp_iff.2 (by
  have h := (summable_E x).comp_injective (neg_injective (G := Fin d → ℤ))
  refine h.congr fun n => ?_
  rw [RCLike.norm_conj]; rfl)⟩

theorem cjE_apply (x : E d) (n : Fin d → ℤ) : cjE x n = conj (x (-n)) := rfl

theorem norm_cjE (x : E d) : ‖cjE x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_E, norm_sq_E]
  rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq fun n => ‖x n‖ ^ 2]
  refine tsum_congr fun n => ?_
  rw [cjE_apply, RCLike.norm_conj]; rfl

theorem cjE_sub (x y : E d) : cjE (x - y) = cjE x - cjE y := by
  ext n; simp [cjE_apply]

theorem co_cjE (s : ℝ) (x : E d) (n : Fin d → ℤ) : co s (cjE x) n = cj (co s x) n := by
  rw [co, cjE_apply, cj, co, map_div₀, Complex.conj_ofReal, wt_neg]

/-- `|u|²u`. -/
def cub {s : ℝ} (hs : (d : ℝ) / 2 < s) (x : E d) : E d := mulE hs (mulE hs x x) (cjE x)

theorem norm_cub_le {s : ℝ} (hs : (d : ℝ) / 2 < s) (x : E d) : ‖cub hs x‖ ≤ Cs d s ^ 2 * ‖x‖ ^ 3 := by
  have h1 := norm_mulE_le hs (mulE hs x x) (cjE x)
  have h2 := norm_mulE_le hs x x
  rw [norm_cjE] at h1
  have hC := Cs_nonneg (d := d) s
  calc _ ≤ Cs d s * (Cs d s * ‖x‖ * ‖x‖) * ‖x‖ := h1.trans (by gcongr)
    _ = _ := by ring

theorem cub_lip {s : ℝ} (hs : (d : ℝ) / 2 < s) {R : ℝ} {x y : E d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖cub hs x - cub hs y‖ ≤ 3 * Cs d s ^ 2 * R ^ 2 * ‖x - y‖ := by
  have hC := Cs_nonneg (d := d) s
  have hR : 0 ≤ R := (norm_nonneg _).trans hx
  have e : cub hs x - cub hs y = mulE hs (mulE hs (x - y) x) (cjE x) + mulE hs (mulE hs y (x - y)) (cjE x) +
      mulE hs (mulE hs y y) (cjE (x - y)) := by
    simp only [cub, cjE_sub, map_sub, ContinuousLinearMap.sub_apply]; abel
  have t1 : ‖mulE hs (mulE hs (x - y) x) (cjE x)‖ ≤ Cs d s * (Cs d s * ‖x - y‖ * R) * R := by
    refine (norm_mulE_le hs _ _).trans ?_
    rw [norm_cjE]; gcongr; exact (norm_mulE_le hs _ _).trans (by gcongr)
  have t2 : ‖mulE hs (mulE hs y (x - y)) (cjE x)‖ ≤ Cs d s * (Cs d s * R * ‖x - y‖) * R := by
    refine (norm_mulE_le hs _ _).trans ?_
    rw [norm_cjE]; gcongr; exact (norm_mulE_le hs _ _).trans (by gcongr)
  have t3 : ‖mulE hs (mulE hs y y) (cjE (x - y))‖ ≤ Cs d s * (Cs d s * R * R) * ‖x - y‖ := by
    refine (norm_mulE_le hs _ _).trans ?_
    rw [norm_cjE]; gcongr; exact (norm_mulE_le hs _ _).trans (by gcongr)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (mulE hs (mulE hs (x - y) x) (cjE x)) (mulE hs (mulE hs y (x - y)) (cjE x))
  calc _ ≤ Cs d s * (Cs d s * ‖x - y‖ * R) * R + Cs d s * (Cs d s * R * ‖x - y‖) * R +
        Cs d s * (Cs d s * R * R) * ‖x - y‖ := by linarith
    _ = _ := by ring

end ReyesMath.GC41
