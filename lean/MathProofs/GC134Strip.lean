import MathProofs.GC134Uniform

/-!
# GC134: cutoffs along a strip

For a smooth profile `a : ℝ → ℝ` the function `a(x_i - s) χₙ(x)` is a test function whose derivatives up to order two are
bounded uniformly in `s` and `n`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC134
open Sobolev Sobolev.H2 StrictBinding GC47 GC18 GC37

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- A smooth profile between `0` and `1` whose derivative has compact support. -/
structure Prof where
  a : ℝ → ℝ
  smooth : ContDiff ℝ ∞ a
  supp : HasCompactSupport (deriv a)
  nonneg : ∀ t, 0 ≤ a t
  le_one : ∀ t, a t ≤ 1

theorem Prof.bounds (p : Prof) : ∃ A : ℝ, 1 ≤ A ∧ (∀ t, |p.a t| ≤ A) ∧ (∀ t, |deriv p.a t| ≤ A) ∧ ∀ t, |deriv (deriv p.a) t| ≤ A := by
  have h1 : ContDiff ℝ ∞ (deriv p.a) := ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 p.smooth).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv p.a)) := ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 h1).2
  obtain ⟨A, hA⟩ := h1.continuous.bounded_above_of_compact_support p.supp
  obtain ⟨B, hB⟩ := h2.continuous.bounded_above_of_compact_support p.supp.deriv
  have hA0 := (norm_nonneg _).trans (hA 0)
  have hB0 := (norm_nonneg _).trans (hB 0)
  refine ⟨1 + A + B, by linarith, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [abs_of_nonneg (p.nonneg t)]; linarith [p.le_one t]
  · have := hA t; rw [Real.norm_eq_abs] at this; linarith
  · have := hB t; rw [Real.norm_eq_abs] at this; linarith

/-- The derivative of the smooth transition vanishes outside `[0, 1]`. -/
theorem supp_transition : HasCompactSupport (deriv Real.smoothTransition) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h | h
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with u hu using Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
    rw [this.deriv_eq]; simp
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with u hu using Real.smoothTransition.one_of_one_le (le_of_lt hu)
    rw [this.deriv_eq]; simp

/-- `1` to the right of `1`, `0` to the left of `0`. -/
def profR : Prof where
  a := Real.smoothTransition
  smooth := Real.smoothTransition.contDiff
  supp := supp_transition
  nonneg := Real.smoothTransition.nonneg
  le_one := Real.smoothTransition.le_one

/-- `1` to the left of `0`, `0` to the right of `1`. -/
def profL : Prof where
  a := fun t => 1 - Real.smoothTransition t
  smooth := contDiff_const.sub Real.smoothTransition.contDiff
  supp := by
    have : deriv (fun t => 1 - Real.smoothTransition t) = fun t => -deriv Real.smoothTransition t := by
      funext t; rw [deriv_const_sub]
    rw [this]; exact supp_transition.neg
  nonneg := fun t => by linarith [Real.smoothTransition.le_one t]
  le_one := fun t => by linarith [Real.smoothTransition.nonneg t]

/-- `1` on `[-1/2, 3/2]`, `0` outside `[-1, 2]`. -/
def profM : Prof where
  a := fun t => Real.smoothTransition (2 * t + 2) * Real.smoothTransition (4 - 2 * t)
  smooth := (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  supp := by
    have : HasCompactSupport fun t : ℝ => Real.smoothTransition (2 * t + 2) * Real.smoothTransition (4 - 2 * t) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 2)) fun t ht => ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 - 2 * t ≤ 0), mul_zero]
    exact this.deriv
  nonneg := fun t => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  le_one := fun t => mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

theorem profM_one {t : ℝ} (h1 : -(1 / 2) ≤ t) (h2 : t ≤ 3 / 2) : profM.a t = 1 := by
  show Real.smoothTransition (2 * t + 2) * Real.smoothTransition (4 - 2 * t) = 1
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem profM_zero {t : ℝ} (h : t < -1 ∨ 2 < t) : profM.a t = 0 := by
  show Real.smoothTransition (2 * t + 2) * Real.smoothTransition (4 - 2 * t) = 0
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 - 2 * t ≤ 0), mul_zero]

/-- `a(x_i - s) χₙ(x)`. -/
def strip (p : Prof) (i : Fin 2) (s : ℝ) (n : ℕ) : TestFun 2 where
  f := fun x => p.a (x i - s) * (chi n).f x
  smooth := (p.smooth.comp ((contDiff_euclidean.1 contDiff_id i).sub contDiff_const)).mul (chi n).smooth
  supp := (chi n).supp.mul_left

theorem fderiv_strip {a b : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (b t) t) (g : TestFun 2) (i j : Fin 2) (s : ℝ) (x : R2) :
    DifferentiableAt ℝ (fun x : R2 => a (x i - s) * g.f x) x ∧ fderiv ℝ (fun x : R2 => a (x i - s) * g.f x) x (ev j) =
      b (x i - s) * (if j = i then 1 else 0) * g.f x + a (x i - s) * (g.pd j).f x := by
  have h1 : HasFDerivAt (fun x : R2 => x i - s) (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt.sub_const s
  have h2 := (ha (x i - s)).comp_hasFDerivAt x h1
  have h3 := (g.smooth.differentiable (by simp) x).hasFDerivAt
  have h4 := h2.mul h3
  refine ⟨h4.differentiableAt, ?_⟩
  have h5 : fderiv ℝ (fun x : R2 => a (x i - s) * g.f x) x = _ := h4.fderiv
  rw [h5]
  have h6 : (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) (ev j) = if j = i then 1 else 0 := by
    show (ev j : R2) i = _
    simp [ev, EuclideanSpace.single_apply, eq_comm]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp]
  rw [h6]
  show a (x i - s) * (g.pd j).f x + _ = _
  ring

/-- Uniform bounds for the strip cutoffs. -/
theorem strip_bounds (p : Prof) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (i : Fin 2) (s : ℝ) (n : ℕ), (∀ x, |(strip p i s n).f x| ≤ C) ∧
    (∀ j x, |((strip p i s n).pd j).f x| ≤ C) ∧ ∀ j x, |(((strip p i s n).pd j).pd j).f x| ≤ C := by
  obtain ⟨A, hA1, h0, h1, h2⟩ := p.bounds
  obtain ⟨B, hB1, hb⟩ := chi_bounds
  have hd1 : ∀ t, HasDerivAt p.a (deriv p.a t) t := fun t => (p.smooth.differentiable (by simp) t).hasDerivAt
  have hs1 : ContDiff ℝ ∞ (deriv p.a) := ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 p.smooth).2
  have hd2 : ∀ t, HasDerivAt (deriv p.a) (deriv (deriv p.a) t) t := fun t => (hs1.differentiable (by simp) t).hasDerivAt
  have hAB : 1 ≤ A * B := by nlinarith
  refine ⟨4 * (A * B), by linarith, fun i s n => ?_⟩
  have hp : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hBn : B / ((n : ℝ) + 1) ≤ B := div_le_self (by linarith) hp
  have c0 : ∀ x, |(chi n : TestFun 2).f x| ≤ B := fun x => (abs_chi_le n x).trans hB1
  have c1 : ∀ j x, |((chi n : TestFun 2).pd j).f x| ≤ B := fun j x => ((hb n j).1 x).trans hBn
  have c2 : ∀ j x, |(((chi n : TestFun 2).pd j).pd j).f x| ≤ B := fun j x => ((hb n j).2 x).trans hBn
  have mulb : ∀ u v : ℝ, |u| ≤ A → |v| ≤ B → |u * v| ≤ A * B := fun u v hu hv => by
    rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) (by linarith)
  have mulb' : ∀ (u v : ℝ) (j : Fin 2), |u| ≤ A → |v| ≤ B → |u * (if j = i then 1 else 0) * v| ≤ A * B := fun u v j hu hv => by
    split_ifs
    · rw [mul_one]; exact mulb u v hu hv
    · rw [mul_zero, zero_mul, abs_zero]; linarith
  have e1 : ∀ j, ((strip p i s n).pd j).f = fun x =>
      deriv p.a (x i - s) * (if j = i then 1 else 0) * (chi n).f x + p.a (x i - s) * ((chi n).pd j).f x := fun j =>
    funext fun x => (fderiv_strip hd1 (chi n) i j s x).2
  refine ⟨fun x => ?_, fun j x => ?_, fun j x => ?_⟩
  · exact (mulb _ _ (h0 _) (c0 x)).trans (by linarith)
  · rw [e1]
    exact (abs_add_le _ _).trans (by linarith [mulb' _ _ j (h1 (x i - s)) (c0 x), mulb _ _ (h0 (x i - s)) (c1 j x)])
  · have d1 := fderiv_strip hd2 (chi n) i j s x
    have d2 := fderiv_strip hd1 ((chi n).pd j) i j s x
    have e2 : (fun x : R2 => deriv p.a (x i - s) * (if j = i then 1 else 0) * (chi n).f x + p.a (x i - s) * ((chi n).pd j).f x) =
        (fun x : R2 => (if j = i then 1 else 0 : ℝ) * (deriv p.a (x i - s) * (chi n).f x)) +
          fun x : R2 => p.a (x i - s) * ((chi n).pd j).f x := by
      funext x; simp only [Pi.add_apply]; ring
    show |fderiv ℝ ((strip p i s n).pd j).f x (ev j)| ≤ _
    rw [e1, e2, fderiv_add (d1.1.const_mul _) d2.1, fderiv_const_mul d1.1, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, d1.2, d2.2]
    have t1 := mulb' _ _ j (h2 (x i - s)) (c0 x)
    have t2 := mulb _ _ (h1 (x i - s)) (c1 j x)
    have t3 := mulb' _ _ j (h1 (x i - s)) (c1 j x)
    have t4 := mulb _ _ (h0 (x i - s)) (c2 j x)
    have t5 : |(if j = i then 1 else 0 : ℝ) * (deriv (deriv p.a) (x i - s) * (if j = i then 1 else 0) * (chi n).f x +
        deriv p.a (x i - s) * ((chi n).pd j).f x)| ≤ 2 * (A * B) := by
      rw [abs_mul]
      have h3 : |(if j = i then 1 else 0 : ℝ)| ≤ 1 := by split_ifs <;> simp
      calc _ ≤ 1 * (A * B + A * B) := mul_le_mul h3 ((abs_add_le _ _).trans (add_le_add t1 t2)) (abs_nonneg _) zero_le_one
        _ = _ := by ring
    exact (abs_add_le _ _).trans (by linarith [(abs_add_le (deriv p.a (x i - s) * (if j = i then 1 else 0) * ((chi n).pd j).f x)
      (p.a (x i - s) * (((chi n).pd j).pd j).f x)).trans (add_le_add t3 t4)])

/-- A test function that is constant near `x` has vanishing derivatives at `x`. -/
theorem pd_zero_of_const {g : TestFun 2} {x : R2} {c : ℝ} (h : g.f =ᶠ[𝓝 x] fun _ => c) (j : Fin 2) :
    (g.pd j).f x = 0 ∧ ((g.pd j).pd j).f x = 0 := by
  have h1 : (g.pd j).f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h.eventually_nhds] with y hy
    show fderiv ℝ g.f y (ev j) = 0
    rw [Filter.EventuallyEq.fderiv_eq hy]; simp
  refine ⟨h1.self_of_nhds, ?_⟩
  show fderiv ℝ (g.pd j).f x (ev j) = 0
  rw [h1.fderiv_eq]; simp

end ReyesMath.GC134
