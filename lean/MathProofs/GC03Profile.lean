import MathProofs.GC03Relative

/-!
# The explicit profile

`w(τ) = φ exp(-iγτψ)` solves `i w' = γ ψ w`, where `ψ = φ^{s-1}`.  Its derivatives grow
polynomially in `τ`, and a fixed part of its mass sits at frequencies above `c τ`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The phase factor `exp(-iγτψ)`. -/
def ph (γ : ℝ) (ψ : SchwartzMap Rd ℂ) (τ : ℝ) (x : Rd) : ℂ := cexp (-I * (γ * τ : ℝ) * ψ x)

theorem contDiff_ph (γ : ℝ) (ψ : SchwartzMap Rd ℂ) (τ : ℝ) : ContDiff ℝ ∞ (ph γ ψ τ) :=
  (contDiff_const.mul (ψ.smooth ⊤)).cexp

theorem norm_ph {γ : ℝ} {ψ : SchwartzMap Rd ℂ} (hψ : ∀ x, conj (ψ x) = ψ x) (τ : ℝ) (x : Rd) :
    ‖ph γ ψ τ x‖ = 1 := by
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (hψ x)
  rw [ph, hr, show -I * ((γ * τ : ℝ) : ℂ) * (r : ℂ) = ((-(γ * τ * r) : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- `g exp(-iγτψ)` as a test function. -/
def ex (γ : ℝ) (ψ : SchwartzMap Rd ℂ) (g : SchwartzMap Rd ℂ) (hg : HasCompactSupport g) (τ : ℝ) :
    SchwartzMap Rd ℂ :=
  schwartzOfCompact (fun x => g x * ph γ ψ τ x) ((g.smooth ⊤).mul (contDiff_ph γ ψ τ)) hg.mul_right

theorem ex_apply (γ : ℝ) (ψ g : SchwartzMap Rd ℂ) (hg : HasCompactSupport g) (τ : ℝ) (x : Rd) :
    ex γ ψ g hg τ x = g x * ph γ ψ τ x := rfl

theorem norm_toL2_ex {γ : ℝ} {ψ : SchwartzMap Rd ℂ} (hψ : ∀ x, conj (ψ x) = ψ x)
    (g : SchwartzMap Rd ℂ) (hg : HasCompactSupport g) (τ : ℝ) :
    ‖toL2 (ex γ ψ g hg τ)‖ = ‖toL2 g‖ := by
  have h : ‖toL2 (ex γ ψ g hg τ)‖ ^ 2 = ‖toL2 g‖ ^ 2 := by
    rw [SpectralConc.norm_sq_L2, SpectralConc.norm_sq_L2]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toL2 (ex γ ψ g hg τ), coeFn_toL2 g] with x h1 h2
    rw [h1, h2, ex_apply, norm_mul, norm_ph hψ, mul_one]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem cs_dS (i : Fin d) {g : SchwartzMap Rd ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (dS i g) := by
  have h1 := hg.fderiv (𝕜 := ℝ)
  exact h1.comp_left (g := fun L : Rd →L[ℝ] ℂ => L (ev i)) rfl

/-- Products of test functions. -/
def mulT (f g : SchwartzMap Rd ℂ) (hg : HasCompactSupport g) : SchwartzMap Rd ℂ :=
  schwartzOfCompact (fun x => f x * g x) ((f.smooth ⊤).mul (g.smooth ⊤)) hg.mul_left

theorem cs_mulT (f g : SchwartzMap Rd ℂ) (hg : HasCompactSupport g) :
    HasCompactSupport (mulT f g hg) := hg.mul_left

/-- Derivatives of `g exp(-iγτψ)`. -/
theorem dS_ex (i : Fin d) (γ : ℝ) (ψ g : SchwartzMap Rd ℂ) (hg : HasCompactSupport g) (τ : ℝ) :
    dS i (ex γ ψ g hg τ) = ex γ ψ (dS i g) (cs_dS i hg) τ +
      (τ : ℂ) • ((-I * γ : ℂ) • ex γ ψ (mulT (dS i ψ) g hg) (cs_mulT _ _ hg) τ) := by
  ext x
  rw [SchwartzMap.add_apply, SchwartzMap.smul_apply, SchwartzMap.smul_apply, ex_apply, ex_apply,
    dS_apply]
  have h1 : HasFDerivAt (ph γ ψ τ) ((ph γ ψ τ x) • ((-I * (γ * τ : ℝ) : ℂ) • fderiv ℝ ψ x)) x :=
    (((ψ.differentiable x).hasFDerivAt).const_mul (-I * (γ * τ : ℝ) : ℂ)).cexp
  have h2 := ((g.differentiable x).hasFDerivAt).mul h1
  have h3 : fderiv ℝ (⇑(ex γ ψ g hg τ)) x = _ := h2.fderiv
  rw [h3]
  have h4 : mulT (dS i ψ) g hg x = fderiv ℝ ψ x (ev i) * g x := rfl
  rw [h4, dS_apply]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  push_cast; ring

/-- Families of test functions of polynomial growth in `τ`. -/
inductive PG (γ : ℝ) (ψ : SchwartzMap Rd ℂ) : ℕ → (ℝ → SchwartzMap Rd ℂ) → Prop
  | base (g : SchwartzMap Rd ℂ) (hg : HasCompactSupport g) (n : ℕ) : PG γ ψ n (ex γ ψ g hg)
  | add {n G H} : PG γ ψ n G → PG γ ψ n H → PG γ ψ n (fun τ => G τ + H τ)
  | smul {n G} (c : ℂ) : PG γ ψ n G → PG γ ψ n (fun τ => c • G τ)
  | time {n G} : PG γ ψ n G → PG γ ψ (n + 1) (fun τ => (τ : ℂ) • G τ)
  | zero (n : ℕ) : PG γ ψ n (fun _ => 0)

theorem PG.succ {γ : ℝ} {ψ : SchwartzMap Rd ℂ} {n : ℕ} {G : ℝ → SchwartzMap Rd ℂ}
    (h : PG γ ψ n G) : PG γ ψ (n + 1) G := by
  induction h with
  | base g hg n => exact .base g hg _
  | add _ _ h1 h2 => exact .add h1 h2
  | smul c _ h => exact .smul c h
  | time _ h => exact .time h
  | zero n => exact .zero _

theorem PG.dS {γ : ℝ} {ψ : SchwartzMap Rd ℂ} {n : ℕ} {G : ℝ → SchwartzMap Rd ℂ} (i : Fin d)
    (h : PG γ ψ n G) : PG γ ψ (n + 1) (fun τ => Sobolev.dS i (G τ)) := by
  induction h with
  | base g hg n =>
    simp only [dS_ex]
    exact .add (.base _ _ _) (.time (.smul _ (.base _ _ _)))
  | add _ _ h1 h2 => simp only [map_add]; exact .add h1 h2
  | smul c _ h => simp only [map_smul]; exact .smul c h
  | time _ h => simp only [map_smul]; exact .time h
  | zero n => simp only [map_zero]; exact .zero _

theorem PG.sum {γ : ℝ} {ψ : SchwartzMap Rd ℂ} {n : ℕ} {ι : Type*} (S : Finset ι)
    (G : ι → ℝ → SchwartzMap Rd ℂ) (h : ∀ i, PG γ ψ n (G i)) :
    PG γ ψ n (fun τ => ∑ i ∈ S, G i τ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero _
  | insert a S ha ih => simp only [Finset.sum_insert ha]; exact .add (h a) ih

theorem PG.lapS {γ : ℝ} {ψ : SchwartzMap Rd ℂ} {n : ℕ} {G : ℝ → SchwartzMap Rd ℂ}
    (h : PG γ ψ n G) : PG γ ψ (n + 2) (fun τ => Sobolev.lapS (G τ)) := by
  have e : ∀ f : SchwartzMap Rd ℂ, Sobolev.lapS f = ∑ i : Fin d, Sobolev.dS i (Sobolev.dS i f) :=
    fun f => by simp [Sobolev.lapS]
  simp only [e]
  exact PG.sum _ _ fun i => (h.dS i).dS i

theorem PG.iter {γ : ℝ} {ψ : SchwartzMap Rd ℂ} {n : ℕ} {G : ℝ → SchwartzMap Rd ℂ}
    (h : PG γ ψ n G) (p : ℕ) : PG γ ψ (n + 2 * p) (fun τ => (Sobolev.lapS^[p]) (G τ)) := by
  induction p with
  | zero => exact h
  | succ p ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.lapS

theorem PG.bound {γ : ℝ} {ψ : SchwartzMap Rd ℂ} (hψ : ∀ x, conj (ψ x) = ψ x) {n : ℕ}
    {G : ℝ → SchwartzMap Rd ℂ} (h : PG γ ψ n G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, 0 ≤ τ → ‖toL2 (G τ)‖ ≤ C * (1 + τ) ^ n := by
  induction h with
  | base g hg n =>
    refine ⟨‖toL2 g‖, norm_nonneg _, fun τ hτ => ?_⟩
    rw [norm_toL2_ex hψ]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith))
  | add _ _ h1 h2 =>
    obtain ⟨C₁, h1, h3⟩ := h1
    obtain ⟨C₂, h2, h4⟩ := h2
    refine ⟨C₁ + C₂, by positivity, fun τ hτ => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h3 τ hτ) (h4 τ hτ))
  | smul c _ h =>
    obtain ⟨C, h1, h2⟩ := h
    refine ⟨‖c‖ * C, by positivity, fun τ hτ => ?_⟩
    rw [map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 τ hτ) (norm_nonneg _)
  | @time n _ _ h =>
    obtain ⟨C, h1, h2⟩ := h
    refine ⟨C, h1, fun τ hτ => ?_⟩
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ, pow_succ]
    have h3 := h2 τ hτ
    have h4 : 0 ≤ C * (1 + τ) ^ n := by positivity
    calc τ * _ ≤ (1 + τ) * (C * (1 + τ) ^ n) :=
          mul_le_mul (by linarith) h3 (norm_nonneg _) (by linarith)
      _ = _ := by ring
  | zero n => exact ⟨0, le_rfl, fun τ hτ => by simp⟩

/-! ### The quadratic forms on test functions -/

theorem fS_iter (p : ℕ) (f : SchwartzMap Rd ℂ) (ξ : Rd) :
    fS ((Sobolev.lapS^[p]) f) ξ = (((-1) ^ p * freq ξ ^ (2 * p) : ℝ) : ℂ) * fS f ξ := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply', coe_fS, fourier_lapS, ← coe_fS, ih]
    have : qS ξ = freq ξ ^ 2 := by rw [qS, freq]; ring
    rw [this, show 2 * (p + 1) = 2 * p + 2 by ring, pow_add, pow_succ (-1 : ℝ)]
    push_cast; ring

theorem form_toL2 (p : ℕ) (u : L2 d) (f : SchwartzMap Rd ℂ) :
    form p u (toL2 f) = (-1) ^ p * inner ℂ (toL2 ((Sobolev.lapS^[p]) f)) u := by
  rw [← fourierL2.inner_map_map, L2.inner_def, form, ← integral_const_mul]
  refine integral_congr_ae ?_
  rw [fourierL2_toL2, fourierL2_toL2]
  filter_upwards [coeFn_toL2 (fS f), coeFn_toL2 (fS ((Sobolev.lapS^[p]) f))] with ξ h1 h2
  rw [h1, h2, fS_iter, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have h3 : ((-1 : ℂ)) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; simp
  push_cast
  linear_combination (-(freq ξ : ℂ) ^ (2 * p) * fourierL2 u ξ * conj (fS f ξ)) * h3

theorem norm_form_toL2_le (p : ℕ) (u : L2 d) (f : SchwartzMap Rd ℂ) :
    ‖form p u (toL2 f)‖ ≤ ‖u‖ * ‖toL2 ((Sobolev.lapS^[p]) f)‖ := by
  rw [form_toL2, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_comm ‖u‖]
  exact norm_inner_le_norm _ _

theorem form_self (p : ℕ) (u : L2 d) : form p u u = (Kin p u : ℂ) := by
  rw [form, Kin, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [RCLike.mul_conj]; push_cast; rfl

theorem Kin_toL2_le (p : ℕ) (f : SchwartzMap Rd ℂ) :
    Kin p (toL2 f) ≤ ‖toL2 f‖ * ‖toL2 ((Sobolev.lapS^[p]) f)‖ := by
  have h := norm_form_toL2_le p (toL2 f) f
  rwa [form_self, Complex.norm_real, Real.norm_of_nonneg (Kin_nonneg _ _)] at h

theorem norm_dS_le (i : Fin d) (f : SchwartzMap Rd ℂ) : ‖toL2 (Sobolev.dS i f)‖ ^ 2 ≤
    Kin 1 (toL2 f) := by
  have hk : Integrable fun ξ => freq ξ ^ (2 * 1) * ‖fourierL2 (toL2 f) ξ‖ ^ 2 :=
    (inX_toL2 1 one_lt_two f).kin
  rw [← fourierL2.norm_map, SpectralConc.norm_sq_L2, Kin]
  refine integral_mono_ae (integrable_norm_sq_L2 _) hk ?_
  rw [fourierL2_toL2, fourierL2_toL2]
  filter_upwards [coeFn_toL2 (fS f), coeFn_toL2 (fS (Sobolev.dS i f))] with ξ h1 h2
  rw [h1, h2, coe_fS, fourier_dS, ← coe_fS, norm_mul, mul_pow, mul_one]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h3 : ‖(2 * Real.pi * I * (ξ i : ℂ) : ℂ)‖ = 2 * Real.pi * |ξ i| := by
    simp [abs_of_pos Real.pi_pos]
  rw [h3, freq]
  have h4 : |ξ i| ≤ ‖ξ‖ := by simpa using EuclideanSpace.norm_eq ξ ▸
    (Real.abs_le_sqrt (by
      have := Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      simpa using this))
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h4 (by positivity)) 2

theorem Kin_two (f : SchwartzMap Rd ℂ) : Kin 2 (toL2 f) = ‖toL2 (Sobolev.lapS f)‖ ^ 2 := by
  rw [← fourierL2.norm_map, SpectralConc.norm_sq_L2, Kin]
  refine integral_congr_ae ?_
  rw [fourierL2_toL2, fourierL2_toL2]
  filter_upwards [coeFn_toL2 (fS f), coeFn_toL2 (fS (Sobolev.lapS f))] with ξ h1 h2
  have h3 := fS_iter 1 f ξ
  rw [Function.iterate_one] at h3
  rw [h1, h2, h3, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

end ReyesMath.GC03
