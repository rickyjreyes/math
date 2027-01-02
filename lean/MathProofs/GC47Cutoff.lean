import MathProofs.FourierShellL2
import MathProofs.SpectralConcentration
import MathProofs.WholeSpaceMinimizers

/-!
# Multiplying an `H²` function by a cutoff

`exists_cut`: with `χₙ(x) = χ(x/(n+1))`, the product `χₙ u` is in `H²(ℝ^d)` and
`‖Δ(χₙ u) - χₙ Δu‖ ≤ C/(n+1) · (‖u‖ + Σ‖∂ᵢu‖)` with `C` independent of `n` and `u`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC47
open Sobolev SpectralConc

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- Smooth functions with compact support. -/
structure TestFun (d : ℕ) where
  f : EuclideanSpace ℝ (Fin d) → ℝ
  smooth : ContDiff ℝ ∞ f
  supp : HasCompactSupport f

namespace TestFun

theorem bounded (g : TestFun d) : ∃ C, 0 ≤ C ∧ ∀ x, |g.f x| ≤ C := by
  obtain ⟨C, hC⟩ := g.smooth.continuous.bounded_above_of_compact_support g.supp
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- `∂ᵢ g`. -/
def pd (g : TestFun d) (i : Fin d) : TestFun d where
  f := fun x => fderiv ℝ g.f x (ev i)
  smooth := (g.smooth.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  supp := g.supp.fderiv_apply (𝕜 := ℝ) (ev i)

/-- `g(c x)`. -/
def dilate (g : TestFun d) (c : ℝ) (hc : c ≠ 0) : TestFun d where
  f := fun x => g.f (c • x)
  smooth := g.smooth.comp (contDiff_id.const_smul c)
  supp := g.supp.comp_smul hc

theorem pd_dilate (g : TestFun d) (c : ℝ) (hc : c ≠ 0) (i : Fin d) (x : Rd) :
    ((g.dilate c hc).pd i).f x = c * (g.pd i).f (c • x) := by
  show fderiv ℝ (fun x => g.f (c • x)) x (ev i) = c * fderiv ℝ g.f (c • x) (ev i)
  rw [fderiv_comp_smul]
  simp

theorem pd_pd_dilate (g : TestFun d) (c : ℝ) (hc : c ≠ 0) (i : Fin d) (x : Rd) :
    (((g.dilate c hc).pd i).pd i).f x = c ^ 2 * ((g.pd i).pd i).f (c • x) := by
  show fderiv ℝ ((g.dilate c hc).pd i).f x (ev i) = _
  have h : ((g.dilate c hc).pd i).f = fun x => c * (g.pd i).f (c • x) :=
    funext (pd_dilate g c hc i)
  have hd : DifferentiableAt ℝ (fun x => (g.pd i).f (c • x)) x :=
    ((g.pd i).smooth.comp (contDiff_id.const_smul c)).differentiable (by simp) x
  rw [h, fderiv_const_mul hd, fderiv_comp_smul]
  show c * (c * fderiv ℝ (g.pd i).f (c • x) (ev i)) = c ^ 2 * fderiv ℝ (g.pd i).f (c • x) (ev i)
  ring

/-- Multiplication on `L²`. -/
theorem exists_mul (g : TestFun d) : ∃ T : L2 d →L[ℂ] L2 d,
    (∀ u, (T u : Rd → ℂ) =ᵐ[volume] fun x => (g.f x : ℂ) * u x) ∧
    ∀ C, (∀ x, |g.f x| ≤ C) → ∀ u, ‖T u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, _, hC⟩ := g.bounded
  have hm : AEStronglyMeasurable (fun x => (g.f x : ℂ)) volume :=
    (Complex.continuous_ofReal.comp g.smooth.continuous).aestronglyMeasurable
  have hC' : ∀ x, ‖(g.f x : ℂ)‖ ≤ C := fun x => by
    rw [Complex.norm_real]; exact hC x
  refine ⟨mulL2 _ hm hC', coeFn_mulL2 hm hC', fun C' h u => ?_⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_mulL2 hm hC' u] with x hx
  rw [hx, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

/-- Multiplication on `L²`. -/
def mul (g : TestFun d) : L2 d →L[ℂ] L2 d := g.exists_mul.choose

theorem coeFn_mul (g : TestFun d) (u : L2 d) :
    (g.mul u : Rd → ℂ) =ᵐ[volume] fun x => (g.f x : ℂ) * u x := g.exists_mul.choose_spec.1 u

theorem norm_mul_le (g : TestFun d) {C : ℝ} (hC : ∀ x, |g.f x| ≤ C) (u : L2 d) :
    ‖g.mul u‖ ≤ C * ‖u‖ := g.exists_mul.choose_spec.2 C hC u

/-- Multiplication on Schwartz functions. -/
def mulS (g : TestFun d) (φ : SchwartzMap Rd ℂ) : SchwartzMap Rd ℂ :=
  schwartzOfCompact (fun x => (g.f x : ℂ) * φ x)
    ((Complex.ofRealCLM.contDiff.comp g.smooth).mul (φ.smooth ⊤))
    ((g.supp.comp_left Complex.ofReal_zero).mul_right)

theorem mulS_apply (g : TestFun d) (φ : SchwartzMap Rd ℂ) (x : Rd) :
    g.mulS φ x = (g.f x : ℂ) * φ x := rfl

theorem toL2_mulS (g : TestFun d) (φ : SchwartzMap Rd ℂ) : toL2 (g.mulS φ) = g.mul (toL2 φ) := by
  apply Lp.ext
  filter_upwards [coeFn_toL2 (g.mulS φ), g.coeFn_mul (toL2 φ), coeFn_toL2 φ] with x h1 h2 h3
  rw [h1, h2, h3, mulS_apply]

theorem dS_mulS (g : TestFun d) (i : Fin d) (φ : SchwartzMap Rd ℂ) :
    dS i (g.mulS φ) = g.mulS (dS i φ) + (g.pd i).mulS φ := by
  ext x
  rw [dS_apply, SchwartzMap.add_apply, mulS_apply, mulS_apply, dS_apply]
  have h1 : HasFDerivAt (fun x => (g.f x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ g.f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (g.smooth.differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (⇑φ) (fderiv ℝ (⇑φ) x) x := φ.differentiableAt.hasFDerivAt
  have h3 : HasFDerivAt (⇑(g.mulS φ)) _ x := h1.mul h2
  rw [h3.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, pd]
  ring

theorem lapS_mulS (g : TestFun d) (φ : SchwartzMap Rd ℂ) :
    lapS (g.mulS φ) = g.mulS (lapS φ) +
      ∑ i, ((2 : ℂ) • (g.pd i).mulS (dS i φ) + ((g.pd i).pd i).mulS φ) := by
  have hadd : ∀ (g : TestFun d) (φ ψ : SchwartzMap Rd ℂ), g.mulS (φ + ψ) = g.mulS φ + g.mulS ψ := by
    intro g φ ψ
    ext x
    simp only [mulS_apply, SchwartzMap.add_apply]; ring
  have hsum : ∀ (s : Finset (Fin d)) (F : Fin d → SchwartzMap Rd ℂ),
      g.mulS (∑ i ∈ s, F i) = ∑ i ∈ s, g.mulS (F i) := by
    intro s F
    classical
    induction s using Finset.induction_on with
    | empty => ext x; simp [mulS_apply]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  have hl : ∀ ψ : SchwartzMap Rd ℂ, lapS ψ = ∑ i, dS i (dS i ψ) := fun ψ => by
    simp [lapS, ContinuousLinearMap.sum_apply]
  rw [hl, hl, hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dS_mulS, map_add, dS_mulS, dS_mulS, two_smul]
  abel

/-- The product `g u` in `H²`. -/
def mulH (g : TestFun d) (U : H2 d) : H2 d where
  val := g.mul U.val
  grad := fun i => g.mul (U.grad i) + (g.pd i).mul U.val
  lap := g.mul U.lap + ∑ i, ((2 : ℂ) • (g.pd i).mul (U.grad i) + ((g.pd i).pd i).mul U.val)
  approx := by
    obtain ⟨φ, h0, h1, h2⟩ := U.approx
    have hc : ∀ g : TestFun d, ∀ {F : ℕ → L2 d} {u : L2 d}, Tendsto F atTop (𝓝 u) →
        Tendsto (fun n => g.mul (F n)) atTop (𝓝 (g.mul u)) := fun g _ u h =>
      (g.mul.continuous.tendsto u).comp h
    refine ⟨fun n => g.mulS (φ n), ?_, fun i => ?_, ?_⟩
    · simp_rw [toL2_mulS]; exact hc g h0
    · simp_rw [dS_mulS, map_add, toL2_mulS]
      exact (hc g (h1 i)).add (hc _ h0)
    · simp_rw [lapS_mulS, map_add, map_sum, map_add, map_smul, toL2_mulS]
      exact (hc g h2).add (tendsto_finset_sum _ fun i _ =>
        ((hc _ (h1 i)).const_smul _).add (hc _ h0))

end TestFun

/-- The cutoff `χ(x/(n+1))`. -/
def chi (n : ℕ) : TestFun d :=
  (⟨bumpχ d, (bumpχ d).contDiff, (bumpχ d).hasCompactSupport⟩ : TestFun d).dilate
    ((n : ℝ) + 1)⁻¹ (inv_ne_zero (by positivity))

theorem chi_eq_one {n : ℕ} {x : Rd} (hx : ‖x‖ ≤ n + 1) : (chi n).f x = 1 := cutN_eq_one hx
theorem chi_nonneg (n : ℕ) (x : Rd) : 0 ≤ (chi n).f x := cutN_nonneg n x
theorem chi_le_one (n : ℕ) (x : Rd) : (chi n).f x ≤ 1 := cutN_le_one n x

theorem chi_eq_zero {n : ℕ} {x : Rd} (hx : 2 * ((n : ℝ) + 1) ≤ ‖x‖) : (chi n).f x = 0 := by
  have hp : (0 : ℝ) < n + 1 := by positivity
  apply (bumpχ d).zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp)]
  show 2 ≤ ((n : ℝ) + 1)⁻¹ * ‖x‖
  rw [← div_eq_inv_mul, le_div_iff₀ hp]
  exact hx

/-- **Cutoff estimate.** -/
theorem exists_cut : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) (U : H2 d),
    ‖((chi n).mulH U).lap - (chi n).mul U.lap‖ ≤ C / (n + 1) * (‖U.val‖ + ∑ i, ‖U.grad i‖) := by
  obtain ⟨g, hg⟩ : ∃ g : TestFun d, g =
    ⟨bumpχ d, (bumpχ d).contDiff, (bumpχ d).hasCompactSupport⟩ := ⟨_, rfl⟩
  choose A hA0 hA using fun i => (g.pd i).bounded
  choose B hB0 hB using fun i => ((g.pd i).pd i).bounded
  refine ⟨∑ i, (2 * A i + B i), Finset.sum_nonneg fun i _ => by linarith [hA0 i, hB0 i],
    fun n U => ?_⟩
  have hp : (0 : ℝ) < n + 1 := by positivity
  have hn1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have hi0 : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.2 hp
  have h1 : ∀ i x, |((chi n).pd i).f x| ≤ A i / (n + 1) := fun i x => by
    have : ((chi n).pd i).f x = ((n : ℝ) + 1)⁻¹ * (g.pd i).f (((n : ℝ) + 1)⁻¹ • x) := by
      rw [hg]; exact TestFun.pd_dilate _ _ _ i x
    rw [this, abs_mul, abs_of_pos hi0, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hA i _) hi0.le
  have h2 : ∀ i x, |(((chi n).pd i).pd i).f x| ≤ B i / (n + 1) := fun i x => by
    have : (((chi n).pd i).pd i).f x =
        (((n : ℝ) + 1)⁻¹) ^ 2 * ((g.pd i).pd i).f (((n : ℝ) + 1)⁻¹ • x) := by
      rw [hg]; exact TestFun.pd_pd_dilate _ _ _ i x
    rw [this, abs_mul, abs_of_pos (by positivity), div_eq_inv_mul]
    exact mul_le_mul (by nlinarith) (hB i _) (abs_nonneg _) hi0.le
  have he : ((chi n).mulH U).lap - (chi n).mul U.lap =
      ∑ i, ((2 : ℂ) • ((chi n).pd i).mul (U.grad i) + (((chi n).pd i).pd i).mul U.val) := by
    show (chi n).mul U.lap + _ - (chi n).mul U.lap = _
    rw [add_sub_cancel_left]
  obtain ⟨N, hN⟩ : ∃ N, N = ‖U.val‖ + ∑ i, ‖U.grad i‖ := ⟨_, rfl⟩
  have hN1 : ‖U.val‖ ≤ N := by
    rw [hN]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hN2 : ∀ i, ‖U.grad i‖ ≤ N := fun i => by
    have := Finset.single_le_sum (f := fun j => ‖U.grad j‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i)
    rw [hN]; linarith [norm_nonneg U.val]
  rw [he, ← hN, Finset.sum_div, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_add_le _ _).trans ?_
  have h3 := TestFun.norm_mul_le _ (h1 i) (U.grad i)
  have h4 := TestFun.norm_mul_le _ (h2 i) U.val
  have h5 : A i / (n + 1) * ‖U.grad i‖ ≤ A i / (n + 1) * N :=
    mul_le_mul_of_nonneg_left (hN2 i) (div_nonneg (hA0 i) hp.le)
  have h6 : B i / (n + 1) * ‖U.val‖ ≤ B i / (n + 1) * N :=
    mul_le_mul_of_nonneg_left hN1 (div_nonneg (hB0 i) hp.le)
  rw [norm_smul, Complex.norm_ofNat]
  calc 2 * ‖((chi n).pd i).mul (U.grad i)‖ + ‖(((chi n).pd i).pd i).mul U.val‖
      ≤ 2 * (A i / (n + 1) * N) + B i / (n + 1) * N := by linarith
    _ = (2 * A i + B i) / (n + 1) * N := by ring

end ReyesMath.GC47
