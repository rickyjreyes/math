import MathProofs.FourierMultiplierL2
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# GC12: persistence of a spectral gap in a Floquet fiber

For a periodic `u`, the linearization `-(1+Δ)² + μ - 3u² + 5u⁴` acts in the Floquet fiber `ξ` as
`fiber G ξ + V(u)` on `L²` of the period cell, where `fiber G ξ` is the diagonal operator with symbol
`-(1 - |ξ + G k|²)²`, `k ∈ ℤ²`, and `G` maps `ℤ²` onto the dual lattice.

* `gap_persists`: for a symmetric operator `A` whose resolvent set contains `(a, b)` and a bounded
  symmetric `B` with `‖B‖ ≤ δ`, the resolvent set of `A + B` contains `(a + δ, b - δ)`.
* `gc12`: a gap in a fixed fiber persists under **every** sufficiently small periodic perturbation,
  with an explicit admissible size.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ReyesMath.GC12
open FMult

/-! ### The abstract statement -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `A + B` on the domain of `A`. -/
def addB (A : E →ₗ.[ℂ] E) (B : E →L[ℂ] E) : E →ₗ.[ℂ] E where
  domain := A.domain
  toFun := A.toFun + B.toLinearMap.comp A.domain.subtype

theorem addB_apply (A : E →ₗ.[ℂ] E) (B : E →L[ℂ] E) (u : A.domain) :
    addB A B u = A u + B (u : E) := rfl

/-- Symmetry of a partially defined operator. -/
def Symm (A : E →ₗ.[ℂ] E) : Prop :=
  ∀ u v : A.domain, inner ℂ (A u) (v : E) = inner ℂ (u : E) (A v)

theorem Symm.addB {A : E →ₗ.[ℂ] E} (hA : Symm A) {B : E →L[ℂ] E}
    (hB : ∀ u v, inner ℂ (B u) v = inner ℂ u (B v)) : Symm (addB A B) := fun u v => by
  show inner ℂ (A u + B (u : E)) (v : E) = inner ℂ (u : E) (A v + B (v : E))
  rw [inner_add_left, inner_add_right, hA u v, hB]

/-- The resolvent of a symmetric operator in a real gap has norm at most `1/r`, where `r` is a lower
bound for the distance to the ends of the gap. -/
theorem resolvent_bound {A : E →ₗ.[ℂ] E} (hA : Symm A) {a b : ℝ}
    (hgap : ∀ s : ℝ, a < s → s < b → IsResolvent A s) {lam r : ℝ} (hr : 0 < r) (h1 : a + r ≤ lam)
    (h2 : lam ≤ b - r) :
    ∃ R : E →L[ℂ] E, ∃ hR : ∀ f, R f ∈ A.domain,
      (∀ f, (lam : ℂ) • R f - A ⟨R f, hR f⟩ = f) ∧
      (∀ u : A.domain, R ((lam : ℂ) • (u : E) - A u) = u) ∧ ‖R‖ ≤ 1 / r := by
  obtain ⟨R, hR, h3, h4⟩ := hgap lam (by linarith) (by linarith)
  refine ⟨R, hR, h3, h4, ?_⟩
  have hsa : IsSelfAdjoint R := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro f g
    show inner ℂ (R f) g = inner ℂ f (R g)
    have h5 : inner ℂ (R f) ((lam : ℂ) • R g - A ⟨R g, hR g⟩) =
        inner ℂ ((lam : ℂ) • R f - A ⟨R f, hR f⟩) (R g) := by
      have h6 := hA ⟨R f, hR f⟩ ⟨R g, hR g⟩
      simp only at h6
      rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
        h6]
    rwa [h3, h3] at h5
  -- real points of modulus `> 1/r` are not in the spectrum of `R`
  have hspec : ∀ w ∈ spectrum ℂ R, ‖w‖ ≤ 1 / r := by
    intro w hw
    by_contra hcon
    rw [not_le] at hcon
    have hwr := hsa.mem_spectrum_eq_re hw
    obtain ⟨t, ht⟩ : ∃ t, t = w.re := ⟨_, rfl⟩
    rw [← ht] at hwr
    have hnt : 1 / r < |t| := by rw [hwr, Complex.norm_real] at hcon; exact hcon
    have ht0 : t ≠ 0 := fun h => by
      rw [h, abs_zero] at hnt
      exact absurd hnt (not_lt.2 (by positivity))
    have hti : |t⁻¹| < r := by
      rw [abs_inv, inv_lt_comm₀ (abs_pos.2 ht0) hr, ← one_div]; exact hnt
    obtain ⟨h5, h6⟩ := abs_lt.1 hti
    obtain ⟨R', hR', h7, h8⟩ := hgap (lam - t⁻¹) (by linarith) (by linarith)
    refine hw ?_
    have hT : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    -- the inverse of `t - R` is `t⁻¹ + t⁻² R'`
    have hinv1 : ∀ f, (t : ℂ) • R' f - R (R' f) = (t : ℂ) • R f := by
      intro f
      have h9 := h7 f
      have h10 := h4 ⟨R' f, hR' f⟩
      simp only at h10
      have h11 : (lam : ℂ) • R' f - A ⟨R' f, hR' f⟩ = f + (t : ℂ)⁻¹ • R' f := by
        have h12 : ((lam - t⁻¹ : ℝ) : ℂ) • R' f = (lam : ℂ) • R' f - (t : ℂ)⁻¹ • R' f := by
          push_cast; rw [sub_smul]
        rw [h12, sub_right_comm] at h9
        exact sub_eq_iff_eq_add.1 h9
      rw [h11, map_add, map_smul] at h10
      have h13 : (t : ℂ) • R' f = (t : ℂ) • R f + R (R' f) := by
        conv_lhs => rw [← h10]
        rw [smul_add, smul_smul, mul_inv_cancel₀ hT, one_smul]
      rw [h13]; abel
    have hinv2 : ∀ f, (t : ℂ) • R' f - R' (R f) = (t : ℂ) • R f := by
      intro f
      have h9 := h3 f
      have h10 := h8 ⟨R f, hR f⟩
      simp only at h10
      have h11 : ((lam - t⁻¹ : ℝ) : ℂ) • R f - A ⟨R f, hR f⟩ = f - (t : ℂ)⁻¹ • R f := by
        have h12 : ((lam - t⁻¹ : ℝ) : ℂ) • R f = (lam : ℂ) • R f - (t : ℂ)⁻¹ • R f := by
          push_cast; rw [sub_smul]
        rw [h12, sub_right_comm, h9]
      rw [h11, map_sub, map_smul] at h10
      have h13 : (t : ℂ) • R f = (t : ℂ) • R' f - R' (R f) := by
        conv_lhs => rw [← h10]
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hT, one_smul]
      rw [h13]
    have e1 : ∀ f, (algebraMap ℂ (E →L[ℂ] E) t - R) f = (t : ℂ) • f - R f := fun f => by
      simp [Algebra.algebraMap_eq_smul_one]
    have e2 : ∀ f, (t : ℂ)⁻¹ • ((t : ℂ) • f - R f) + ((t : ℂ)⁻¹ * (t : ℂ)⁻¹) • (t : ℂ) • R f = f := by
      intro f
      rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hT, one_smul, mul_assoc,
        inv_mul_cancel₀ hT, mul_one, sub_add_cancel]
    rw [spectrum.mem_resolventSet_iff, hwr]
    refine ⟨⟨algebraMap ℂ (E →L[ℂ] E) t - R,
      (t : ℂ)⁻¹ • (1 : E →L[ℂ] E) + ((t : ℂ)⁻¹ * (t : ℂ)⁻¹) • R', ?_, ?_⟩, rfl⟩
    · ext f
      show (algebraMap ℂ (E →L[ℂ] E) t - R) ((t : ℂ)⁻¹ • f + ((t : ℂ)⁻¹ * (t : ℂ)⁻¹) • R' f) = f
      have h9 : (t : ℂ) • ((t : ℂ)⁻¹ • f + ((t : ℂ)⁻¹ * (t : ℂ)⁻¹) • R' f) -
          ((t : ℂ)⁻¹ • R f + ((t : ℂ)⁻¹ * (t : ℂ)⁻¹) • R (R' f)) =
          (t : ℂ)⁻¹ • ((t : ℂ) • f - R f) + ((t : ℂ)⁻¹ * (t : ℂ)⁻¹) • ((t : ℂ) • R' f - R (R' f)) := by
        module
      rw [e1, map_add, map_smul, map_smul, h9, hinv1 f, e2]
    · ext f
      show (t : ℂ)⁻¹ • ((algebraMap ℂ (E →L[ℂ] E) t - R) f) +
        ((t : ℂ)⁻¹ * (t : ℂ)⁻¹) • R' ((algebraMap ℂ (E →L[ℂ] E) t - R) f) = f
      rw [e1, map_sub, map_smul, hinv2, e2]
  have hrad : spectralRadius ℂ R ≤ ENNReal.ofReal (1 / r) :=
    iSup₂_le fun w hw => by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
      exact ENNReal.ofReal_le_ofReal (hspec w hw)
  rw [hsa.spectralRadius_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hrad
  exact hrad

/-- **Gap persistence.** -/
theorem gap_persists {A : E →ₗ.[ℂ] E} (hA : Symm A) {B : E →L[ℂ] E} {a b δ : ℝ}
    (hgap : ∀ s : ℝ, a < s → s < b → IsResolvent A s) (hB : ‖B‖ ≤ δ) {lam : ℝ}
    (h1 : a + δ < lam) (h2 : lam < b - δ) : IsResolvent (addB A B) lam := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hB
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r, δ < r ∧ a + r ≤ lam ∧ lam ≤ b - r :=
    ⟨min (lam - a) (b - lam), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (lam - a) (b - lam)], by linarith [min_le_right (lam - a) (b - lam)]⟩
  have hr0 : 0 < r := hδ.trans_lt hr
  obtain ⟨R, hR, h3, h4, h5⟩ := resolvent_bound hA hgap hr0 hr1 hr2
  have hsmall : ‖B * R‖ < 1 := by
    calc ‖B * R‖ ≤ ‖B‖ * ‖R‖ := norm_mul_le _ _
      _ ≤ δ * (1 / r) := mul_le_mul hB h5 (norm_nonneg _) hδ
      _ < 1 := by rw [mul_one_div, div_lt_one hr0]; exact hr
  obtain ⟨N, hN⟩ : ∃ N : (E →L[ℂ] E)ˣ, (N : E →L[ℂ] E) = 1 - B * R :=
    ⟨Units.oneSub (B * R) hsmall, rfl⟩
  have hN1 : ∀ f, (↑N⁻¹ : E →L[ℂ] E) f - B (R ((↑N⁻¹ : E →L[ℂ] E) f)) = f := fun f => by
    have := congrArg (fun T : E →L[ℂ] E => T f) N.mul_inv
    rw [hN] at this
    simpa using this
  have hN2 : ∀ f, (↑N⁻¹ : E →L[ℂ] E) (f - B (R f)) = f := fun f => by
    have := congrArg (fun T : E →L[ℂ] E => T f) N.inv_mul
    rw [hN] at this
    simpa using this
  refine ⟨R * ↑N⁻¹, fun f => hR _, fun f => ?_, fun u => ?_⟩
  · show (lam : ℂ) • R ((↑N⁻¹ : E →L[ℂ] E) f) - (A ⟨R ((↑N⁻¹ : E →L[ℂ] E) f), hR _⟩ +
      B (R ((↑N⁻¹ : E →L[ℂ] E) f))) = f
    rw [← sub_sub, h3, hN1]
  · show R ((↑N⁻¹ : E →L[ℂ] E) ((lam : ℂ) • (u : E) - (A u + B (u : E)))) = u
    obtain ⟨g, hg⟩ : ∃ g, g = (lam : ℂ) • (u : E) - A u := ⟨_, rfl⟩
    have hRg : R g = u := by rw [hg]; exact h4 u
    rw [← sub_sub, ← hg, ← hRg, hN2]

end Abstract

/-! ### Diagonal operators -/

section Diagonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}

theorem repr_add (b : HilbertBasis ι ℂ E) (f g : E) (i : ι) :
    b.repr (f + g) i = b.repr f i + b.repr g i := by rw [map_add]; rfl

theorem repr_smul (b : HilbertBasis ι ℂ E) (c : ℂ) (f : E) (i : ι) :
    b.repr (c • f) i = c * b.repr f i := by rw [map_smul]; rfl

theorem repr_ext (b : HilbertBasis ι ℂ E) {f g : E} (h : ∀ i, b.repr f i = b.repr g i) : f = g :=
  b.repr.injective (lp.ext (funext h))

/-- The domain `{f | (pᵢ fᵢ) ∈ ℓ²}`. -/
def diagDom (b : HilbertBasis ι ℂ E) (p : ι → ℝ) : Submodule ℂ E where
  carrier := {f | Memℓp (fun i => (p i : ℂ) * b.repr f i) 2}
  add_mem' := fun {f g} hf hg => by
    have h : (fun i => (p i : ℂ) * b.repr (f + g) i) =
        (fun i => (p i : ℂ) * b.repr f i) + fun i => (p i : ℂ) * b.repr g i :=
      funext fun i => by rw [repr_add, mul_add]; rfl
    show Memℓp _ 2
    rw [h]; exact Memℓp.add hf hg
  zero_mem' := by
    have h : (fun i => (p i : ℂ) * b.repr 0 i) = fun _ : ι => (0 : ℂ) :=
      funext fun i => by rw [map_zero]; exact mul_zero _
    show Memℓp _ 2
    rw [h]; exact zero_memℓp
  smul_mem' := fun c f hf => by
    have h : (fun i => (p i : ℂ) * b.repr (c • f) i) =
        c • fun i => (p i : ℂ) * b.repr f i :=
      funext fun i => by rw [repr_smul]; show _ = c * _; ring
    show Memℓp _ 2
    rw [h]; exact Memℓp.const_smul hf c

theorem exists_diag (b : HilbertBasis ι ℂ E) (p : ι → ℝ) (f : diagDom b p) :
    ∃ g : E, ∀ i, b.repr g i = (p i : ℂ) * b.repr (f : E) i :=
  ⟨b.repr.symm ⟨fun i => (p i : ℂ) * b.repr (f : E) i, f.2⟩, fun i => by
    rw [LinearIsometryEquiv.apply_symm_apply]⟩

/-- The maximal diagonal operator with real entries `p` in a Hilbert basis. -/
def diag (b : HilbertBasis ι ℂ E) (p : ι → ℝ) : E →ₗ.[ℂ] E where
  domain := diagDom b p
  toFun :=
    { toFun := fun f => (exists_diag b p f).choose
      map_add' := fun f g => repr_ext b fun i => by
        rw [repr_add, (exists_diag b p _).choose_spec, (exists_diag b p _).choose_spec,
          (exists_diag b p _).choose_spec, ← mul_add, ← repr_add]
        rfl
      map_smul' := fun c f => repr_ext b fun i => by
        rw [RingHom.id_apply, repr_smul, (exists_diag b p _).choose_spec,
          (exists_diag b p _).choose_spec, mul_left_comm]
        exact congrArg _ (repr_smul b c _ i) }

/-- The entries of `diag b p f`. -/
theorem repr_diag (b : HilbertBasis ι ℂ E) (p : ι → ℝ) (f : (diag b p).domain) (i : ι) :
    b.repr (diag b p f) i = (p i : ℂ) * b.repr (f : E) i := (exists_diag b p f).choose_spec i

theorem diag_symm (b : HilbertBasis ι ℂ E) (p : ι → ℝ) : Symm (diag b p) := fun u v => by
  rw [← b.repr.inner_map_map, ← b.repr.inner_map_map (u : E), lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  rw [repr_diag, repr_diag]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

end Diagonal

/-! ### Multiplication by a continuous periodic function -/

attribute [local instance] Real.fact_zero_lt_one

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The `d`-dimensional torus. -/
abbrev Tor (d : ℕ) := UnitAddTorus (Fin d)

/-- `L²` of the torus. -/
abbrev LT (d : ℕ) := Lp ℂ 2 (volume : Measure (Tor d))

variable {d : ℕ}

theorem memLp_mulC (V : C(Tor d, ℝ)) (f : LT d) :
    MemLp (fun x => (V x : ℂ) * f x) 2 (volume : Measure (Tor d)) := by
  refine MemLp.of_le ((Lp.memLp f).const_smul (‖V‖ : ℂ)) ((Complex.continuous_ofReal.comp
    V.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  exact mul_le_mul_of_nonneg_right (V.norm_coe_le_norm x) (norm_nonneg _)

/-- Multiplication by `V` on `L²`. -/
def mulC (V : C(Tor d, ℝ)) : LT d →L[ℂ] LT d :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mulC V f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_mulC V (f + g)).coeFn_toLp, (memLp_mulC V f).coeFn_toLp,
          (memLp_mulC V g).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_mulC V f).toLp _) ((memLp_mulC V g).toLp _)] with x h1 h2 h3 h4 h5
        rw [h5, Pi.add_apply, h1, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_mulC V (c • f)).coeFn_toLp, (memLp_mulC V f).coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c ((memLp_mulC V f).toLp _)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h4, Pi.smul_apply, h1, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    ‖V‖ (fun f => by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(memLp_mulC V f).coeFn_toLp] with x h1
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [h1, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (V.norm_coe_le_norm x) (norm_nonneg _))

theorem coeFn_mulC (V : C(Tor d, ℝ)) (f : LT d) :
    (mulC V f : Tor d → ℂ) =ᵐ[volume] fun x => (V x : ℂ) * f x := (memLp_mulC V f).coeFn_toLp

theorem norm_mulC_le (V : C(Tor d, ℝ)) : ‖mulC V‖ ≤ ‖V‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem mulC_symm (V : C(Tor d, ℝ)) (f g : LT d) : inner ℂ (mulC V f) g = inner ℂ f (mulC V g) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulC V f, coeFn_mulC V g] with x h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem mulC_sub (V W : C(Tor d, ℝ)) : mulC V - mulC W = mulC (V - W) := by
  ext1 f
  apply Lp.ext
  rw [ContinuousLinearMap.sub_apply]
  filter_upwards [coeFn_mulC V f, coeFn_mulC W f, coeFn_mulC (V - W) f,
    Lp.coeFn_sub (mulC V f) (mulC W f)] with x h1 h2 h3 h4
  rw [h4, Pi.sub_apply, h1, h2, h3, ContinuousMap.sub_apply]
  push_cast; ring

/-! ### The Floquet fiber -/

local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The dual lattice vector `2π Σ kᵢ bᵢ*` of the lattice spanned by `b`. -/
def freq (b : Module.Basis (Fin d) ℝ Rd) (k : Fin d → ℤ) : Rd :=
  (2 * Real.pi) • ∑ i, (k i : ℝ) • (toDual ℝ Rd).symm (LinearMap.toContinuousLinearMap (b.coord i))

theorem inner_freq (b : Module.Basis (Fin d) ℝ Rd) (k : Fin d → ℤ) (x : Rd) :
    inner ℝ (freq b k) x = 2 * Real.pi * ∑ i, (k i : ℝ) * b.repr x i := by
  rw [freq, real_inner_smul_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, toDual_symm_apply]
  rfl

/-- `μ - 3u² + 5u⁴`. -/
def potential (μ : ℝ) (u : C(Tor d, ℝ)) : C(Tor d, ℝ) :=
  ContinuousMap.const _ μ - (3 : ℝ) • u ^ 2 + (5 : ℝ) • u ^ 4

/-- The linearization `-(1+Δ)² + μ - 3u² + 5u⁴` in the Floquet fiber `ξ`, for `u` periodic with
respect to the lattice spanned by `b` and written in lattice coordinates. -/
def fiber (b : Module.Basis (Fin d) ℝ Rd) (ξ : Rd) (μ : ℝ) (u : C(Tor d, ℝ)) : LT d →ₗ.[ℂ] LT d :=
  addB (diag (UnitAddTorus.mFourierBasis (d := Fin d)) fun k => -(1 - ‖ξ + freq b k‖ ^ 2) ^ 2)
    (mulC (potential μ u))

theorem fiber_symm (b : Module.Basis (Fin d) ℝ Rd) (ξ : Rd) (μ : ℝ) (u : C(Tor d, ℝ)) :
    Symm (fiber b ξ μ u) := (diag_symm _ _).addB (mulC_symm _)

theorem potential_lipschitz {μ : ℝ} {u v : C(Tor d, ℝ)} {M : ℝ} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖potential μ v - potential μ u‖ ≤ (6 * M + 20 * M ^ 3) * ‖v - u‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hu
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  obtain ⟨s, hs⟩ : ∃ s, s = v x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = u x := ⟨_, rfl⟩
  have h1 : (potential μ v - potential μ u) x = (s - t) * (-3 * (s + t) + 5 * (s + t) * (s ^ 2 + t ^ 2)) := by
    simp only [potential, ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.pow_apply, ContinuousMap.const_apply, smul_eq_mul, ← hs, ← ht]
    ring
  have hs1 : |s| ≤ M := by rw [hs]; exact (v.norm_coe_le_norm x).trans hv
  have ht1 : |t| ≤ M := by rw [ht]; exact (u.norm_coe_le_norm x).trans hu
  have hst : |s - t| ≤ ‖v - u‖ := by rw [hs, ht]; exact (v - u).norm_coe_le_norm x
  have h2 : |s + t| ≤ 2 * M := (abs_add_le s t).trans (by linarith)
  have hs2 : s ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs1 2
  have ht2 : t ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht1 2
  have h3 : |(-3 * (s + t) + 5 * (s + t) * (s ^ 2 + t ^ 2))| ≤ 6 * M + 20 * M ^ 3 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 + t ^ 2)]
    have h4 : |s + t| * (s ^ 2 + t ^ 2) ≤ 2 * M * (2 * M ^ 2) :=
      mul_le_mul h2 (by linarith) (by positivity) (by linarith)
    have h5 : |(-3 : ℝ)| = 3 := by norm_num
    have h6 : |(5 : ℝ)| = 5 := by norm_num
    rw [h5, h6]
    nlinarith
  rw [h1, Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul h3 hst (abs_nonneg _) (by positivity)

/-! ### The correspondence with the differential operator -/

theorem laplacian_wave (η : Rd) (c : ℂ) :
    (Δ fun x : Rd => c * Complex.exp (Complex.I * (inner ℝ η x : ℝ))) =
      fun x => (-(‖η‖ ^ 2 : ℝ) * c) * Complex.exp (Complex.I * (inner ℝ η x : ℝ)) := by
  have hd : ∀ (c : ℂ) (x : Rd), HasFDerivAt
      (fun x : Rd => c * Complex.exp (Complex.I * (inner ℝ η x : ℝ)))
      ((c * Complex.exp (Complex.I * (inner ℝ η x : ℝ)) * Complex.I) •
        Complex.ofRealCLM.comp (innerSL ℝ η)) x := by
    intro c x
    have h1 : HasFDerivAt (fun x : Rd => ((inner ℝ η x : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (innerSL ℝ η)) x :=
      (Complex.ofRealCLM.comp (innerSL ℝ η)).hasFDerivAt
    have h2 := ((h1.const_mul Complex.I).cexp).const_mul c
    refine h2.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  funext x
  have h3 : ∀ i, iteratedFDeriv ℝ 2 (fun x : Rd => c * Complex.exp (Complex.I * (inner ℝ η x : ℝ))) x
      ![EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ i] =
      (-((η i) ^ 2 : ℝ) * c) * Complex.exp (Complex.I * (inner ℝ η x : ℝ)) := by
    intro i
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h4 : fderiv ℝ (fun x : Rd => c * Complex.exp (Complex.I * (inner ℝ η x : ℝ))) =
        fun x => (c * Complex.exp (Complex.I * (inner ℝ η x : ℝ)) * Complex.I) •
          Complex.ofRealCLM.comp (innerSL ℝ η) := funext fun x => (hd c x).fderiv
    have h5 : HasFDerivAt (fun x : Rd => c * Complex.exp (Complex.I * (inner ℝ η x : ℝ)) * Complex.I)
        _ x := (hd c x).mul_const Complex.I
    rw [h4, (h5.smul_const (Complex.ofRealCLM.comp (innerSL ℝ η))).fderiv]
    have h6 : inner ℝ η (EuclideanSpace.basisFun (Fin d) ℝ i) = η i := by
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]; simp
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply, h6, Complex.ofRealCLM_apply, smul_eq_mul]
    push_cast
    linear_combination ((η i : ℂ) ^ 2 * c * Complex.exp (Complex.I * (inner ℝ η x : ℝ))) *
      Complex.I_sq
  simp_rw [h3]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 2
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]
  push_cast
  rw [← Finset.sum_neg_distrib]

/-- The Bloch wave `e^{iξ·x} e_k(x)`, with `e_k` the `k`-th exponential in lattice coordinates, is an
eigenfunction of `-(1+Δ)²` with the eigenvalue used in `fiber`. -/
theorem bloch_wave (b : Module.Basis (Fin d) ℝ Rd) (ξ : Rd) (k : Fin d → ℤ) (ψ : Rd → ℂ)
    (hψ : ψ = fun x => Complex.exp (Complex.I * (inner ℝ ξ x : ℝ)) *
      UnitAddTorus.mFourier k fun i => ((b.repr x i : ℝ) : UnitAddCircle)) (x : Rd) :
    -(ψ x + 2 * Δ ψ x + Δ (Δ ψ) x) = ((-(1 - ‖ξ + freq b k‖ ^ 2) ^ 2 : ℝ) : ℂ) * ψ x := by
  have h1 : ψ = fun x => 1 * Complex.exp (Complex.I * (inner ℝ (ξ + freq b k) x : ℝ)) := by
    rw [hψ]
    funext x
    have h2 : UnitAddTorus.mFourier k (fun i => ((b.repr x i : ℝ) : UnitAddCircle)) =
        Complex.exp (Complex.I * (inner ℝ (freq b k) x : ℝ)) := by
      show ∏ i, fourier (k i) ((b.repr x i : ℝ) : UnitAddCircle) = _
      simp_rw [fourier_coe_apply]
      rw [← Complex.exp_sum, inner_freq]
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h2, ← Complex.exp_add, inner_add_left, one_mul]
    congr 1
    push_cast; ring
  rw [h1, laplacian_wave, laplacian_wave]
  push_cast
  ring

/-! ### The theorem -/

/-- **GC12.**  Let `u` be continuous and periodic (for instance a stationary solution) and let
`(α, β)` contain no spectrum of its linearization in the fiber `ξ`.  If `v` has the same periods and
`‖V(v) - V(u)‖_∞ ≤ δ`, then `(α + δ, β - δ)` contains no spectrum of the linearization at `v`.  In
particular the gap never closes for `v` close to `u`, and an admissible distance is explicit. -/
theorem gc12 (b : Module.Basis (Fin d) ℝ Rd) (ξ : Rd) (μ : ℝ) (u : C(Tor d, ℝ)) {α β : ℝ}
    (hαβ : α < β) (hgap : ∀ s : ℝ, α < s → s < β → s ∉ ((↑) : ℝ → ℂ) ⁻¹' uspectrum (fiber b ξ μ u)) :
    (∀ (v : C(Tor d, ℝ)) (δ : ℝ), ‖potential μ v - potential μ u‖ ≤ δ →
      ∀ s : ℝ, α + δ < s → s < β - δ → s ∉ ((↑) : ℝ → ℂ) ⁻¹' uspectrum (fiber b ξ μ v)) ∧
    (∀ M, ‖u‖ ≤ M → ∀ v : C(Tor d, ℝ), ‖v‖ ≤ M → (6 * M + 20 * M ^ 3) * ‖v - u‖ < (β - α) / 2 →
      ∃ α' β', α ≤ α' ∧ α' < β' ∧ β' ≤ β ∧
        ∀ s : ℝ, α' < s → s < β' → s ∉ ((↑) : ℝ → ℂ) ⁻¹' uspectrum (fiber b ξ μ v)) ∧
    ∀ᶠ v in 𝓝 u, ∃ α' β', α ≤ α' ∧ α' < β' ∧ β' ≤ β ∧
      ∀ s : ℝ, α' < s → s < β' → s ∉ ((↑) : ℝ → ℂ) ⁻¹' uspectrum (fiber b ξ μ v) := by
  have h1 : ∀ (v : C(Tor d, ℝ)) (δ : ℝ), ‖potential μ v - potential μ u‖ ≤ δ →
      ∀ s : ℝ, α + δ < s → s < β - δ → s ∉ ((↑) : ℝ → ℂ) ⁻¹' uspectrum (fiber b ξ μ v) := by
    intro v δ hδ s hs1 hs2 hcon
    refine hcon ?_
    have h2 := gap_persists (fiber_symm b ξ μ u) (B := mulC (potential μ v) - mulC (potential μ u))
      (fun s h h' => not_not.1 (hgap s h h'))
      (by rw [mulC_sub]; exact (norm_mulC_le _).trans hδ) hs1 hs2
    have h3 : addB (fiber b ξ μ u) (mulC (potential μ v) - mulC (potential μ u)) = fiber b ξ μ v := by
      refine LinearPMap.ext rfl fun x h4 h5 => ?_
      show (diag _ _ ⟨x, h4⟩ + mulC (potential μ u) x) +
        (mulC (potential μ v) x - mulC (potential μ u) x) =
        diag _ _ ⟨x, h4⟩ + mulC (potential μ v) x
      abel
    rwa [h3] at h2
  refine ⟨h1, fun M hu v hv hsmall => ?_, ?_⟩
  · have h2 := potential_lipschitz (μ := μ) hu hv
    have h3 := norm_nonneg (potential μ v - potential μ u)
    exact ⟨_, _, by linarith, by linarith, by linarith, h1 v _ le_rfl⟩
  · have hcont : Continuous fun v : C(Tor d, ℝ) => ‖potential μ v - potential μ u‖ := by
      unfold potential; fun_prop
    have h2 := hcont.tendsto u
    rw [sub_self, norm_zero] at h2
    filter_upwards [h2.eventually_lt_const (show (0 : ℝ) < (β - α) / 2 by linarith)] with v hv
    have h3 := norm_nonneg (potential μ v - potential μ u)
    exact ⟨_, _, by linarith, by linarith, by linarith, h1 v _ le_rfl⟩

end ReyesMath.GC12
