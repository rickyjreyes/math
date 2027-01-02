import MathProofs.GC08ClosedPlane

/-!
# GC08: classification of the admissible curvature closures

Operators act on smooth fields `u : ℝ^d → ℂ`.  Locality, order at most two and regularity mean that
`C u x = f (x, u(x), Du(x), D²u(x))` for a smooth function `f` (`IsSecondOrder`).

* `classification`: an operator satisfies all hypotheses of GC08 if and only if
  `C u = K_ε(u) + F(j²u)`, where `F` is a smooth function of the 2-jet that is invariant under
  constant phases and proper rotations and vanishes on the explicit algebraic set
  `closedEquations`, the closure of the set of plane-wave jets.
* `not_unique`, `family_injective`: the freedom is infinite-dimensional; the operators
  `K_ε(u) + φ(|u|²) Δ|u|²` are admissible for every smooth `φ` and determine `φ` on `[0, ∞)`.
* `unique_of_phase_response`: together with the local phase-response law of `K_ε` and the
  normalization `C = 0` on real fields, the hypotheses force `C = K_ε`.
-/

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC08.Classification

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The space of (not necessarily symmetric) 2-jets. -/
abbrev V (d : ℕ) := ℂ × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) ×
  (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ)

/-- The standard basis vectors. -/
def e (i : Fin d) : Rd := EuclideanSpace.single i 1

/-- Smooth fields. -/
def Smooth (u : Rd → ℂ) : Prop := ContDiff ℝ ∞ u

/-- The 2-jet of a field. -/
def jet (u : Rd → ℂ) (x : Rd) : V d := (u x, fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x)

/-- The regularized curvature `K_ε(u) = ∇·(Im(ū∇u)/(ε + |u|²))`. -/
def Keps (ε : ℝ) (u : Rd → ℂ) (x : Rd) : ℝ :=
  ∑ i, fderiv ℝ (fun y => ((starRingEnd ℂ) (u y) * fderiv ℝ u y (e i)).im / (ε + ‖u y‖ ^ 2)) x (e i)

/-- `Δ|u|²`. -/
def lapDensity (u : Rd → ℂ) (x : Rd) : ℝ :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ (fun z => ‖u z‖ ^ 2) y (e i)) x (e i)

/-- The plane wave `A e^{i(ξ·x + θ₀)}`. -/
def plane (A : ℝ) (ξ : Rd) (θ₀ : ℝ) (x : Rd) : ℂ :=
  A * Complex.exp (((inner ℝ ξ x + θ₀ : ℝ) : ℂ) * Complex.I)

/-- Local differential operators of order at most two with smooth coefficients. -/
def IsSecondOrder (C : (Rd → ℂ) → Rd → ℝ) : Prop :=
  ∃ f : Rd × V d → ℝ, ContDiff ℝ ∞ f ∧ ∀ u, Smooth u → ∀ x, C u x = f (x, jet u x)

/-- The hypotheses of GC08. -/
structure Admissible (ε : ℝ) (C : (Rd → ℂ) → Rd → ℝ) : Prop where
  local_smooth : IsSecondOrder C
  phase : ∀ u, Smooth u → ∀ θ : ℝ, C (fun x => Complex.exp (θ * Complex.I) * u x) = C u
  translation : ∀ u, Smooth u → ∀ a x, C (fun y => u (y - a)) x = C u (x - a)
  rotation : ∀ u, Smooth u → ∀ R : Rd ≃ₗᵢ[ℝ] Rd,
    LinearMap.det (R.toLinearEquiv : Rd →ₗ[ℝ] Rd) = 1 → ∀ x, C (fun y => u (R y)) x = C u (R x)
  plane_wave : ∀ A : ℝ, 0 < A → ∀ ξ θ₀, C (plane A ξ θ₀) = Keps ε (plane A ξ θ₀)

/-! ### Actions on jets -/

def scaleJ (c : ℂ) (J : V d) : V d := (c * J.1, c • J.2.1, c • J.2.2)

def rotJ (R : Rd ≃ₗᵢ[ℝ] Rd) (J : V d) : V d :=
  (J.1, J.2.1.comp (R.toContinuousLinearEquiv : Rd →L[ℝ] Rd),
    (((ContinuousLinearMap.compL ℝ Rd Rd ℂ).flip (R.toContinuousLinearEquiv : Rd →L[ℝ] Rd)).comp
      J.2.2).comp (R.toContinuousLinearEquiv : Rd →L[ℝ] Rd))

def Sym (J : V d) : Prop := ∀ v w, J.2.2 v w = J.2.2 w v

theorem Smooth.two {u : Rd → ℂ} (hu : Smooth u) : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))

theorem Smooth.hd {u : Rd → ℂ} (hu : Smooth u) (x : Rd) : HasFDerivAt u (fderiv ℝ u x) x :=
  (hu.two.differentiable (by norm_num) x).hasFDerivAt

theorem Smooth.hdd {u : Rd → ℂ} (hu : Smooth u) (x : Rd) :
    HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
  ((hu.two.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl x).hasFDerivAt

theorem sym_jet {u : Rd → ℂ} (hu : Smooth u) (x : Rd) : Sym (jet u x) := fun v w =>
  second_derivative_symmetric (fun y => hu.hd y) (hu.hdd x) v w

theorem jet_eq {u : Rd → ℂ} {x : Rd} {z : ℂ} {g : Rd → Rd →L[ℝ] ℂ} {H : Rd →L[ℝ] Rd →L[ℝ] ℂ}
    (h0 : u x = z) (h1 : ∀ y, HasFDerivAt u (g y) y) (h2 : HasFDerivAt g H x) :
    jet u x = (z, g x, H) := by
  have : fderiv ℝ u = g := funext fun y => (h1 y).fderiv
  rw [jet, this, h0, h2.fderiv]

theorem jet_scale {u : Rd → ℂ} (hu : Smooth u) (c : ℂ) (x : Rd) :
    jet (fun y => c * u y) x = scaleJ c (jet u x) := by
  refine jet_eq (g := fun y => c • fderiv ℝ u y) rfl (fun y => (hu.hd y).const_mul c) ?_
  exact (hu.hdd x).const_smul c

theorem jet_translate {u : Rd → ℂ} (hu : Smooth u) (a x : Rd) :
    jet (fun y => u (y - a)) x = jet u (x - a) := by
  have hs : ∀ y, HasFDerivAt (fun y : Rd => y - a) (ContinuousLinearMap.id ℝ Rd) y := fun y =>
    (hasFDerivAt_id y).sub_const a
  refine jet_eq (g := fun y => fderiv ℝ u (y - a)) rfl (fun y => ?_) ?_
  · have := (hu.hd (y - a)).comp y (hs y)
    rwa [ContinuousLinearMap.comp_id] at this
  · have := (hu.hdd (x - a)).comp x (hs x)
    rwa [ContinuousLinearMap.comp_id] at this

theorem jet_rot {u : Rd → ℂ} (hu : Smooth u) (R : Rd ≃ₗᵢ[ℝ] Rd) (x : Rd) :
    jet (fun y => u (R y)) x = rotJ R (jet u (R x)) := by
  have hR : ∀ y, HasFDerivAt (fun y => R y) (R.toContinuousLinearEquiv : Rd →L[ℝ] Rd) y := fun y =>
    (R.toContinuousLinearEquiv : Rd →L[ℝ] Rd).hasFDerivAt
  refine jet_eq (g := fun y => (fderiv ℝ u (R y)).comp (R.toContinuousLinearEquiv : Rd →L[ℝ] Rd)) rfl
    (fun y => (hu.hd (R y)).comp y (hR y)) ?_
  have h1 := (hu.hdd (R x)).comp x (hR x)
  have h2 := ((ContinuousLinearMap.compL ℝ Rd Rd ℂ).flip
    (R.toContinuousLinearEquiv : Rd →L[ℝ] Rd)).hasFDerivAt.comp x h1
  exact h2

/-! ### Realization of symmetric jets -/

/-- The quadratic polynomial with prescribed 2-jet at `0`. -/
def poly (J : V d) (y : Rd) : ℂ := J.1 + J.2.1 y + (1 / 2 : ℝ) • J.2.2 y y

theorem smooth_poly (J : V d) : Smooth (poly J) := by
  unfold Smooth poly
  exact (contDiff_const.add J.2.1.contDiff).add
    (contDiff_const.smul (J.2.2.contDiff.clm_apply contDiff_id))

theorem jet_poly {J : V d} (hJ : Sym J) : jet (poly J) 0 = J := by
  have h1 : ∀ y, HasFDerivAt (poly J) (J.2.1 + J.2.2 y) y := by
    intro y
    have ha : HasFDerivAt (fun y => J.2.2 y y)
        ((J.2.2 y).comp (ContinuousLinearMap.id ℝ Rd) + J.2.2.flip y) y :=
      (J.2.2.hasFDerivAt).clm_apply (hasFDerivAt_id y)
    have hb := (J.2.1.hasFDerivAt (x := y)).const_add J.1 |>.add (ha.const_smul (1 / 2 : ℝ))
    refine hb.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.flip_apply, hJ v y]
    rw [← two_smul ℝ (J.2.2 y v), smul_smul]
    norm_num
  have h2 : HasFDerivAt (fun y => J.2.1 + J.2.2 y) J.2.2 0 := (J.2.2.hasFDerivAt).const_add _
  have h := jet_eq (u := poly J) (x := 0) (z := J.1) (by simp [poly]) h1 h2
  rw [h]
  simp

/-! ### The curvature as a function of the jet -/

def dens (ε : ℝ) (J : V d) : ℝ := ε + ‖J.1‖ ^ 2

/-- `K_ε` on 2-jets. -/
def kJ (ε : ℝ) (J : V d) : ℝ :=
  ∑ i, ((starRingEnd ℂ) J.1 * J.2.2 (e i) (e i)).im / dens ε J -
    2 * ∑ i, ((starRingEnd ℂ) J.1 * J.2.1 (e i)).re * ((starRingEnd ℂ) J.1 * J.2.1 (e i)).im /
      dens ε J ^ 2

/-- `Δ|u|²` on 2-jets. -/
def lJ (J : V d) : ℝ :=
  2 * ∑ i, (‖J.2.1 (e i)‖ ^ 2 + ((starRingEnd ℂ) J.1 * J.2.2 (e i) (e i)).re)

theorem dens_pos {ε : ℝ} (hε : 0 < ε) (J : V d) : 0 < dens ε J := by unfold dens; positivity

theorem normSq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

theorem contDiff_re {F : V d → ℂ} (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ fun J => (F J).re :=
  Complex.reCLM.contDiff.comp h
theorem contDiff_im {F : V d → ℂ} (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ fun J => (F J).im :=
  Complex.imCLM.contDiff.comp h

theorem contDiff_fst' : ContDiff ℝ ∞ fun J : V d => J.1 := contDiff_fst
theorem contDiff_g (v : Rd) : ContDiff ℝ ∞ fun J : V d => J.2.1 v :=
  (contDiff_fst.comp contDiff_snd).clm_apply contDiff_const
theorem contDiff_H (v w : Rd) : ContDiff ℝ ∞ fun J : V d => J.2.2 v w :=
  ((contDiff_snd.comp contDiff_snd).clm_apply contDiff_const).clm_apply contDiff_const
theorem contDiff_conj' {F : V d → ℂ} (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ fun J => (starRingEnd ℂ) (F J) := Complex.conjCLE.contDiff.comp h

theorem contDiff_normSq {F : V d → ℂ} (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ fun J => ‖F J‖ ^ 2 := by
  simp_rw [normSq_eq]
  exact ((contDiff_re h).mul (contDiff_re h)).add ((contDiff_im h).mul (contDiff_im h))

theorem contDiff_kJ {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (kJ (d := d) ε) := by
  have hden : ContDiff ℝ ∞ (dens (d := d) ε) := contDiff_const.add (contDiff_normSq contDiff_fst')
  have hz := contDiff_conj' (contDiff_fst' (d := d))
  refine (ContDiff.sum fun i _ => ?_).sub (contDiff_const.mul (ContDiff.sum fun i _ => ?_))
  · exact (contDiff_im (hz.mul (contDiff_H _ _))).div hden fun J => (dens_pos hε J).ne'
  · exact ((contDiff_re (hz.mul (contDiff_g _))).mul (contDiff_im (hz.mul (contDiff_g _)))).div
      (hden.pow 2) fun J => (pow_pos (dens_pos hε J) 2).ne'

theorem contDiff_lJ : ContDiff ℝ ∞ (lJ (d := d)) := by
  refine contDiff_const.mul (ContDiff.sum fun i _ => ?_)
  exact (contDiff_normSq (contDiff_g _)).add
    (contDiff_re ((contDiff_conj' contDiff_fst').mul (contDiff_H _ _)))

theorem hasFDerivAt_line {u : Rd → ℂ} (hu : Smooth u) (x v : Rd) :
    HasFDerivAt (fun y => fderiv ℝ u y v) ((fderiv ℝ (fderiv ℝ u) x).flip v) x := by
  have h := (hu.hdd x).clm_apply (hasFDerivAt_const v x)
  refine h.congr_fderiv ?_
  ext w
  simp

theorem hasFDerivAt_conj {u : Rd → ℂ} (hu : Smooth u) (x : Rd) :
    HasFDerivAt (fun y => (starRingEnd ℂ) (u y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ u x)) x :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (hu.hd x)

theorem hasFDerivAt_normSq {u : Rd → ℂ} (hu : Smooth u) (x : Rd) :
    HasFDerivAt (fun y => ‖u y‖ ^ 2) (Complex.reCLM.comp
      ((2 : ℝ) • ((ContinuousLinearMap.mul ℝ ℂ ((starRingEnd ℂ) (u x))).comp (fderiv ℝ u x)))) x := by
  have h1 := Complex.reCLM.hasFDerivAt.comp x (hu.hd x)
  have h2 := Complex.imCLM.hasFDerivAt.comp x (hu.hd x)
  have h3 := (h1.mul h1).add (h2.mul h2)
  have e1 : (fun y => ‖u y‖ ^ 2) = fun y => (u y).re * (u y).re + (u y).im * (u y).im :=
    funext fun y => normSq_eq _
  rw [e1]
  refine h3.congr_fderiv ?_
  ext v
  simp [Complex.mul_re]
  ring

theorem Keps_eq {ε : ℝ} (hε : 0 < ε) {u : Rd → ℂ} (hu : Smooth u) (x : Rd) :
    Keps ε u x = kJ ε (jet u x) := by
  rw [Keps, kJ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hden : ε + ‖u x‖ ^ 2 ≠ 0 := by positivity
  have h1 := Complex.imCLM.hasFDerivAt.comp x
    ((hasFDerivAt_conj hu x).mul (hasFDerivAt_line hu x (e i)))
  have h2 := (hasFDerivAt_normSq hu x).const_add ε
  have h2' : HasFDerivAt ((fun t : ℝ => t⁻¹) ∘ fun y => ε + ‖u y‖ ^ 2)
      (-((ε + ‖u x‖ ^ 2) ^ 2)⁻¹ • (Complex.reCLM.comp ((2 : ℝ) •
        ((ContinuousLinearMap.mul ℝ ℂ ((starRingEnd ℂ) (u x))).comp (fderiv ℝ u x))))) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ => t⁻¹) x (hasDerivAt_inv hden) h2
  have h3 := h1.mul h2'
  have e1 : (fun y => ((starRingEnd ℂ) (u y) * fderiv ℝ u y (e i)).im / (ε + ‖u y‖ ^ 2)) =
      fun y => ((Complex.imCLM ∘ fun y => (starRingEnd ℂ) (u y) * fderiv ℝ u y (e i)) y) *
        ((fun t : ℝ => t⁻¹) ∘ fun y => ε + ‖u y‖ ^ 2) y := by
    funext y; rw [div_eq_mul_inv]; rfl
  rw [(h3.congr_of_eventuallyEq (Eventually.of_forall fun y => congrFun e1 y)).fderiv]
  simp only [jet, dens, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, ContinuousLinearMap.flip_apply,
    Complex.imCLM_apply, Complex.reCLM_apply, smul_eq_mul, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.neg_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Pi.mul_apply]
  obtain ⟨z, hz⟩ : ∃ z, z = u x := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = fderiv ℝ u x (e i) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = fderiv ℝ (fderiv ℝ u) x (e i) (e i) := ⟨_, rfl⟩
  rw [← hz] at hden
  rw [← hz, ← hg, ← hH]
  obtain ⟨D, hD⟩ : ∃ D, D = ε + ‖z‖ ^ 2 := ⟨_, rfl⟩
  rw [← hD] at hden ⊢
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.smul_re, smul_eq_mul]
  field_simp
  ring

theorem lapDensity_eq {u : Rd → ℂ} (hu : Smooth u) (x : Rd) : lapDensity u x = lJ (jet u x) := by
  rw [lapDensity, lJ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (fun y => fderiv ℝ (fun z => ‖u z‖ ^ 2) y (e i)) =
      fun y => 2 * ((starRingEnd ℂ) (u y) * fderiv ℝ u y (e i)).re := by
    funext y
    rw [(hasFDerivAt_normSq hu y).fderiv]
    simp [Complex.mul_re]
  have h1 := (Complex.reCLM.hasFDerivAt.comp x
    ((hasFDerivAt_conj hu x).mul (hasFDerivAt_line hu x (e i)))).const_mul (2 : ℝ)
  have h2 : HasFDerivAt (fun y => 2 * ((starRingEnd ℂ) (u y) * fderiv ℝ u y (e i)).re) _ x := h1
  rw [e1, h2.fderiv, jet, normSq_eq]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-! ### Invariance of the explicit jet functions -/

theorem sum_bilin {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : Rd →L[ℝ] Rd →L[ℝ] G) (R : Rd ≃ₗᵢ[ℝ] Rd) :
    ∑ i, B (R (e i)) (R (e i)) = ∑ i : Fin d, B (e i) (e i) := by
  obtain ⟨c, hc⟩ : ∃ c : OrthonormalBasis (Fin d) ℝ Rd, c = EuclideanSpace.basisFun (Fin d) ℝ :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin d) ℝ Rd, b = c.map R := ⟨_, rfl⟩
  have hce : ∀ i, c i = e i := fun i => by rw [hc]; simp [e]
  have hbe : ∀ i, b i = R (e i) := fun i => by rw [hb, OrthonormalBasis.map_apply, hce]
  simp_rw [← hbe, ← hce]
  have hexp : ∀ i, b i = ∑ j, inner ℝ (c j) (b i) • c j := fun i => (c.sum_repr' (b i)).symm
  have h1 : ∀ i, B (b i) (b i) =
      ∑ j, ∑ k, (inner ℝ (c j) (b i) * inner ℝ (b i) (c k)) • B (c j) (c k) := by
    intro i
    conv_lhs => rw [hexp i]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, real_inner_comm (c k) (b i)]
    congr 1
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, b.sum_inner_mul_inner]
  rw [Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq, c.orthonormal.1 j]; simp
  · intro k _ hk
    rw [c.orthonormal.2 (Ne.symm hk), zero_smul]
  · simp

theorem kJ_scale (ε : ℝ) {c : ℂ} (hc : ‖c‖ = 1) (J : V d) : kJ ε (scaleJ c J) = kJ ε J := by
  have hcc : (starRingEnd ℂ) c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]; norm_num
  have h1 : ∀ w : ℂ, (starRingEnd ℂ) (c * J.1) * (c * w) = (starRingEnd ℂ) J.1 * w := fun w => by
    rw [map_mul]; linear_combination (starRingEnd ℂ J.1 * w) * hcc
  have h2 : dens ε (scaleJ c J) = dens ε J := by simp [dens, scaleJ, hc]
  simp only [kJ, h2]
  simp only [scaleJ, ContinuousLinearMap.smul_apply, smul_eq_mul, h1]

/-- The bilinear form with trace the second sum in `kJ`. -/
def gradForm (z : ℂ) (g : Rd →L[ℝ] ℂ) : Rd →L[ℝ] Rd →L[ℝ] ℝ :=
  (Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ z).comp g)).smulRight
    (Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ z).comp g))

theorem kJ_rot (ε : ℝ) (R : Rd ≃ₗᵢ[ℝ] Rd) (J : V d) : kJ ε (rotJ R J) = kJ ε J := by
  have h1 := sum_bilin J.2.2 R
  have h2 := sum_bilin (gradForm ((starRingEnd ℂ) J.1) J.2.1) R
  have e1 : ∀ J : V d, kJ ε J = ((starRingEnd ℂ) J.1 * ∑ i, J.2.2 (e i) (e i)).im / dens ε J -
      2 * (∑ i, gradForm ((starRingEnd ℂ) J.1) J.2.1 (e i) (e i)) / dens ε J ^ 2 := by
    intro J
    have h3 : ((starRingEnd ℂ) J.1 * ∑ i, J.2.2 (e i) (e i)).im =
        ∑ i, ((starRingEnd ℂ) J.1 * J.2.2 (e i) (e i)).im := by
      rw [Finset.mul_sum, Complex.im_sum]
    rw [kJ, h3, Finset.sum_div, mul_div_assoc, Finset.sum_div]
    simp [gradForm]
  rw [e1, e1]
  have e2 : ∑ i, (rotJ R J).2.2 (e i) (e i) = ∑ i, J.2.2 (R (e i)) (R (e i)) := by
    simp [rotJ]
  have e3 : ∑ i, gradForm ((starRingEnd ℂ) (rotJ R J).1) (rotJ R J).2.1 (e i) (e i) =
      ∑ i, gradForm ((starRingEnd ℂ) J.1) J.2.1 (R (e i)) (R (e i)) := by
    simp [rotJ, gradForm]
  rw [e2, e3, h1, h2]
  rfl

theorem lJ_scale {c : ℂ} (hc : ‖c‖ = 1) (J : V d) : lJ (scaleJ c J) = lJ J := by
  have hcc : (starRingEnd ℂ) c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]; norm_num
  have h1 : ∀ w : ℂ, (starRingEnd ℂ) (c * J.1) * (c * w) = (starRingEnd ℂ) J.1 * w := fun w => by
    rw [map_mul]; linear_combination (starRingEnd ℂ J.1 * w) * hcc
  simp only [lJ, scaleJ, ContinuousLinearMap.smul_apply, smul_eq_mul, h1, norm_mul, hc, one_mul]

/-- The bilinear form with trace `∑ |∂ᵢu|²`. -/
def normForm (g : Rd →L[ℝ] ℂ) : Rd →L[ℝ] Rd →L[ℝ] ℝ :=
  (Complex.reCLM.comp g).smulRight (Complex.reCLM.comp g) +
    (Complex.imCLM.comp g).smulRight (Complex.imCLM.comp g)

theorem lJ_rot (R : Rd ≃ₗᵢ[ℝ] Rd) (J : V d) : lJ (rotJ R J) = lJ J := by
  have h1 := sum_bilin J.2.2 R
  have h2 := sum_bilin (normForm J.2.1) R
  have e1 : ∀ J : V d, lJ J = 2 * (∑ i, normForm J.2.1 (e i) (e i) +
      ((starRingEnd ℂ) J.1 * ∑ i, J.2.2 (e i) (e i)).re) := by
    intro J
    have h3 : ((starRingEnd ℂ) J.1 * ∑ i, J.2.2 (e i) (e i)).re =
        ∑ i, ((starRingEnd ℂ) J.1 * J.2.2 (e i) (e i)).re := by
      rw [Finset.mul_sum, Complex.re_sum]
    rw [lJ, h3, ← Finset.sum_add_distrib]
    simp [normForm, normSq_eq]
  rw [e1, e1]
  have e2 : ∑ i, (rotJ R J).2.2 (e i) (e i) = ∑ i, J.2.2 (R (e i)) (R (e i)) := by
    simp [rotJ]
  have e3 : ∑ i, normForm (rotJ R J).2.1 (e i) (e i) =
      ∑ i, normForm J.2.1 (R (e i)) (R (e i)) := by
    simp [rotJ, normForm]
  rw [e2, e3, h1, h2]
  rfl

/-! ### Plane waves -/

/-- The real covector `⟪ξ, ·⟫` with complex values. -/
def cov (ξ : Rd) : Rd →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ ξ)

/-- The jet of a plane wave with value `z` and wave vector `ξ`. -/
def planeJ (z : ℂ) (ξ : Rd) : V d := (z, (z * Complex.I) • cov ξ, (-z) • (cov ξ).smulRight (cov ξ))

theorem smooth_plane (A : ℝ) (ξ : Rd) (θ₀ : ℝ) : Smooth (plane A ξ θ₀) := by
  unfold Smooth plane
  refine contDiff_const.mul (ContDiff.cexp (ContDiff.mul ?_ contDiff_const))
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.inner ℝ contDiff_id).add contDiff_const)

theorem jet_plane (A : ℝ) (ξ : Rd) (θ₀ : ℝ) (x : Rd) :
    jet (plane A ξ θ₀) x = planeJ (plane A ξ θ₀ x) ξ := by
  have h1 : ∀ y, HasFDerivAt (plane A ξ θ₀) ((plane A ξ θ₀ y * Complex.I) • cov ξ) y := by
    intro y
    have ha : HasFDerivAt (fun y : Rd => ((inner ℝ ξ y + θ₀ : ℝ) : ℂ)) (cov ξ) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y (((innerSL ℝ ξ).hasFDerivAt (x := y)).add_const θ₀)
    have hb := ((ha.mul_const Complex.I).cexp).const_mul (A : ℂ)
    refine hb.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, plane]
    ring
  refine (jet_eq rfl h1 (((h1 x).mul_const Complex.I).smul_const (cov ξ))).trans ?_
  rw [planeJ]
  congr 2
  ext v w
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  linear_combination (plane A ξ θ₀ x * cov ξ v * cov ξ w) * Complex.I_mul_I

theorem plane_ne_zero {A : ℝ} (hA : 0 < A) (ξ : Rd) (θ₀ : ℝ) (x : Rd) : plane A ξ θ₀ x ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 hA.ne') (Complex.exp_ne_zero _)

theorem planeJ_realized {z : ℂ} (hz : z ≠ 0) (ξ : Rd) :
    ∃ A θ₀ : ℝ, 0 < A ∧ jet (plane A ξ θ₀) 0 = planeJ z ξ := by
  refine ⟨‖z‖, z.arg, norm_pos_iff.2 hz, ?_⟩
  rw [jet_plane]
  congr 1
  simp only [plane, inner_zero_right, zero_add]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Coordinates of a jet. -/
def coord (J : V d) : ComplexJet d := (J.1, fun i => J.2.1 (e i), fun i j => J.2.2 (e i) (e j))

/-- A linear map from its values on the basis. -/
def lin {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : Fin d → G) : Rd →L[ℝ] G :=
  ∑ i, (EuclideanSpace.proj i : Rd →L[ℝ] ℝ).smulRight (g i)

theorem lin_e {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : Fin d → G) (j : Fin d) :
    lin g (e j) = g j := by
  rw [lin, ContinuousLinearMap.sum_apply, Finset.sum_eq_single j]
  · simp [e]
  · intro i _ hi
    simp [e, hi]
  · simp

theorem ext_e {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {L M : Rd →L[ℝ] G}
    (h : ∀ i, L (e i) = M (e i)) : L = M := by
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
    fun i => ?_)
  simpa [e] using h i

theorem continuous_lin {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] :
    Continuous (lin : (Fin d → G) → Rd →L[ℝ] G) := by
  unfold lin
  refine continuous_finset_sum _ fun i _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℝ Rd G (EuclideanSpace.proj i)).continuous).comp
    (continuous_apply i)

def ofCoord (c : ComplexJet d) : V d := (c.1, lin c.2.1, lin fun i => lin (c.2.2 i))

theorem ofCoord_coord (J : V d) : ofCoord (coord J) = J := by
  refine Prod.ext rfl (Prod.ext (ext_e fun i => ?_) (ext_e fun i => ext_e fun j => ?_))
  · simp only [ofCoord, coord, lin_e]
  · simp only [ofCoord, coord, lin_e]

theorem continuous_ofCoord : Continuous (ofCoord : ComplexJet d → V d) := by
  unfold ofCoord
  refine continuous_fst.prodMk ((continuous_lin.comp (continuous_fst.comp continuous_snd)).prodMk
    (continuous_lin.comp (continuous_pi fun i => continuous_lin.comp ?_)))
  exact (continuous_apply i).comp (continuous_snd.comp continuous_snd)

theorem coord_planeJ (z : ℂ) (ξ : Rd) : coord (planeJ z ξ) = complexPlane z fun i => ξ i := by
  have h : ∀ i, cov ξ (e i) = (ξ i : ℂ) := fun i => by
    simp [cov, e, EuclideanSpace.inner_single_right]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · simp only [coord, planeJ, complexPlane, ContinuousLinearMap.smul_apply, smul_eq_mul, h]
    ring
  · simp only [coord, planeJ, complexPlane, ContinuousLinearMap.smul_apply, smul_eq_mul, h,
      ContinuousLinearMap.smulRight_apply]
    ring

/-- A continuous function vanishes on all plane-wave jets if and only if it vanishes on the
algebraic set `closedEquations`. -/
theorem vanish_iff {F : V d → ℝ} (hF : Continuous F) :
    (∀ z : ℂ, z ≠ 0 → ∀ ξ, F (planeJ z ξ) = 0) ↔ ∀ J, closedEquations (coord J) → F J = 0 := by
  constructor
  · intro h J hJ
    have h1 := vanishes_on_closed_plane (fun c => F (ofCoord c)) (hF.comp continuous_ofCoord)
      (by
        rintro _ ⟨z, hz, k, rfl⟩
        have h2 := h z hz (WithLp.toLp 2 k)
        have h3 := coord_planeJ z (WithLp.toLp 2 k : Rd)
        rw [← ofCoord_coord (planeJ z _), h3] at h2
        exact h2) (coord J) hJ
    simpa only [ofCoord_coord] using h1
  · intro h z _ ξ
    exact h _ (by rw [coord_planeJ]; exact complexPlane_equations z _)

/-! ### The classification -/

/-- Symmetrization of the second-order part. -/
def symJ (J : V d) : V d := (J.1, J.2.1, (1 / 2 : ℝ) • (J.2.2 + J.2.2.flip))

set_option synthInstance.maxHeartbeats 200000 in
theorem symJ_apply (J : V d) (v w : Rd) :
    (symJ J).2.2 v w = (1 / 2 : ℝ) • (J.2.2 v w + J.2.2 w v) := rfl

theorem jet_ext {J K : V d} (h0 : J.1 = K.1) (h1 : J.2.1 = K.2.1)
    (h2 : ∀ v w, J.2.2 v w = K.2.2 v w) : J = K :=
  Prod.ext h0 (Prod.ext h1 (ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext (h2 v)))

theorem sym_symJ (J : V d) : Sym (symJ J) := fun v w => by
  rw [symJ_apply, symJ_apply, add_comm]

theorem symJ_of_sym {J : V d} (h : Sym J) : symJ J = J := by
  refine jet_ext rfl rfl fun v w => ?_
  rw [symJ_apply, h w v, ← two_smul ℝ (J.2.2 v w), smul_smul]
  norm_num

theorem symJ_scale (c : ℂ) (J : V d) : symJ (scaleJ c J) = scaleJ c (symJ J) := by
  refine jet_ext rfl rfl fun v w => ?_
  have h : ∀ (K : V d) v w, (scaleJ c K).2.2 v w = c * K.2.2 v w := fun _ _ _ => rfl
  rw [symJ_apply, h, h, h, symJ_apply, ← mul_add, mul_smul_comm]

theorem symJ_rot (R : Rd ≃ₗᵢ[ℝ] Rd) (J : V d) : symJ (rotJ R J) = rotJ R (symJ J) := by
  refine jet_ext rfl rfl fun v w => ?_
  have h : ∀ (K : V d) v w, (rotJ R K).2.2 v w = K.2.2 (R v) (R w) := fun _ _ _ => rfl
  rw [symJ_apply, h, h, h, symJ_apply]

theorem contDiff_symJ : ContDiff ℝ ∞ (symJ (d := d)) := by
  refine contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w => ?_))
  have h : ContDiff ℝ ∞ fun J : V d => (1 / 2 : ℝ) • (J.2.2 v w + J.2.2 w v) :=
    contDiff_const.smul ((contDiff_H v w).add (contDiff_H w v))
  exact h

/-- The corrections allowed by GC08. -/
structure Correction (F : V d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  phase : ∀ (θ : ℝ) J, F (scaleJ (Complex.exp (θ * Complex.I)) J) = F J
  rotation : ∀ R : Rd ≃ₗᵢ[ℝ] Rd, LinearMap.det (R.toLinearEquiv : Rd →ₗ[ℝ] Rd) = 1 →
    ∀ J, F (rotJ R J) = F J
  vanish : ∀ J, closedEquations (coord J) → F J = 0

/-- **GC08: characterization of the freedom.** The operators satisfying all hypotheses are exactly
`K_ε(u) + F(j²u)` with `F` a smooth phase- and rotation-invariant function of the 2-jet vanishing
on the algebraic set `closedEquations`. -/
theorem classification {ε : ℝ} (hε : 0 < ε) {C : (Rd → ℂ) → Rd → ℝ} :
    Admissible ε C ↔ ∃ F : V d → ℝ, Correction F ∧
      ∀ u, Smooth u → ∀ x, C u x = Keps ε u x + F (jet u x) := by
  constructor
  · rintro ⟨⟨f, hf, hC⟩, hph, htr, hrot, hpw⟩
    have hf0 : ContDiff ℝ ∞ fun J : V d => f (0, J) := hf.comp (contDiff_prodMk_right 0)
    have hplane : ∀ z : ℂ, z ≠ 0 → ∀ ξ : Rd,
        f (0, symJ (planeJ z ξ)) - kJ ε (symJ (planeJ z ξ)) = 0 := by
      intro z hz ξ
      obtain ⟨A, θ₀, hA, hj⟩ := planeJ_realized hz ξ
      have hs := smooth_plane A ξ θ₀
      rw [← hj, symJ_of_sym (sym_jet hs 0), ← hC _ hs 0, hpw A hA ξ θ₀, Keps_eq hε hs, sub_self]
    have hsm : ContDiff ℝ ∞ fun J : V d => f (0, symJ J) - kJ ε (symJ J) :=
      (hf0.comp contDiff_symJ).sub ((contDiff_kJ hε).comp contDiff_symJ)
    refine ⟨fun J => f (0, symJ J) - kJ ε (symJ J), ⟨hsm, fun θ J => ?_, fun R hR J => ?_,
      (vanish_iff hsm.continuous).1 hplane⟩, fun u hu x => ?_⟩
    · have hn : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hp := smooth_poly (symJ J)
      simp only [symJ_scale, kJ_scale ε hn]
      congr 1
      have h1 := congrFun (hph _ hp θ) 0
      rw [hC _ (contDiff_const.mul hp) 0, hC _ hp 0, jet_scale hp, jet_poly (sym_symJ J)] at h1
      exact h1
    · have hp := smooth_poly (symJ J)
      simp only [symJ_rot, kJ_rot]
      congr 1
      have h1 := hrot _ hp R hR 0
      have hs : Smooth fun y => poly (symJ J) (R y) := hp.comp R.contDiff
      rw [hC _ hs 0, hC _ hp, jet_rot hp, map_zero, jet_poly (sym_symJ J)] at h1
      exact h1
    · have hs : Smooth fun y => u (y - -x) := hu.comp (contDiff_id.sub contDiff_const)
      have h1 := htr u hu (-x) 0
      rw [hC _ hs 0, jet_translate hu, zero_sub, neg_neg] at h1
      simp only [symJ_of_sym (sym_jet hu x), Keps_eq hε hu, h1]
      ring
  · rintro ⟨F, ⟨hF, hFp, hFr, hFv⟩, hC⟩
    have hC' : ∀ u, Smooth u → ∀ x, C u x = kJ ε (jet u x) + F (jet u x) := fun u hu x => by
      rw [hC u hu, Keps_eq hε hu]
    have hsm : ContDiff ℝ ∞ fun p : Rd × V d => kJ ε p.2 + F p.2 :=
      ((contDiff_kJ (d := d) hε).comp contDiff_snd).add (hF.comp contDiff_snd)
    refine ⟨⟨fun p : Rd × V d => kJ ε p.2 + F p.2, hsm, hC'⟩, fun u hu θ => ?_, fun u hu a x => ?_, fun u hu R hR x => ?_,
      fun A hA ξ θ₀ => ?_⟩
    · funext x
      have hs : Smooth fun x => Complex.exp (θ * Complex.I) * u x := contDiff_const.mul hu
      rw [hC' _ hs, hC' _ hu, jet_scale hu, kJ_scale ε (Complex.norm_exp_ofReal_mul_I θ), hFp]
    · have hs : Smooth fun y => u (y - a) := hu.comp (contDiff_id.sub contDiff_const)
      rw [hC' _ hs, hC' _ hu, jet_translate hu]
    · have hs : Smooth fun y => u (R y) := hu.comp R.contDiff
      rw [hC' _ hs, hC' _ hu, jet_rot hu, kJ_rot, hFr R hR]
    · funext x
      have hs := smooth_plane A ξ θ₀
      rw [hC _ hs, jet_plane, (vanish_iff hF.continuous).2 hFv _ (plane_ne_zero hA ξ θ₀ x), add_zero]

end ReyesMath.GC08.Classification
