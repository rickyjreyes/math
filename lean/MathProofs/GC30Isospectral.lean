import Mathlib

/-!
# GC30: eigenvalues do not determine the potential of `(Δ + k²)² + V`

On the unit ball of `ℝ^{d+1}` with clamped (`u = ∂_ν u = 0`) or Navier (`u = Δu = 0`) boundary
conditions, composition with a linear isometry `R` maps the eigenspaces of `V` onto those of `V ∘ R`
(`eigenspace_comp`).  For the reflection in the first coordinate and `V(x) = x₀` this gives two
different smooth real potentials with the same eigenvalues and multiplicities (`gc30`).  The
eigenfunctions also have the same Cauchy data on the equator `x₀ = 0` of the boundary sphere, so
adding boundary measurements there does not restore uniqueness.
-/

open Set InnerProductSpace
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC30

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 1))

/-- The two standard self-adjoint boundary conditions. -/
inductive BC
  | clamped
  | navier

/-- `Δu + k²u`. -/
def shift (k : ℝ) (u : E → ℂ) (x : E) : ℂ := Δ u x + (k : ℂ) ^ 2 * u x

/-- `(Δ + k²)²u + Vu`. -/
def op (k : ℝ) (V : E → ℝ) (u : E → ℂ) (x : E) : ℂ := shift k (shift k u) x + V x * u x

/-- The boundary conditions on the unit sphere. -/
def BC.holds : BC → (E → ℂ) → Prop
  | .clamped, u => ∀ x ∈ Metric.sphere (0 : E) 1, u x = 0 ∧ fderiv ℝ u x x = 0
  | .navier, u => ∀ x ∈ Metric.sphere (0 : E) 1, u x = 0 ∧ Δ u x = 0

/-- A function that is smooth up to the boundary, satisfies the boundary conditions, and solves
`(Δ + k²)²u + Vu = lam u` in the ball. -/
structure IsEigen (bc : BC) (k : ℝ) (V : E → ℝ) (lam : ℝ) (u : E → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ u
  boundary : bc.holds u
  equation : ∀ x ∈ Metric.ball (0 : E) 1, op k V u x = lam * u x

/-! ### Linearity -/

theorem two {u : E → ℂ} (hu : ContDiff ℝ ∞ u) (x : E) : ContDiffAt ℝ 2 u x :=
  (hu.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt

theorem smooth_laplacian {u : E → ℂ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (Δ u) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine ContDiff.sum fun i _ => ?_
  have h : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 u) := hu.iteratedFDeriv_right (by norm_cast)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℂ _).contDiff.comp h

theorem laplacian_add' {u v : E → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    Δ (u + v) = Δ u + Δ v := funext fun x => (two hu x).laplacian_add (two hv x)

theorem laplacian_mul' (c : ℂ) {u : E → ℂ} (hu : ContDiff ℝ ∞ u) : Δ (c • u) = c • Δ u :=
  funext fun x => (two hu x).laplacian_CLM_comp_left (l := (ContinuousLinearMap.mul ℝ ℂ) c)

theorem smooth_shift (k : ℝ) {u : E → ℂ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (shift k u) :=
  (smooth_laplacian hu).add (contDiff_const.mul hu)

theorem shift_add (k : ℝ) {u v : E → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    shift k (u + v) = shift k u + shift k v := funext fun x => by
  simp only [shift, laplacian_add' hu hv, Pi.add_apply]; ring

theorem shift_smul (k : ℝ) (c : ℂ) {u : E → ℂ} (hu : ContDiff ℝ ∞ u) :
    shift k (c • u) = c • shift k u := funext fun x => by
  simp only [shift, laplacian_mul' c hu, Pi.smul_apply, smul_eq_mul]; ring

/-- The eigenspace, as a space of functions on the closed ball. -/
def eigenspace (bc : BC) (k : ℝ) (V : E → ℝ) (lam : ℝ) :
    Submodule ℂ (Metric.closedBall (0 : E) 1 → ℂ) where
  carrier := {f | ∃ u : E → ℂ, IsEigen bc k V lam u ∧ f = fun x : Metric.closedBall (0 : E) 1 => u x}
  zero_mem' := by
    have h0 : Δ (0 : E → ℂ) = 0 := by
      have := laplacian_mul' (d := d) 0 (u := 0) contDiff_zero_fun
      simpa using this
    refine ⟨0, ⟨contDiff_zero_fun, ?_, fun x _ => ?_⟩, rfl⟩
    · cases bc <;> intro x _
      · exact ⟨rfl, by simp⟩
      · exact ⟨rfl, by rw [h0]; rfl⟩
    · have h1 : shift k (0 : E → ℂ) = 0 := funext fun x => by simp [shift, h0]
      simp [op, h1]
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨u + v, ⟨hu.smooth.add hv.smooth, ?_, fun x hx => ?_⟩, rfl⟩
    · have h1 := hu.boundary
      have h2 := hv.boundary
      cases bc <;> intro x hx
      · refine ⟨by rw [Pi.add_apply, (h1 x hx).1, (h2 x hx).1, add_zero], ?_⟩
        rw [fderiv_add ((two hu.smooth x).differentiableAt (by norm_num))
          ((two hv.smooth x).differentiableAt (by norm_num)), ContinuousLinearMap.add_apply,
          (h1 x hx).2, (h2 x hx).2, add_zero]
      · refine ⟨by rw [Pi.add_apply, (h1 x hx).1, (h2 x hx).1, add_zero], ?_⟩
        rw [laplacian_add' hu.smooth hv.smooth, Pi.add_apply, (h1 x hx).2, (h2 x hx).2, add_zero]
    · have h1 := hu.equation x hx
      have h2 := hv.equation x hx
      simp only [op] at h1 h2 ⊢
      rw [shift_add k hu.smooth hv.smooth,
        shift_add k (smooth_shift k hu.smooth) (smooth_shift k hv.smooth)]
      simp only [Pi.add_apply]
      linear_combination h1 + h2
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩
    refine ⟨c • u, ⟨hu.smooth.const_smul c, ?_, fun x hx => ?_⟩, rfl⟩
    · have h1 := hu.boundary
      cases bc <;> intro x hx
      · refine ⟨by rw [Pi.smul_apply, (h1 x hx).1, smul_zero], ?_⟩
        rw [fderiv_const_smul ((two hu.smooth x).differentiableAt (by norm_num)),
          ContinuousLinearMap.smul_apply, (h1 x hx).2, smul_zero]
      · refine ⟨by rw [Pi.smul_apply, (h1 x hx).1, smul_zero], ?_⟩
        rw [laplacian_mul' c hu.smooth, Pi.smul_apply, (h1 x hx).2, smul_zero]
    · have h1 := hu.equation x hx
      simp only [op] at h1 ⊢
      rw [shift_smul k c hu.smooth, shift_smul k c (smooth_shift k hu.smooth)]
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination c * h1

/-! ### Isometries -/

theorem laplacian_comp (R : E ≃ₗᵢ[ℝ] E) {u : E → ℂ} (hu : ContDiff ℝ ∞ u) :
    Δ (u ∘ R) = Δ u ∘ R := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ ((stdOrthonormalBasis ℝ E).map R)]
  funext x
  simp only [Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := ContinuousLinearMap.iteratedFDeriv_comp_right (n := ∞)
    (R.toContinuousLinearEquiv : E →L[ℝ] E) hu x (i := 2)
    (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have h' : iteratedFDeriv ℝ 2 (u ∘ R) x = _ := h
  rw [h']
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> simp

theorem shift_comp (k : ℝ) (R : E ≃ₗᵢ[ℝ] E) {u : E → ℂ} (hu : ContDiff ℝ ∞ u) :
    shift k (u ∘ R) = shift k u ∘ R := funext fun x => by
  simp only [shift, laplacian_comp R hu, Function.comp_apply]

theorem fderiv_comp_radial (R : E ≃ₗᵢ[ℝ] E) {u : E → ℂ} (hu : ContDiff ℝ ∞ u) (x : E) :
    fderiv ℝ (u ∘ R) x x = fderiv ℝ u (R x) (R x) := by
  have h1 : HasFDerivAt (⇑R) (R.toContinuousLinearEquiv : E →L[ℝ] E) x := R.hasFDerivAt
  have h2 := ((two hu (R x)).differentiableAt (by norm_num)).hasFDerivAt.comp x h1
  rw [h2.fderiv]
  rfl

theorem IsEigen.comp {bc : BC} {k : ℝ} {V : E → ℝ} {lam : ℝ} {u : E → ℂ}
    (hu : IsEigen bc k V lam u) (R : E ≃ₗᵢ[ℝ] E) : IsEigen bc k (V ∘ R) lam (u ∘ R) := by
  refine ⟨hu.smooth.comp R.contDiff, ?_, fun x hx => ?_⟩
  · have h := hu.boundary
    have hs : ∀ x ∈ Metric.sphere (0 : E) 1, R x ∈ Metric.sphere (0 : E) 1 := fun x hx => by
      simpa using hx
    cases bc <;> intro x hx
    · exact ⟨(h _ (hs x hx)).1, by rw [fderiv_comp_radial R hu.smooth]; exact (h _ (hs x hx)).2⟩
    · exact ⟨(h _ (hs x hx)).1, by rw [laplacian_comp R hu.smooth]; exact (h _ (hs x hx)).2⟩
  · have h := hu.equation (R x) (by simpa using hx)
    simp only [op] at h ⊢
    rw [shift_comp k R hu.smooth, shift_comp k R (smooth_shift k hu.smooth)]
    exact h

/-- Composition with an isometry, on functions on the closed ball. -/
def ballComp (R : E ≃ₗᵢ[ℝ] E) :
    (Metric.closedBall (0 : E) 1 → ℂ) ≃ₗ[ℂ] (Metric.closedBall (0 : E) 1 → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ (R.toEquiv.subtypeEquiv fun x => by simp)

theorem ballComp_apply (R : E ≃ₗᵢ[ℝ] E) (u : E → ℂ) :
    ballComp R (fun x => u x) = fun x : Metric.closedBall (0 : E) 1 => (u ∘ R) x := rfl

/-- **Isospectrality.** Composition with `R` maps the eigenspaces of `V` onto those of `V ∘ R`. -/
theorem eigenspace_comp (bc : BC) (k : ℝ) (V : E → ℝ) (lam : ℝ) (R : E ≃ₗᵢ[ℝ] E) :
    (eigenspace bc k V lam).map (ballComp R).toLinearMap = eigenspace bc k (V ∘ R) lam := by
  ext f
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u ∘ R, hu.comp R, ballComp_apply R u⟩
  · rintro ⟨u, hu, rfl⟩
    have h1 : IsEigen bc k V lam (u ∘ R.symm) := by
      have := hu.comp R.symm
      have h2 : (V ∘ R) ∘ R.symm = V := funext fun x => by simp
      rwa [h2] at this
    refine ⟨fun x => (u ∘ R.symm) x, ⟨_, h1, rfl⟩, ?_⟩
    refine (ballComp_apply R (u ∘ R.symm)).trans (funext fun x => ?_)
    simp

/-! ### The counterexample -/

/-- The unit vector in the first direction. -/
def e₀ : E := EuclideanSpace.single 0 1

/-- The reflection `x₀ ↦ -x₀`. -/
def refl₀ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (e₀ : E))ᗮ.reflection

/-- The potential `V(x) = x₀`. -/
def V₀ (x : E) : ℝ := inner ℝ e₀ x

theorem V₀_refl (x : E) : V₀ (refl₀ x) = -V₀ x := by
  have h1 : refl₀ (e₀ : E) = -e₀ := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have h2 : refl₀ (refl₀ x) = x := Submodule.reflection_reflection _ x
  have h3 : inner ℝ (refl₀ (e₀ : E)) (refl₀ (refl₀ x)) = inner ℝ e₀ (refl₀ x) :=
    refl₀.inner_map_map _ _
  rw [h1, h2, inner_neg_left] at h3
  exact h3.symm

theorem refl₀_fix {x : E} (h : x 0 = 0) : refl₀ x = x := by
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, e₀, EuclideanSpace.inner_single_left]
  simp [h]

/-- **GC30.** For every `k` and both boundary conditions there are two smooth real potentials on the
unit ball of `ℝ^{d+1}`, different at some point of the ball, such that for every `lam` a linear
bijection maps one eigenspace onto the other; eigenvalues and multiplicities agree.  The bijection
is `u ↦ u ∘ R`, and it preserves the values of `u`, `∂_ν u`, `Δu`, `∂_ν Δu` at every boundary point
with `x₀ = 0`. -/
theorem gc30 (bc : BC) (k : ℝ) : ∃ (V W : E → ℝ) (R : E ≃ₗᵢ[ℝ] E),
    ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ W ∧ (∃ x ∈ Metric.ball (0 : E) 1, V x ≠ W x) ∧
    (∀ lam, (eigenspace bc k V lam).map (ballComp R).toLinearMap = eigenspace bc k W lam ∧
      Module.finrank ℂ (eigenspace bc k V lam) = Module.finrank ℂ (eigenspace bc k W lam)) ∧
    ∀ lam u, IsEigen bc k V lam u → IsEigen bc k W lam (u ∘ R) ∧
      ∀ x ∈ Metric.sphere (0 : E) 1, x 0 = 0 → (u ∘ R) x = u x ∧
        fderiv ℝ (u ∘ R) x x = fderiv ℝ u x x ∧ Δ (u ∘ R) x = Δ u x ∧
        fderiv ℝ (Δ (u ∘ R)) x x = fderiv ℝ (Δ u) x x := by
  have hV : ContDiff ℝ ∞ (V₀ : E → ℝ) := contDiff_const.inner ℝ contDiff_id
  refine ⟨V₀, V₀ ∘ refl₀, refl₀, hV, hV.comp (refl₀ (d := d)).contDiff, ⟨(1 / 2 : ℝ) • e₀, ?_, ?_⟩,
    fun lam => ⟨eigenspace_comp bc k V₀ lam refl₀, ?_⟩, fun lam u hu => ⟨hu.comp refl₀, ?_⟩⟩
  · rw [mem_ball_zero_iff, norm_smul, e₀, EuclideanSpace.norm_single]
    norm_num
  · rw [Function.comp_apply, V₀_refl]
    have : V₀ ((1 / 2 : ℝ) • (e₀ : E)) = 1 / 2 := by
      rw [V₀, inner_smul_right, real_inner_self_eq_norm_sq, e₀, EuclideanSpace.norm_single]
      norm_num
    rw [this]
    norm_num
  · rw [← eigenspace_comp bc k V₀ lam refl₀]
    exact (LinearEquiv.finrank_map_eq (ballComp refl₀) _).symm
  · intro x _ hx
    have hR := refl₀_fix hx
    refine ⟨by rw [Function.comp_apply, hR], by rw [fderiv_comp_radial _ hu.smooth, hR], ?_, ?_⟩
    · rw [laplacian_comp _ hu.smooth, Function.comp_apply, hR]
    · rw [laplacian_comp _ hu.smooth, fderiv_comp_radial _ (smooth_laplacian hu.smooth), hR]

end ReyesMath.GC30
