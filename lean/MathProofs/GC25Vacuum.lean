import Mathlib

/-!
# GC25: modes of Lorentz-covariant kernels

Momenta are `(ω, q) ∈ ℝ × ℝ^d`.  A finite system of linear field equations is a matrix `K(ω, q)`
whose entries are polynomial along lines (locality), and its physical modes are the momenta at which
the rank of `K` drops below its generic value; this covers gauge redundancies, for which `det K` may
vanish identically.

`masses_finite`: if `K` is covariant under proper orthochronous Lorentz transformations, the values
of `ω² - q²` on the physical modes form a finite set.  `no_quartic`: hence `ω² = m² + c q² + λ q⁴` on
an infinite set of wave numbers forces `c = 1` and `λ = 0`.
-/

open Set
noncomputable section
namespace ReyesMath.GC25

variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Energy-momentum space. -/
abbrev Mom (d : ℕ) := ℝ × EuclideanSpace ℝ (Fin d)

/-- Polynomial functions of a real variable. -/
def IsPoly (f : ℝ → ℂ) : Prop := ∃ P : Polynomial ℂ, ∀ x : ℝ, f x = P.eval (x : ℂ)

/-- Functions that are polynomial along every line. -/
def PolyFun (f : Mom d → ℂ) : Prop := ∀ p v, IsPoly fun x => f (p + x • v)

/-- The boost with rapidity `y` in the direction `e`. -/
def boost (e : E) (y : ℝ) (p : Mom d) : Mom d :=
  (Real.cosh y * p.1 + Real.sinh y * inner ℝ e p.2,
    p.2 + ((Real.cosh y - 1) * inner ℝ e p.2 + Real.sinh y * p.1) • e)

/-- Covariance under the boosts and the proper rotations, which generate the proper orthochronous
Lorentz group, with arbitrary invertible matrices acting on the field and equation indices. -/
structure Covariant (K : Mom d → Matrix (Fin n) (Fin n) ℂ) : Prop where
  boost : ∀ e : E, ‖e‖ = 1 → ∀ y, ∃ S S' : Matrix (Fin n) (Fin n) ℂ, IsUnit S.det ∧ IsUnit S'.det ∧
    ∀ p, K (boost e y p) = S * K p * S'
  rotation : ∀ R : E ≃ₗᵢ[ℝ] E, LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1 →
    ∃ S S' : Matrix (Fin n) (Fin n) ℂ, IsUnit S.det ∧ IsUnit S'.det ∧
      ∀ p : Mom d, K (p.1, R p.2) = S * K p * S'

/-- Momenta at which the field equations have more solutions than at generic momenta. -/
def PhysicalMode (K : Mom d → Matrix (Fin n) (Fin n) ℂ) (p : Mom d) : Prop :=
  ∃ p', (K p).rank < (K p').rank

/-! ### Polynomials along lines -/

theorem IsPoly.const (c : ℂ) : IsPoly fun _ => c := ⟨Polynomial.C c, by simp⟩
theorem IsPoly.add {f g : ℝ → ℂ} : IsPoly f → IsPoly g → IsPoly fun x => f x + g x := by
  rintro ⟨P, hP⟩ ⟨Q, hQ⟩
  exact ⟨P + Q, fun x => by simp [hP, hQ]⟩
theorem IsPoly.mul {f g : ℝ → ℂ} : IsPoly f → IsPoly g → IsPoly fun x => f x * g x := by
  rintro ⟨P, hP⟩ ⟨Q, hQ⟩
  exact ⟨P * Q, fun x => by simp [hP, hQ]⟩
theorem IsPoly.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} (h : ∀ i, IsPoly (f i)) :
    IsPoly fun x => ∑ i ∈ s, f i x := by
  choose P hP using h
  exact ⟨∑ i ∈ s, P i, fun x => by simp [hP, Polynomial.eval_finset_sum]⟩
theorem IsPoly.prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} (h : ∀ i, IsPoly (f i)) :
    IsPoly fun x => ∏ i ∈ s, f i x := by
  choose P hP using h
  exact ⟨∏ i ∈ s, P i, fun x => by simp [hP, Polynomial.eval_prod]⟩

theorem IsPoly.eq_zero {f : ℝ → ℂ} (h : IsPoly f) {s : Set ℝ} (hs : s.Infinite)
    (h0 : ∀ x ∈ s, f x = 0) (x : ℝ) : f x = 0 := by
  obtain ⟨P, hP⟩ := h
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P
      ((hs.image (Complex.ofReal_injective.injOn)).mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    show P.eval (y : ℂ) = 0
    rw [← hP, h0 y hy]
  rw [hP, hP0, Polynomial.eval_zero]

/-- The determinant of a compression of `K` is polynomial along lines. -/
theorem polyFun_det {r : ℕ} {K : Mom d → Matrix (Fin n) (Fin n) ℂ}
    (hK : ∀ i j, PolyFun fun p => K p i j) (A : Matrix (Fin r) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin r) ℂ) : PolyFun fun p => (A * K p * B).det := by
  intro p v
  have h1 : ∀ i j, IsPoly fun x : ℝ => (A * K (p + x • v) * B) i j := fun i j => by
    simp only [Matrix.mul_apply]
    exact IsPoly.sum _ fun k => (IsPoly.sum _ fun l => (IsPoly.const _).mul (hK l k p v)).mul
      (IsPoly.const _)
  simp only [Matrix.det_apply']
  exact IsPoly.sum _ fun σ => (IsPoly.const _).mul (IsPoly.prod _ fun i => h1 _ _)

/-- A nonvanishing compressed determinant detecting the rank. -/
theorem exists_compression (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (P : Matrix (Fin A.rank) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin A.rank) ℂ),
      (P * A * Q).det = 1 := by
  obtain ⟨f, hf⟩ : ∃ f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ), f = A.mulVecLin := ⟨_, rfl⟩
  have hr : Module.finrank ℂ (LinearMap.range f) = A.rank := by rw [hf, Matrix.rank]
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range f) hr
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range f).subtype
    (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ h),
    LinearMap.toMatrix' (g ∘ₗ b.equivFun.symm.toLinearMap), ?_⟩
  have hA : A = LinearMap.toMatrix' f := by rw [hf]; exact (LinearMap.toMatrix'_toLin' A).symm
  have hid : ((b.equivFun.toLinearMap ∘ₗ h) ∘ₗ f) ∘ₗ (g ∘ₗ b.equivFun.symm.toLinearMap) =
      LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    have h1 : f (g (b.equivFun.symm v)) = ((b.equivFun.symm v : LinearMap.range f) : Fin n → ℂ) :=
      congrArg Subtype.val (congrArg (fun φ : LinearMap.range f →ₗ[ℂ] LinearMap.range f =>
        φ (b.equivFun.symm v)) hg)
    have h2 : h ((b.equivFun.symm v : LinearMap.range f) : Fin n → ℂ) = b.equivFun.symm v :=
      congrArg (fun φ : LinearMap.range f →ₗ[ℂ] LinearMap.range f => φ (b.equivFun.symm v)) hh
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    rw [h1, h2, LinearEquiv.apply_symm_apply]
  have key : ∀ A' : Matrix (Fin n) (Fin n) ℂ, A' = LinearMap.toMatrix' f →
      (LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ h) * A' *
        LinearMap.toMatrix' (g ∘ₗ b.equivFun.symm.toLinearMap)).det = 1 := by
    rintro _ rfl
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, hid, LinearMap.toMatrix'_id,
      Matrix.det_one]
  exact key A hA

theorem det_eq_zero_of_rank_lt {r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : A.rank < r)
    (P : Matrix (Fin r) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin r) ℂ) : (P * A * Q).det = 0 := by
  by_contra hne
  have h1 : (P * A * Q).rank = r := by
    have := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne))
    simpa using this
  have h2 := (Matrix.rank_mul_le_left (P * A) Q).trans (Matrix.rank_mul_le_right P A)
  omega

theorem rank_conj {S A S' : Matrix (Fin n) (Fin n) ℂ} (hS : IsUnit S.det) (hS' : IsUnit S'.det) :
    (S * A * S').rank = A.rank := by
  rw [Matrix.rank_mul_eq_left_of_isUnit_det S' (S * A) hS',
    Matrix.rank_mul_eq_right_of_isUnit_det S A hS]

/-- Every vector can be rotated into the line spanned by a given unit vector. -/
theorem exists_rotation {e : E} (he : ‖e‖ = 1) (x : E) :
    ∃ R : E ≃ₗᵢ[ℝ] E, LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1 ∧ ∃ c : ℝ, R x = c • e := by
  have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; exact zero_ne_one he
  by_cases hx : x - ‖x‖ • e = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ E, LinearMap.det_id, ‖x‖, by simpa [sub_eq_zero] using hx⟩
  · have hdet : ∀ v : E, v ≠ 0 →
        LinearMap.det (((ℝ ∙ v)ᗮ.reflection).toLinearEquiv : E →ₗ[ℝ] E) = -1 := fun v hv => by
      refine ((ℝ ∙ v)ᗮ.det_reflection).trans ?_
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one]
    refine ⟨((ℝ ∙ (x - ‖x‖ • e))ᗮ.reflection).trans ((ℝ ∙ e)ᗮ.reflection), ?_, -‖x‖, ?_⟩
    · have h1 : ((((ℝ ∙ (x - ‖x‖ • e))ᗮ.reflection).trans ((ℝ ∙ e)ᗮ.reflection)).toLinearEquiv :
          E →ₗ[ℝ] E) = (((ℝ ∙ e)ᗮ.reflection).toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ
            (((ℝ ∙ (x - ‖x‖ • e))ᗮ.reflection).toLinearEquiv : E →ₗ[ℝ] E) := rfl
      rw [h1, LinearMap.det_comp, hdet _ hx, hdet _ he0]
      norm_num
    · rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_sub (by
        rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_norm]), map_smul,
        Submodule.reflection_orthogonalComplement_singleton_eq_neg, smul_neg, neg_smul]

/-! ### Finiteness of the spectrum -/

/-- The point with light-cone coordinates `ω + q = u`, `ω - q = v` in the direction `e`. -/
def lc (e : E) (u v : ℝ) : Mom d := ((u + v) / 2, ((u - v) / 2) • e)

theorem boost_lc {e : E} (he : ‖e‖ = 1) (u v y : ℝ) :
    boost e y (lc e u v) = lc e (u * Real.exp y) (v * Real.exp (-y)) := by
  have h1 : inner ℝ e (((u - v) / 2) • e) = (u - v) / 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
  have h2 := Real.cosh_add_sinh y
  have h3 := Real.cosh_sub_sinh y
  refine Prod.ext ?_ ?_
  · simp only [boost, lc, h1]
    rw [← h2, ← h3]
    ring
  · simp only [boost, lc, h1]
    rw [← add_smul, ← h2, ← h3]
    congr 1
    ring

/-- **Finitely many invariant masses.** -/
theorem masses_finite {K : Mom d → Matrix (Fin n) (Fin n) ℂ} (hK : ∀ i j, PolyFun fun p => K p i j)
    (hcov : Covariant K) {e : E} (he : ‖e‖ = 1) :
    {s : ℝ | ∃ ω q : ℝ, s = ω ^ 2 - q ^ 2 ∧ PhysicalMode K (ω, q • e)}.Finite := by
  by_contra hinf
  obtain ⟨S, hS⟩ : ∃ S, S = {s : ℝ | ∃ ω q : ℝ, s = ω ^ 2 - q ^ 2 ∧ PhysicalMode K (ω, q • e)} :=
    ⟨_, rfl⟩
  rw [← hS] at hinf
  -- a momentum of maximal rank in the plane spanned by time and `e`
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Mom d, ∀ p, (K p).rank ≤ (K p₀).rank := by
    have hfin : (range fun p => (K p).rank).Finite := (finite_Iic n).subset (by
      rintro _ ⟨p, rfl⟩
      simpa using Matrix.rank_le_card_width (K p))
    obtain ⟨_, ⟨p₀, rfl⟩, hm⟩ := exists_max_image _ id hfin ⟨_, 0, rfl⟩
    exact ⟨p₀, fun p => hm _ ⟨p, rfl⟩⟩
  obtain ⟨R, hR, c, hc⟩ := exists_rotation he p₀.2
  obtain ⟨T, T', hT, hT', hrot⟩ := hcov.rotation R hR
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : Mom d, p₁ = (p₀.1, c • e) := ⟨_, rfl⟩
  have hp₁r : ∀ p, (K p).rank ≤ (K p₁).rank := fun p => by
    have h1 := hrot p₀
    rw [hc, ← hp₁] at h1
    rw [h1, rank_conj hT hT']
    exact hp₀ p
  obtain ⟨A, B, hAB⟩ := exists_compression (K p₁)
  obtain ⟨D, hD⟩ : ∃ D : Mom d → ℂ, D = fun p => (A * K p * B).det := ⟨_, rfl⟩
  have hDp : PolyFun D := hD ▸ polyFun_det hK A B
  have hD0 : ∀ p, PhysicalMode K p → D p = 0 := by
    rintro p ⟨p', hp'⟩
    rw [hD]
    exact det_eq_zero_of_rank_lt (hp'.trans_le (hp₁r p')) A B
  have hmode : ∀ p y, PhysicalMode K p → PhysicalMode K (boost e y p) := by
    rintro p y ⟨p', hp'⟩
    obtain ⟨U, U', hU, hU', h⟩ := hcov.boost e he y
    exact ⟨p', by rw [h, rank_conj hU hU']; exact hp'⟩
  -- polynomial dependence on the light-cone coordinates
  have hlin1 : ∀ u v v' : ℝ, lc e u v + v' • lc e 0 1 = lc e u (v + v') := fun u v v' => by
    refine Prod.ext ?_ ?_
    · simp only [lc, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [lc, Prod.snd_add, Prod.smul_snd, smul_smul, ← add_smul]; congr 1; ring
  have hlin2 : ∀ u u' v : ℝ, lc e u v + u' • lc e 1 0 = lc e (u + u') v := fun u u' v => by
    refine Prod.ext ?_ ?_
    · simp only [lc, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [lc, Prod.snd_add, Prod.smul_snd, smul_smul, ← add_smul]; congr 1; ring
  have hpv : ∀ u, IsPoly fun v => D (lc e u v) := fun u => by
    have h := hDp (lc e u 0) (lc e 0 1)
    simpa only [hlin1, zero_add] using h
  have hpu : ∀ v, IsPoly fun u => D (lc e u v) := fun v => by
    have h := hDp (lc e 0 v) (lc e 1 0)
    simpa only [hlin2, zero_add] using h
  -- the invariant masses carried by modes with `ω + q > 0` and with `ω + q < 0`
  obtain ⟨Sg, hSg⟩ : ∃ Sg : ℝ → Set ℝ, Sg = fun σ =>
    {s | ∃ u v : ℝ, 0 < σ * u ∧ s = u * v ∧ PhysicalMode K (lc e u v)} := ⟨_, rfl⟩
  have hsplit : S \ {0} ⊆ Sg 1 ∪ Sg (-1) := by
    rintro s ⟨hs, hs0⟩
    rw [hS] at hs
    obtain ⟨ω, q, hsq, hm⟩ := hs
    have hlc : ((ω, q • e) : Mom d) = lc e (ω + q) (ω - q) := by
      refine Prod.ext ?_ ?_
      · simp only [lc]; ring
      · simp only [lc]; congr 1; ring
    have hprod : s = (ω + q) * (ω - q) := by rw [hsq]; ring
    have hu : ω + q ≠ 0 := fun h => hs0 (by rw [mem_singleton_iff, hprod, h, zero_mul])
    rw [hlc] at hm
    rw [hSg]
    rcases lt_or_gt_of_ne hu with h | h
    · exact Or.inr ⟨_, _, by linarith, hprod, hm⟩
    · exact Or.inl ⟨_, _, by linarith, hprod, hm⟩
  obtain ⟨σ, hσ, hσinf⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (Sg σ).Infinite := by
    by_contra hcon
    push_neg at hcon
    have h1 := not_infinite.1 (hcon 1 (Or.inl rfl))
    have h2 := not_infinite.1 (hcon (-1) (Or.inr rfl))
    exact hinf (((h1.union h2).subset hsplit).of_diff (finite_singleton 0))
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hz1 : ∀ U, 0 < σ * U → ∀ V, D (lc e U V) = 0 := by
    intro U hU
    have hU0 : U ≠ 0 := fun h => by rw [h, mul_zero] at hU; exact lt_irrefl _ hU
    refine (hpv U).eq_zero (s := (fun s => s / U) '' Sg σ)
      (hσinf.image fun a _ b _ hab => by
        have := congrArg (· * U) hab
        simpa [div_mul_cancel₀ _ hU0] using this) ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [hSg] at hs
    obtain ⟨u, v, hu, hsuv, hm⟩ := hs
    have hu0 : u ≠ 0 := fun h => by rw [h, mul_zero] at hu; exact lt_irrefl _ hu
    have hq : 0 < U / u := by
      have : U / u = σ * U / (σ * u) := by rw [mul_div_mul_left _ _ hσ0]
      rw [this]; positivity
    have h1 := hD0 _ (hmode _ (Real.log (U / u)) hm)
    rw [boost_lc he, Real.exp_log hq, Real.exp_neg, Real.exp_log hq] at h1
    have h2 : u * (U / u) = U := by field_simp
    have h3 : v * (U / u)⁻¹ = s / U := by rw [hsuv]; field_simp
    rw [h2, h3] at h1
    exact h1
  have hz2 : ∀ U V, D (lc e U V) = 0 := by
    intro U V
    refine (hpu V).eq_zero (s := (fun x => σ * x) '' Ioi 0)
      ((Ioi_infinite 0).image fun a _ b _ hab => mul_left_cancel₀ hσ0 hab) ?_ U
    rintro _ ⟨x, hx, rfl⟩
    refine hz1 _ ?_ V
    rw [← mul_assoc, hσσ, one_mul]
    exact hx
  have h1 : p₁ = lc e (p₀.1 + c) (p₀.1 - c) := by
    rw [hp₁]
    refine Prod.ext ?_ ?_
    · simp only [lc]; ring
    · simp only [lc]; congr 1; ring
  have h2 := hz2 (p₀.1 + c) (p₀.1 - c)
  rw [← h1, hD] at h2
  simp only [hAB] at h2
  exact one_ne_zero h2

/-- **GC25, Lorentz-invariant states.** A quartic dispersion relation `ω² = m² + c q² + λ q⁴` is
realized by the modes of a Lorentz-covariant kernel on infinitely many wave numbers, in particular
on an interval, only if `λ = 0` and `c = 1`. -/
theorem no_quartic {K : Mom d → Matrix (Fin n) (Fin n) ℂ} (hK : ∀ i j, PolyFun fun p => K p i j)
    (hcov : Covariant K) {e : E} (he : ‖e‖ = 1) {msq c lam : ℝ} {Q : Set ℝ} (hQ : Q.Infinite)
    (h : ∀ q ∈ Q, ∃ ω : ℝ, ω ^ 2 = msq + c * q ^ 2 + lam * q ^ 4 ∧ PhysicalMode K (ω, q • e)) :
    lam = 0 ∧ c = 1 := by
  obtain ⟨P, hP⟩ : ∃ P : Polynomial ℝ, P = Polynomial.C (c - 1) * Polynomial.X ^ 2 +
    Polynomial.C lam * Polynomial.X ^ 4 := ⟨_, rfl⟩
  have hfin := masses_finite hK hcov he
  have hmaps : MapsTo (fun q => msq + P.eval q) Q
      {s : ℝ | ∃ ω q : ℝ, s = ω ^ 2 - q ^ 2 ∧ PhysicalMode K (ω, q • e)} := by
    intro q hq
    obtain ⟨ω, h1, h2⟩ := h q hq
    refine ⟨ω, q, ?_, h2⟩
    rw [h1, hP]
    simp
    ring
  obtain ⟨s, hs⟩ : ∃ s, ((fun q => msq + P.eval q) ⁻¹' {s}).Infinite := by
    by_contra hcon
    push_neg at hcon
    exact hQ ((hfin.preimage' fun b _ => not_infinite.1 (hcon b)).subset hmaps)
  have hP0 : P = Polynomial.C (s - msq) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hs.mono ?_)
    intro q hq
    have hq' : msq + P.eval q = s := hq
    simp only [mem_setOf_eq, Polynomial.eval_C]
    linarith
  have h4 := congrArg (fun p => Polynomial.coeff p 4) hP0
  have h2 := congrArg (fun p => Polynomial.coeff p 2) hP0
  rw [hP] at h4 h2
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C] at h4 h2
  norm_num at h4 h2
  exact ⟨h4, by linarith⟩

end ReyesMath.GC25
