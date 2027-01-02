import Mathlib

/-!
# GC21: jets, Euler–Lagrange expression and canonical energy density

Calculus for second-derivative Lagrangians in the coordinates `φ, φ_μ, φ_{μν}`, with `μ, ν` in
`Option σ` and `none` the time index.  `ev μ` are the coordinate vectors of space-time `M`.
-/

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC21

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] {σ : Type*} [Fintype σ]
  [DecidableEq σ]

/-- The space of 2-jets `(φ, φ_μ, φ_{μν})`. -/
abbrev J (σ : Type*) := ℝ × (Option σ → ℝ) × (Option σ → Option σ → ℝ)

/-- The coordinate direction of `φ`. -/
def dU : J σ := (1, 0, 0)
/-- The coordinate direction of `φ_μ`. -/
def dP (μ : Option σ) : J σ := (0, Pi.single μ 1, 0)
/-- The coordinate direction of `φ_{μν}`. -/
def dH (μ ν : Option σ) : J σ := (0, 0, Pi.single μ (Pi.single ν 1))

/-- Partial derivatives on space-time. -/
def D (ev : Option σ → M) (μ : Option σ) (f : M → ℝ) (p : M) : ℝ := fderiv ℝ f p (ev μ)

/-- The 2-jet of a field. -/
def jet (ev : Option σ → M) (Φ : M → ℝ) (p : M) : J σ :=
  (Φ p, fun μ => D ev μ Φ p, fun μ ν => D ev μ (D ev ν Φ) p)

/-- Partial derivative of a function of the jet along a fixed direction. -/
def part (L : J σ → ℝ) (v : J σ) (j : J σ) : ℝ := fderiv ℝ L j v

/-- `∂²L/∂φ_tt²`. -/
def Laa (L : J σ → ℝ) (j : J σ) : ℝ := part (part L (dH none none)) (dH none none) j

/-- The Euler–Lagrange expression `L_φ - ∂_μ L_{φ_μ} + ∂_μ∂_ν L_{φ_{μν}}`. -/
def EL (ev : Option σ → M) (L : J σ → ℝ) (Φ : M → ℝ) (p : M) : ℝ :=
  part L dU (jet ev Φ p) - ∑ μ, D ev μ (fun y => part L (dP μ) (jet ev Φ y)) p +
    ∑ μ, ∑ ν, D ev μ (D ev ν fun y => part L (dH μ ν) (jet ev Φ y)) p

/-- The canonical energy density
`φ_t (L_{φ_t} - ∂_t L_{φ_tt} - ∂_i L_{φ_ti}) + φ_tt L_{φ_tt} - L`, normalized to vanish at `φ = 0`.
The mixed derivatives `φ_{ti}` and `φ_{it}` are separate coordinates, so both contribute. -/
def density (ev : Option σ → M) (L : J σ → ℝ) (Φ : M → ℝ) (p : M) : ℝ :=
  D ev none Φ p * (part L (dP none) (jet ev Φ p) -
      D ev none (fun y => part L (dH none none) (jet ev Φ y)) p -
      ∑ i, (D ev (some i) (fun y => part L (dH none (some i)) (jet ev Φ y)) p +
        D ev (some i) (fun y => part L (dH (some i) none) (jet ev Φ y)) p)) +
    D ev none (D ev none Φ) p * part L (dH none none) (jet ev Φ p) - (L (jet ev Φ p) - L 0)

/-! ### Calculus -/

theorem hd {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : X → G} (hf : ContDiff ℝ ∞ f) (p : X) :
    HasFDerivAt f (fderiv ℝ f p) p := (hf.differentiable (by simp) p).hasFDerivAt

theorem smooth_dir {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : X → G} (hf : ContDiff ℝ ∞ f) (v : X) :
    ContDiff ℝ ∞ fun p => fderiv ℝ f p v :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_part {L : J σ → ℝ} (hL : ContDiff ℝ ∞ L) (v : J σ) : ContDiff ℝ ∞ (part L v) :=
  smooth_dir hL v

theorem smooth_D (ev : Option σ → M) (μ : Option σ) {f : M → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (D ev μ f) := smooth_dir hf (ev μ)

theorem smooth_jet (ev : Option σ → M) {Φ : M → ℝ} (h : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (jet ev Φ) :=
  h.prodMk ((contDiff_pi.2 fun μ => smooth_D ev μ h).prodMk
    (contDiff_pi.2 fun μ => contDiff_pi.2 fun ν => smooth_D ev μ (smooth_D ev ν h)))

theorem D_add_smul (ev : Option σ → M) (μ : Option σ) {Φ Ψ : M → ℝ} (h : ContDiff ℝ ∞ Φ)
    (h' : ContDiff ℝ ∞ Ψ) (s : ℝ) :
    D ev μ (fun p => Φ p + s * Ψ p) = fun p => D ev μ Φ p + s * D ev μ Ψ p := by
  funext p
  have := ((hd h p).add ((hd h' p).const_mul s)).fderiv
  exact congrArg (fun T : M →L[ℝ] ℝ => T (ev μ)) this

theorem jet_add_smul (ev : Option σ → M) {Φ Ψ : M → ℝ} (h : ContDiff ℝ ∞ Φ)
    (h' : ContDiff ℝ ∞ Ψ) (s : ℝ) :
    jet ev (fun p => Φ p + s * Ψ p) = fun p => jet ev Φ p + s • jet ev Ψ p := by
  funext p
  refine Prod.ext rfl (Prod.ext (funext fun μ => ?_) (funext fun μ => funext fun ν => ?_))
  · exact congrFun (D_add_smul ev μ h h' s) p
  · show D ev μ (D ev ν _) p = _
    rw [D_add_smul ev ν h h' s, D_add_smul ev μ (smooth_D ev ν h) (smooth_D ev ν h') s]
    rfl

section General
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem chain1 {G : V → ℝ} (hG : ContDiff ℝ ∞ G) {c : M → V} (hc : ContDiff ℝ ∞ c) (p v : M) :
    fderiv ℝ (fun y => G (c y)) p v = fderiv ℝ G (c p) (fderiv ℝ c p v) :=
  congrArg (fun T : M →L[ℝ] ℝ => T v) ((hd hG (c p)).comp p (hd hc p)).fderiv

/-- Second derivative of a composition. -/
theorem chain2 {G : V → ℝ} (hG : ContDiff ℝ ∞ G) {c : M → V} (hc : ContDiff ℝ ∞ c) (p v w : M) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => G (c z)) y w) p v =
      fderiv ℝ (fderiv ℝ G) (c p) (fderiv ℝ c p v) (fderiv ℝ c p w) +
        fderiv ℝ G (c p) (fderiv ℝ (fderiv ℝ c) p v w) := by
  have e : (fun y => fderiv ℝ (fun z => G (c z)) y w) =
      fun y => fderiv ℝ G (c y) (fderiv ℝ c y w) := funext fun y => chain1 hG hc y w
  have hG1 : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (m := ∞) (by simp)
  have hc1 : ContDiff ℝ ∞ (fderiv ℝ c) := hc.fderiv_right (m := ∞) (by simp)
  have h1 := (hd hG1 (c p)).comp p (hd hc p)
  have h2 := (hd hc1 p).clm_apply (hasFDerivAt_const w p)
  have h4 := congrArg (fun T : M →L[ℝ] ℝ => T v) (h1.clm_apply h2).fderiv
  rw [e]
  refine h4.trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add,
    Function.comp_apply]
  rw [add_comm]

theorem fderiv_add_smul {c k : M → V} (hc : ContDiff ℝ ∞ c) (hk : ContDiff ℝ ∞ k) (s : ℝ) :
    fderiv ℝ (fun y => c y + s • k y) = fun y => fderiv ℝ c y + s • fderiv ℝ k y :=
  funext fun y => ((hd hc y).add ((hd hk y).const_smul s)).fderiv

theorem first_shift {G : V → ℝ} (hG : ContDiff ℝ ∞ G) {c k : M → V} (hc : ContDiff ℝ ∞ c)
    (hk : ContDiff ℝ ∞ k) {p : M} (h0 : k p = 0) (s : ℝ) (v : M) :
    fderiv ℝ (fun y => G (c y + s • k y)) p v =
      fderiv ℝ (fun y => G (c y)) p v + s * fderiv ℝ G (c p) (fderiv ℝ k p v) := by
  rw [chain1 hG (hc.add (contDiff_const.smul hk)), chain1 hG hc, fderiv_add_smul hc hk]
  simp only [h0, smul_zero, add_zero]
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, smul_eq_mul]

theorem second_shift {G : V → ℝ} (hG : ContDiff ℝ ∞ G) {c k : M → V} (hc : ContDiff ℝ ∞ c)
    (hk : ContDiff ℝ ∞ k) {p : M} (h0 : k p = 0) (h1 : fderiv ℝ k p = 0) (s : ℝ) (v w : M) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => G (c z + s • k z)) y w) p v =
      fderiv ℝ (fun y => fderiv ℝ (fun z => G (c z)) y w) p v +
        s * fderiv ℝ G (c p) (fderiv ℝ (fderiv ℝ k) p v w) := by
  have hc1 : ContDiff ℝ ∞ (fderiv ℝ c) := hc.fderiv_right (m := ∞) (by simp)
  have hk1 : ContDiff ℝ ∞ (fderiv ℝ k) := hk.fderiv_right (m := ∞) (by simp)
  rw [chain2 hG (hc.add (contDiff_const.smul hk)), chain2 hG hc, fderiv_add_smul hc hk,
    fderiv_add_smul hc1 hk1]
  simp only [h0, h1, smul_zero, add_zero]
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, map_add, map_smul, smul_eq_mul]
  ring

theorem hasFDerivAt_time (τ : M →L[ℝ] ℝ) (p y : M) : HasFDerivAt (fun y : M => τ (y - p)) τ y := by
  have h := τ.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const p)
  rwa [ContinuousLinearMap.comp_id] at h

theorem smooth_time (τ : M →L[ℝ] ℝ) (p : M) : ContDiff ℝ ∞ fun y : M => τ (y - p) :=
  τ.contDiff.comp (contDiff_id.sub contDiff_const)

theorem hasFDerivAt_pow (τ : M →L[ℝ] ℝ) (p y : M) (n : ℕ) (c : ℝ) :
    HasFDerivAt (fun y : M => c * τ (y - p) ^ (n + 1)) ((c * (n + 1) * τ (y - p) ^ n) • τ) y := by
  refine (((hasFDerivAt_time τ p y).pow (n + 1)).const_mul c).congr_fderiv ?_
  ext v
  simp
  ring

/-- Derivatives at the base point of a curve vanishing to second order. -/
theorem quartic_curve (τ : M →L[ℝ] ℝ) (p : M) (a b c : V) {f : M → V}
    (hf : f = fun y => (1 / 24 * τ (y - p) ^ (3 + 1)) • a +
      (1 / 6 * τ (y - p) ^ (2 + 1)) • b + (1 / 2 * τ (y - p) ^ (1 + 1)) • c) :
    f p = 0 ∧ fderiv ℝ f p = 0 ∧ ∀ v w, fderiv ℝ (fderiv ℝ f) p v w = (τ v * τ w) • c := by
  have h1 : fderiv ℝ f = fun y : M =>
      (1 / 6 * τ (y - p) ^ (2 + 1)) • τ.smulRight a +
        (1 / 2 * τ (y - p) ^ (1 + 1)) • τ.smulRight b +
          (1 * τ (y - p) ^ (0 + 1)) • τ.smulRight c := by
    funext y
    have h := (((hasFDerivAt_pow τ p y 3 (1 / 24)).smul_const a).add
      ((hasFDerivAt_pow τ p y 2 (1 / 6)).smul_const b)).add
      ((hasFDerivAt_pow τ p y 1 (1 / 2)).smul_const c)
    rw [hf]
    refine h.fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, smul_smul]
    push_cast
    congr 1
    · congr 1
      · congr 1; ring
      · congr 1; ring
    · congr 1; ring
  refine ⟨by rw [hf]; simp, by rw [h1]; simp, fun v w => ?_⟩
  have h := (((hasFDerivAt_pow τ p p 2 (1 / 6)).smul_const (τ.smulRight a)).add
      ((hasFDerivAt_pow τ p p 1 (1 / 2)).smul_const (τ.smulRight b))).add
      ((hasFDerivAt_pow τ p p 0 1).smul_const (τ.smulRight c))
  rw [h1]
  refine (congrArg (fun T : M →L[ℝ] M →L[ℝ] V => T v w) h.fderiv).trans ?_
  simp [smul_smul]

/-- Derivative of `τ • R` at a zero of `τ`. -/
theorem fderiv_time_smul (τ : M →L[ℝ] ℝ) {R : M → V} (hR : ContDiff ℝ ∞ R) {p : M} (hp : τ p = 0)
    (v : M) : fderiv ℝ (fun y => τ y • R y) p v = τ v • R p := by
  have h := congrArg (fun T : M →L[ℝ] V => T v) ((τ.hasFDerivAt (x := p)).smul (hd hR p)).fderiv
  refine h.trans ?_
  simp [hp]

end General

/-! ### The Euler–Lagrange expression and the fourth time derivative -/

/-- `τ` is the time coordinate of the frame. -/
structure TimeCovector (ev : Option σ → M) (τ : M →L[ℝ] ℝ) : Prop where
  time : τ (ev none) = 1
  space : ∀ i, τ (ev (some i)) = 0

theorem TimeCovector.outer {ev : Option σ → M} {τ : M →L[ℝ] ℝ} (h : TimeCovector ev τ) :
    ((0, 0, fun μ ν => τ (ev μ) * τ (ev ν)) : J σ) = dH none none := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun μ => funext fun ν => ?_))
  rcases μ with _ | i <;> rcases ν with _ | j <;> simp [dH, h.time, h.space]

/-- The function `(t - t₀)⁴/24`; its only nonvanishing derivative at time `t₀` is `∂_t⁴ = 1`. -/
def quartic (τ : M →L[ℝ] ℝ) (p : M) (y : M) : ℝ := 1 / 24 * τ (y - p) ^ (3 + 1)

theorem smooth_quartic (τ : M →L[ℝ] ℝ) (p : M) : ContDiff ℝ ∞ (quartic τ p) :=
  contDiff_const.mul ((smooth_time τ p).pow _)

theorem D_pow (ev : Option σ → M) (μ : Option σ) (τ : M →L[ℝ] ℝ) (p : M) (n : ℕ) (c : ℝ) :
    D ev μ (fun y : M => c * τ (y - p) ^ (n + 1)) =
      fun y => (c * (n + 1) * τ (ev μ)) * τ (y - p) ^ n := by
  funext y
  rw [D, (hasFDerivAt_pow τ p y n c).fderiv]
  simp
  ring

theorem jet_quartic {ev : Option σ → M} {τ : M →L[ℝ] ℝ} (h : TimeCovector ev τ) (p : M) :
    jet ev (quartic τ p) = fun y => (1 / 24 * τ (y - p) ^ (3 + 1)) • (dU : J σ) +
      (1 / 6 * τ (y - p) ^ (2 + 1)) • ((0, fun μ => τ (ev μ), 0) : J σ) +
        (1 / 2 * τ (y - p) ^ (1 + 1)) • dH none none := by
  have h1 : ∀ μ, D ev μ (quartic τ p) = fun y => (1 / 6 * τ (ev μ)) * τ (y - p) ^ (2 + 1) :=
    fun μ => by
      refine (D_pow ev μ τ p 3 (1 / 24)).trans (funext fun y => ?_)
      push_cast
      ring
  have h2 : ∀ μ ν, D ev μ (D ev ν (quartic τ p)) =
      fun y => 1 / 2 * τ (y - p) ^ (1 + 1) * (τ (ev μ) * τ (ev ν)) := fun μ ν => by
    rw [h1 ν]
    refine (D_pow ev μ τ p 2 _).trans (funext fun y => ?_)
    push_cast
    ring
  funext y
  rw [← h.outer]
  refine Prod.ext ?_ (Prod.ext (funext fun μ => ?_) (funext fun μ => funext fun ν => ?_))
  · simp [jet, dU, quartic]
  · show D ev μ (quartic τ p) y = _
    rw [h1]
    simp [dU]
    ring
  · show D ev μ (D ev ν (quartic τ p)) y = _
    rw [h2]
    simp [dU]

/-- **Dependence of the field equation on `∂_t⁴φ`.** -/
theorem EL_fourth {ev : Option σ → M} {τ : M →L[ℝ] ℝ} (hτ : TimeCovector ev τ) {L : J σ → ℝ}
    (hL : ContDiff ℝ ∞ L) {Φ : M → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (p : M) (s : ℝ) :
    EL ev L (fun y => Φ y + s * quartic τ p y) p = EL ev L Φ p + s * Laa L (jet ev Φ p) := by
  obtain ⟨hq0, hq1, hq2⟩ := quartic_curve τ p _ _ _ (jet_quartic hτ p)
  obtain ⟨k, hkdef⟩ : ∃ k, k = jet ev (quartic τ p) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = jet ev Φ := ⟨_, rfl⟩
  have hc : ContDiff ℝ ∞ c := hcdef ▸ smooth_jet ev hΦ
  have hk : ContDiff ℝ ∞ k := hkdef ▸ smooth_jet ev (smooth_quartic τ p)
  have hj : jet ev (fun y => Φ y + s * quartic τ p y) = fun y => c y + s • k y := by
    rw [jet_add_smul ev hΦ (smooth_quartic τ p), hcdef, hkdef]
  rw [← hkdef] at hq0 hq1 hq2
  have hj0 : c p + s • k p = c p := by rw [hq0, smul_zero, add_zero]
  have t1 : ∀ μ, D ev μ (fun y => part L (dP μ) (c y + s • k y)) p =
      D ev μ (fun y => part L (dP μ) (c y)) p := fun μ => by
    refine (first_shift (smooth_part hL (dP μ)) hc hk hq0 s (ev μ)).trans ?_
    rw [hq1, ContinuousLinearMap.zero_apply, map_zero, mul_zero, add_zero]
    rfl
  have t2 : ∀ μ ν, D ev μ (D ev ν fun y => part L (dH μ ν) (c y + s • k y)) p =
      D ev μ (D ev ν fun y => part L (dH μ ν) (c y)) p +
        s * ((τ (ev μ) * τ (ev ν)) * part (part L (dH μ ν)) (dH none none) (c p)) := by
    intro μ ν
    refine (second_shift (smooth_part hL (dH μ ν)) hc hk hq0 hq1 s (ev μ) (ev ν)).trans ?_
    rw [hq2, map_smul, smul_eq_mul]
    rfl
  rw [EL, EL, hj, ← hcdef]
  simp only [hj0, t1, t2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have t3 : ∑ μ : Option σ, ∑ ν : Option σ, (τ (ev μ) * τ (ev ν)) *
      part (part L (dH μ ν)) (dH none none) (c p) = Laa L (c p) := by
    rw [Fintype.sum_option, Fintype.sum_option]
    simp [hτ.time, hτ.space, Laa]
  rw [t3]
  ring

/-! ### The energy density and the third time derivative -/

/-- The function `t³/6 · X`. -/
def cubic (τ : M →L[ℝ] ℝ) (X : M → ℝ) (y : M) : ℝ := 1 / 6 * τ y ^ 3 * X y

theorem smooth_cubic (τ : M →L[ℝ] ℝ) {X : M → ℝ} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (cubic τ X) := (contDiff_const.mul (τ.contDiff.pow 3)).mul hX

theorem jet_cubic_facts {ev : Option σ → M} {τ : M →L[ℝ] ℝ} (hτ : TimeCovector ev τ) {X : M → ℝ}
    (hX : ContDiff ℝ ∞ X) {p : M} (hp : τ p = 0) :
    jet ev (cubic τ X) p = 0 ∧
      ∀ v, fderiv ℝ (jet ev (cubic τ X)) p v = (τ v * X p) • dH none none := by
  have hτs : ContDiff ℝ ∞ (τ : M → ℝ) := τ.contDiff
  obtain ⟨B, hB⟩ : ∃ B : Option σ → M → ℝ,
    B = fun ν y => 1 / 2 * X y * τ (ev ν) + 1 / 6 * τ y * D ev ν X y := ⟨_, rfl⟩
  have hBs : ∀ ν, ContDiff ℝ ∞ (B ν) := fun ν => by
    rw [hB]
    exact ((contDiff_const.mul hX).mul contDiff_const).add
      ((contDiff_const.mul hτs).mul (smooth_D ev ν hX))
  have h1 : ∀ ν, D ev ν (cubic τ X) = fun y => τ y ^ 2 * B ν y := fun ν => by
    funext y
    have h := (((τ.hasFDerivAt (x := y)).pow 3).const_mul (1 / 6 : ℝ)).mul (hd hX y)
    refine (congrArg (fun T : M →L[ℝ] ℝ => T (ev ν)) h.fderiv).trans ?_
    simp [hB, D]
    ring
  have h2 : ∀ μ ν, D ev μ (D ev ν (cubic τ X)) =
      fun y => τ y * (2 * τ (ev μ) * B ν y + τ y * D ev μ (B ν) y) := fun μ ν => by
    rw [h1 ν]
    funext y
    have h := ((τ.hasFDerivAt (x := y)).pow 2).mul (hd (hBs ν) y)
    refine (congrArg (fun T : M →L[ℝ] ℝ => T (ev μ)) h.fderiv).trans ?_
    simp [D]
    ring
  obtain ⟨R, hR⟩ : ∃ R : M → J σ, R = fun y => (1 / 6 * τ y ^ 2 * X y, fun ν => τ y * B ν y,
    fun μ ν => 2 * τ (ev μ) * B ν y + τ y * D ev μ (B ν) y) := ⟨_, rfl⟩
  have hRs : ContDiff ℝ ∞ R := by
    rw [hR]
    exact ((contDiff_const.mul (hτs.pow 2)).mul hX).prodMk ((contDiff_pi.2 fun ν =>
      hτs.mul (hBs ν)).prodMk (contDiff_pi.2 fun μ => contDiff_pi.2 fun ν =>
        (contDiff_const.mul (hBs ν)).add (hτs.mul (smooth_D ev μ (hBs ν)))))
  have hjet : jet ev (cubic τ X) = fun y => τ y • R y := by
    funext y
    refine Prod.ext ?_ (Prod.ext (funext fun μ => ?_) (funext fun μ => funext fun ν => ?_))
    · simp [jet, cubic, hR]
      ring
    · show D ev μ (cubic τ X) y = _
      rw [h1, hR]
      simp
      ring
    · show D ev μ (D ev ν (cubic τ X)) y = _
      rw [h2, hR]
      simp
  have hRp : R p = X p • dH none none := by
    rw [hR, ← hτ.outer]
    refine Prod.ext ?_ (Prod.ext (funext fun μ => ?_) (funext fun μ => funext fun ν => ?_))
    · simp [hp]
    · simp [hp]
    · simp [hp, hB]
      ring
  refine ⟨by rw [hjet]; simp [hp], fun v => ?_⟩
  rw [hjet, fderiv_time_smul τ hRs hp, hRp, smul_smul]

/-- **Dependence of the canonical energy on `∂_t³φ`.** -/
theorem density_cubic {ev : Option σ → M} {τ : M →L[ℝ] ℝ} (hτ : TimeCovector ev τ) {L : J σ → ℝ}
    (hL : ContDiff ℝ ∞ L) {Φ X : M → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hX : ContDiff ℝ ∞ X) {p : M}
    (hp : τ p = 0) (s : ℝ) :
    density ev L (fun y => Φ y + s * cubic τ X y) p =
      density ev L Φ p - s * (D ev none Φ p * X p * Laa L (jet ev Φ p)) := by
  obtain ⟨hq0, hq1⟩ := jet_cubic_facts hτ hX hp
  obtain ⟨k, hkdef⟩ : ∃ k, k = jet ev (cubic τ X) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = jet ev Φ := ⟨_, rfl⟩
  have hc : ContDiff ℝ ∞ c := hcdef ▸ smooth_jet ev hΦ
  have hk : ContDiff ℝ ∞ k := hkdef ▸ smooth_jet ev (smooth_cubic τ hX)
  have hj : jet ev (fun y => Φ y + s * cubic τ X y) = fun y => c y + s • k y := by
    rw [jet_add_smul ev hΦ (smooth_cubic τ hX), hcdef, hkdef]
  rw [← hkdef] at hq0 hq1
  have hj0 : c p + s • k p = c p := by rw [hq0, smul_zero, add_zero]
  have t : ∀ (w : J σ) (μ : Option σ), D ev μ (fun y => part L w (c y + s • k y)) p =
      D ev μ (fun y => part L w (c y)) p +
        s * ((τ (ev μ) * X p) * part (part L w) (dH none none) (c p)) := by
    intro w μ
    refine (first_shift (smooth_part hL w) hc hk hq0 s (ev μ)).trans ?_
    rw [hq1, map_smul, smul_eq_mul]
    rfl
  have f1 : D ev none (fun y => Φ y + s * cubic τ X y) p = D ev none Φ p := by
    have h := congrFun hj p
    rw [hj0, hcdef] at h
    exact congrArg (fun j : J σ => j.2.1 none) h
  have f2 : D ev none (D ev none fun y => Φ y + s * cubic τ X y) p = D ev none (D ev none Φ) p := by
    have h := congrFun hj p
    rw [hj0, hcdef] at h
    exact congrArg (fun j : J σ => j.2.2 none none) h
  rw [density, density, f1, f2, hj, ← hcdef]
  simp only [hj0, t, hτ.time, hτ.space, zero_mul, mul_zero, add_zero, one_mul, Laa]
  ring

end ReyesMath.GC21
