import MathProofs.GC21Jets

/-!
# GC21: no healthy genuinely fourth-order scalar Lagrangian

Space-time is `ℝ × ℝ^d`; a translation-invariant second-derivative Lagrangian is a smooth function
`L` of the jet coordinates `φ, φ_μ, φ_{μν}`, polynomials of total degree at most four being the case
asked for (`gc21_polynomial`).  Its canonical (Ostrogradsky) Hamiltonian `energy L` is evaluated on
Cauchy data that are smooth and compactly supported in space and is normalized by `energy L 0 = 0`.

* `energy_unbounded`: if `∂²L/∂φ_tt²` does not vanish identically on jets of fields, the canonical
  Hamiltonian is unbounded below; there is no constraint that removes the instability.
* `EL_fourth` (in `GC21Jets`): changing only `∂_t⁴φ` at a point by `s` changes the Euler–Lagrange
  expression at that point by exactly `s ∂²L/∂φ_tt²`.
* `gc21`: the class of nondegenerate models with Hamiltonian bounded below is empty, and the field
  equation of every model with Hamiltonian bounded below does not involve `∂_t⁴φ`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC21

variable {d : ℕ}
local notation "Ex" => EuclideanSpace ℝ (Fin d)
local notation "M" => ℝ × EuclideanSpace ℝ (Fin d)

/-- Coordinate vectors of space-time; `none` is time. -/
def ev : Option (Fin d) → M
  | none => (1, 0)
  | some i => (0, EuclideanSpace.single i 1)

/-- Coordinate covectors. -/
def θ : Option (Fin d) → (M →L[ℝ] ℝ)
  | none => ContinuousLinearMap.fst ℝ ℝ Ex
  | some i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ Ex)

theorem θ_ev (μ ν : Option (Fin d)) : θ μ (ev ν) = if μ = ν then 1 else 0 := by
  rcases μ with _ | i <;> rcases ν with _ | j <;> simp [θ, ev, Pi.single_apply]

theorem timeCovector : TimeCovector (ev (d := d)) (θ none) :=
  ⟨by simp [θ_ev], fun i => by simp [θ_ev]⟩

/-- Smooth fields on space-time with spatially compact support. -/
structure Field (Φ : M → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  support : ∃ K : Set Ex, IsCompact K ∧ ∀ t x, x ∉ K → Φ (t, x) = 0

/-- The canonical Hamiltonian at time `0`. -/
def energy (L : J (Fin d) → ℝ) (Φ : M → ℝ) : ℝ := ∫ x : Ex, density ev L Φ (0, x)

/-- Jets of fields have symmetric second derivatives. -/
def Sym (j : J (Fin d)) : Prop := ∀ μ ν, j.2.2 μ ν = j.2.2 ν μ

/-- Nondegeneracy: `∂²L/∂φ_tt²` does not vanish identically on jets of fields. -/
def Nondegenerate (L : J (Fin d) → ℝ) : Prop := ∃ j, Sym j ∧ Laa L j ≠ 0

/-- The canonical Hamiltonian is bounded below. -/
def BoundedBelow (L : J (Fin d) → ℝ) : Prop := ∃ B, ∀ Φ, Field Φ → B ≤ energy L Φ

/-! ### Realization of jets -/

theorem D_congr {f g : M → ℝ} {p : M} (h : f =ᶠ[𝓝 p] g) (μ : Option (Fin d)) :
    D ev μ f =ᶠ[𝓝 p] D ev μ g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [D, D, hy]

theorem jet_congr {f g : M → ℝ} {p : M} (h : f =ᶠ[𝓝 p] g) : jet ev f p = jet ev g p :=
  Prod.ext h.eq_of_nhds (Prod.ext (funext fun μ => (D_congr h μ).eq_of_nhds)
    (funext fun μ => funext fun ν => (D_congr (D_congr h ν) μ).eq_of_nhds))

theorem jet_quadratic (c : ℝ) (l : M →L[ℝ] ℝ) (B : M →L[ℝ] M →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v) :
    jet ev (fun y => c + l y + 1 / 2 * B y y) 0 =
      (c, fun μ => l (ev μ), fun μ ν => B (ev μ) (ev ν)) := by
  have h1 : ∀ ν, D ev ν (fun y => c + l y + 1 / 2 * B y y) = fun y => l (ev ν) + B y (ev ν) := by
    intro ν
    funext y
    have h := ((l.hasFDerivAt (x := y)).const_add c).add
      (((B.hasFDerivAt (x := y)).clm_apply (hasFDerivAt_id y)).const_mul (1 / 2 : ℝ))
    refine (congrArg (fun T : M →L[ℝ] ℝ => T (ev ν)) h.fderiv).trans ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply,
      id_eq, smul_eq_mul, hB (ev ν) y]
    ring
  refine Prod.ext (by simp [jet]) (Prod.ext (funext fun μ => ?_) (funext fun μ => funext fun ν => ?_))
  · show D ev μ _ 0 = _
    rw [h1]
    simp
  · show D ev μ (D ev ν _) 0 = _
    rw [h1]
    have h := ((B.flip (ev ν)).hasFDerivAt (x := (0 : M))).const_add (l (ev ν))
    exact congrArg (fun T : M →L[ℝ] ℝ => T (ev μ)) h.fderiv

/-- Every symmetric jet is the jet at the origin of a field with spatially compact support. -/
theorem exists_field {j : J (Fin d)} (hj : Sym j) :
    ∃ Φ : M → ℝ, Field Φ ∧ jet ev Φ 0 = j := by
  obtain ⟨l, hl⟩ : ∃ l : M →L[ℝ] ℝ, l = ∑ μ, j.2.1 μ • θ μ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : M →L[ℝ] M →L[ℝ] ℝ,
    B = ∑ μ, ∑ ν, j.2.2 μ ν • (θ μ).smulRight (θ ν) := ⟨_, rfl⟩
  have hBv : ∀ v w, B v w = ∑ μ, ∑ ν, j.2.2 μ ν * (θ μ v * θ ν w) := fun v w => by
    rw [hB]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have hBs : ∀ v w, B v w = B w v := fun v w => by
    rw [hBv, hBv, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hj ν μ]
    ring
  let b : ContDiffBump (0 : Ex) := ⟨1, 2, one_pos, one_lt_two⟩
  have hPs : ContDiff ℝ ∞ fun y : M => j.1 + l y + 1 / 2 * B y y :=
    (contDiff_const.add l.contDiff).add (contDiff_const.mul (B.contDiff.clm_apply contDiff_id))
  refine ⟨fun y => b y.2 * (j.1 + l y + 1 / 2 * B y y), ⟨(b.contDiff.comp contDiff_snd).mul hPs,
    Metric.closedBall 0 2, isCompact_closedBall _ _, fun t x hx => ?_⟩, ?_⟩
  · have hz : b x = 0 := b.zero_of_le_dist (by
      have : ¬ dist x 0 ≤ 2 := fun h => hx (Metric.mem_closedBall.2 h)
      exact (not_le.1 this).le)
    simp [hz]
  · have hev : (fun y : M => b y.2 * (j.1 + l y + 1 / 2 * B y y)) =ᶠ[𝓝 (0 : M)]
        fun y => j.1 + l y + 1 / 2 * B y y := by
      have h1 : ∀ᶠ y : M in 𝓝 (0 : M), b y.2 = 1 :=
        (continuous_snd.tendsto (0 : M)).eventually b.eventuallyEq_one
      filter_upwards [h1] with y hy
      rw [hy, one_mul]
    rw [jet_congr hev, jet_quadratic _ _ _ hBs]
    refine Prod.ext rfl (Prod.ext (funext fun μ => ?_) (funext fun μ => funext fun ν => ?_))
    · simp only [hl, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, θ_ev, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · simp only [hBv, θ_ev, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]

/-! ### The Hamiltonian -/

theorem smooth_density {L : J (Fin d) → ℝ} (hL : ContDiff ℝ ∞ L) {Φ : M → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (density ev L Φ) := by
  have hj := smooth_jet ev hΦ
  have hp : ∀ w, ContDiff ℝ ∞ fun y => part L w (jet ev Φ y) := fun w => (smooth_part hL w).comp hj
  unfold density
  exact (((smooth_D ev none hΦ).mul (((hp _).sub (smooth_D ev none (hp _))).sub
    (ContDiff.sum fun i _ => (smooth_D ev (some i) (hp _)).add (smooth_D ev (some i) (hp _))))).add
    ((smooth_D ev none (smooth_D ev none hΦ)).mul (hp _))).sub ((hL.comp hj).sub contDiff_const)

/-- Outside the support of the field, the jet vanishes. -/
theorem jet_outside {Φ : M → ℝ} {K : Set Ex} (hK : IsCompact K) (h : ∀ t x, x ∉ K → Φ (t, x) = 0)
    (t : ℝ) {x : Ex} (hx : x ∉ K) : jet ev Φ (t, x) = 0 := by
  have hz : Φ =ᶠ[𝓝 (t, x)] fun _ => 0 := by
    have ho : ∀ᶠ y : M in 𝓝 (t, x), y.2 ∉ K :=
      (continuous_snd.tendsto (t, x)).eventually (hK.isClosed.isOpen_compl.mem_nhds hx)
    filter_upwards [ho] with y hy
    exact h y.1 y.2 hy
  rw [jet_congr hz]
  have h0 : ∀ μ, D ev μ (fun _ : M => (0 : ℝ)) = fun _ => 0 := fun μ => funext fun y => by simp [D]
  refine Prod.ext rfl (Prod.ext (funext fun μ => ?_) (funext fun μ => funext fun ν => ?_))
  · exact congrFun (h0 μ) _
  · show D ev μ (D ev ν _) _ = _
    rw [h0, h0]
    rfl

theorem density_outside (L : J (Fin d) → ℝ) {Φ : M → ℝ} {K : Set Ex} (hK : IsCompact K)
    (h : ∀ t x, x ∉ K → Φ (t, x) = 0) {x : Ex} (hx : x ∉ K) : density ev L Φ (0, x) = 0 := by
  have hj := jet_outside hK h 0 hx
  have h1 : D ev none Φ ((0 : ℝ), x) = 0 := congrArg (fun j : J (Fin d) => j.2.1 none) hj
  have h2 : D ev none (D ev none Φ) ((0 : ℝ), x) = 0 :=
    congrArg (fun j : J (Fin d) => j.2.2 none none) hj
  rw [density, h1, h2, hj]
  simp

/-- **Ostrogradsky instability on all nondegenerate models.** -/
theorem energy_unbounded {L : J (Fin d) → ℝ} (hL : ContDiff ℝ ∞ L) (hn : Nondegenerate L) :
    ¬ BoundedBelow L := by
  obtain ⟨j₀, hj₀, hne₀⟩ := hn
  have hLaa : ContDiff ℝ ∞ (Laa L) := smooth_part (smooth_part hL _) _
  -- a nearby jet with nonzero velocity
  obtain ⟨j, hj, hne, hv⟩ : ∃ j, Sym j ∧ Laa L j ≠ 0 ∧ j.2.1 none ≠ 0 := by
    by_cases h0 : j₀.2.1 none = 0
    · have hc : Continuous fun δ : ℝ => Laa L (j₀ + δ • dP none) :=
        hLaa.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have h1 : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), Laa L (j₀ + δ • dP none) ≠ 0 :=
        (hc.continuousAt.eventually_ne (by simpa using hne₀)).filter_mono nhdsWithin_le_nhds
      obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
      refine ⟨j₀ + δ • dP none, fun μ ν => ?_, h2, ?_⟩
      · simpa [dP] using hj₀ μ ν
      · have h4 : δ ≠ 0 := h3
        simpa [dP, h0] using h4
    · exact ⟨j₀, hj₀, hne₀, h0⟩
  obtain ⟨Φ, ⟨hΦ, K, hK, hsupp⟩, hjet⟩ := exists_field hj
  obtain ⟨X, hX⟩ : ∃ X : M → ℝ, X = fun y => D ev none Φ y * Laa L (jet ev Φ y) := ⟨_, rfl⟩
  have hXs : ContDiff ℝ ∞ X := by
    rw [hX]; exact (smooth_D ev none hΦ).mul (hLaa.comp (smooth_jet ev hΦ))
  have hXsupp : ∀ t x, x ∉ K → X (t, x) = 0 := fun t x hx => by
    have h1 : D ev none Φ (t, x) = 0 :=
      congrArg (fun j : J (Fin d) => j.2.1 none) (jet_outside hK hsupp t hx)
    rw [hX]
    simp [h1]
  have hslice : Continuous fun x : Ex => ((0 : ℝ), x) := by fun_prop
  have hfield : ∀ s : ℝ, Field fun y => Φ y + s * cubic (θ none) X y := fun s =>
    ⟨hΦ.add (contDiff_const.mul (smooth_cubic _ hXs)), K, hK, fun t x hx => by
      simp [cubic, hsupp t x hx, hXsupp t x hx]⟩
  have hint0 : Integrable fun x : Ex => density ev L Φ (0, x) :=
    ((smooth_density hL hΦ).continuous.comp hslice).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => density_outside L hK hsupp hx)
  have hqc : Continuous fun x : Ex => X (0, x) ^ 2 := (hXs.continuous.comp hslice).pow 2
  have hqs : HasCompactSupport fun x : Ex => X (0, x) ^ 2 :=
    HasCompactSupport.intro hK fun x hx => by simp [hXsupp 0 x hx]
  have hpos : 0 < ∫ x : Ex, X (0, x) ^ 2 := by
    refine hqc.integral_pos_of_hasCompactSupport_nonneg_nonzero hqs (x := 0)
      (fun x => by positivity) ?_
    have h1 : X ((0 : ℝ), (0 : Ex)) = j.2.1 none * Laa L j := by
      have h2 : jet ev Φ ((0 : ℝ), (0 : Ex)) = j := hjet
      have h3 : D ev none Φ ((0 : ℝ), (0 : Ex)) = j.2.1 none :=
        congrArg (fun j : J (Fin d) => j.2.1 none) h2
      rw [hX]
      simp only [h2, h3]
    rw [h1]
    exact pow_ne_zero 2 (mul_ne_zero hv hne)
  have hE : ∀ s : ℝ, energy L (fun y => Φ y + s * cubic (θ none) X y) =
      energy L Φ - s * ∫ x : Ex, X (0, x) ^ 2 := by
    intro s
    rw [energy, energy, ← integral_const_mul, ← integral_sub hint0
      ((hqc.integrable_of_hasCompactSupport hqs).const_mul s)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 := density_cubic timeCovector hL hΦ hXs (p := ((0 : ℝ), x)) (by simp [θ]) s
    refine h1.trans ?_
    have h2 : D ev none Φ (0, x) * X (0, x) * Laa L (jet ev Φ (0, x)) = X (0, x) ^ 2 := by
      rw [hX]; ring
    rw [h2]
  rintro ⟨B, hB⟩
  have h1 := hB _ (hfield ((energy L Φ - B + 1) / ∫ x : Ex, X (0, x) ^ 2))
  rw [hE, div_mul_cancel₀ _ hpos.ne'] at h1
  linarith

/-- **The field equation involves `∂_t⁴φ` exactly for nondegenerate models.** -/
theorem fourth_order_iff {L : J (Fin d) → ℝ} (hL : ContDiff ℝ ∞ L) :
    Nondegenerate L ↔ ∃ Φ : M → ℝ, ContDiff ℝ ∞ Φ ∧ ∃ p s,
      EL ev L (fun y => Φ y + s * quartic (θ none) p y) p ≠ EL ev L Φ p := by
  constructor
  · rintro ⟨j, hj, hne⟩
    obtain ⟨Φ, hΦ, hjet⟩ := exists_field hj
    refine ⟨Φ, hΦ.smooth, 0, 1, fun h => hne ?_⟩
    rw [EL_fourth timeCovector hL hΦ.smooth, hjet] at h
    linarith
  · rintro ⟨Φ, hΦ, p, s, h⟩
    refine ⟨jet ev Φ p, fun μ ν => ?_, fun h0 => h ?_⟩
    · have hs : ∀ a b : Option (Fin d), D ev a (D ev b Φ) p =
          fderiv ℝ (fderiv ℝ Φ) p (ev a) (ev b) := fun a b => by
        have h1 : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (m := ∞) (by simp)
        have h2 := (hd h1 p).clm_apply (hasFDerivAt_const (ev b) p)
        refine (congrArg (fun T : M →L[ℝ] ℝ => T (ev a)) h2.fderiv).trans ?_
        simp
      show D ev μ (D ev ν Φ) p = D ev ν (D ev μ Φ) p
      rw [hs, hs]
      exact second_derivative_symmetric (fun y => hd hΦ y)
        (hd (hΦ.fderiv_right (m := ∞) (by simp)) p) _ _
    · rw [EL_fourth timeCovector hL hΦ, h0, mul_zero, add_zero]

/-- **GC21.** For every smooth translation-invariant `L(φ, ∂φ, ∂²φ)`:
nondegenerate models have canonical Hamiltonian unbounded below, and a model whose Hamiltonian is
bounded below has a field equation in which `∂_t⁴φ` does not occur. -/
theorem gc21 {L : J (Fin d) → ℝ} (hL : ContDiff ℝ ∞ L) :
    (Nondegenerate L → ¬ BoundedBelow L) ∧
      (BoundedBelow L → ∀ Φ : M → ℝ, ContDiff ℝ ∞ Φ → ∀ p s,
        EL ev L (fun y => Φ y + s * quartic (θ none) p y) p = EL ev L Φ p) := by
  refine ⟨energy_unbounded hL, fun hb Φ hΦ p s => ?_⟩
  by_contra h
  exact energy_unbounded hL ((fourth_order_iff hL).2 ⟨Φ, hΦ, p, s, h⟩) hb

/-! ### Polynomial Lagrangians -/

/-- Names of the jet coordinates. -/
inductive Var (d : ℕ)
  | u : Var d
  | p (μ : Option (Fin d)) : Var d
  | h (μ ν : Option (Fin d)) : Var d

/-- Values of the jet coordinates. -/
def Var.val (j : J (Fin d)) : Var d → ℝ
  | .u => j.1
  | .p μ => j.2.1 μ
  | .h μ ν => j.2.2 μ ν

/-- The Lagrangian given by a polynomial in `φ, φ_μ, φ_{μν}`. -/
def polyL (P : MvPolynomial (Var d) ℝ) (j : J (Fin d)) : ℝ := MvPolynomial.eval (Var.val j) P

theorem smooth_polyL (P : MvPolynomial (Var d) ℝ) : ContDiff ℝ ∞ (polyL P) := by
  unfold polyL
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p v hp =>
      have h1 : ContDiff ℝ ∞ fun j : J (Fin d) => j.2.1 := contDiff_fst.comp contDiff_snd
      have h2 : ContDiff ℝ ∞ fun j : J (Fin d) => j.2.2 := contDiff_snd.comp contDiff_snd
      have hv : ContDiff ℝ ∞ fun j : J (Fin d) => Var.val j v := by
        cases v with
        | u => exact contDiff_fst
        | p μ => exact contDiff_pi.1 h1 μ
        | h μ ν => exact contDiff_pi.1 (contDiff_pi.1 h2 μ) ν
      simpa using hp.mul hv

/-- **GC21 in the stated class.** Among polynomial Lagrangians of total degree at most four, no
nondegenerate model has a canonical Hamiltonian bounded below, and none whose Hamiltonian is bounded
below has genuinely fourth-order time dynamics. -/
theorem gc21_polynomial (P : MvPolynomial (Var d) ℝ) (_ : P.totalDegree ≤ 4) :
    (Nondegenerate (polyL P) → ¬ BoundedBelow (polyL P)) ∧
      (BoundedBelow (polyL P) → ∀ Φ : M → ℝ, ContDiff ℝ ∞ Φ → ∀ p s,
        EL ev (polyL P) (fun y => Φ y + s * quartic (θ none) p y) p = EL ev (polyL P) Φ p) :=
  gc21 (smooth_polyL P)

end ReyesMath.GC21
