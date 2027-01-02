import MathProofs.GC08Classification

/-!
# GC08: size of the freedom and a sharp uniqueness theorem

`not_unique` and `family_injective` show that the admissible operators contain the infinite-
dimensional family `K_ε(u) + φ(|u|²) Δ|u|²`.  `unique_of_phase_response` shows that the local
phase-response law of `K_ε` together with vanishing on real fields singles out `K_ε` among all
smooth second-order operators, and `phase_response_irredundant`, `real_normalization_irredundant`
show that neither condition can be dropped.
-/

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC08.Classification

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The operator `K_ε(u) + φ(|u|²) Δ|u|²`. -/
def family (ε : ℝ) (φ : ℝ → ℝ) (u : Rd → ℂ) (x : Rd) : ℝ :=
  Keps ε u x + φ (‖u x‖ ^ 2) * lapDensity u x

theorem lJ_planeJ (z : ℂ) (ξ : Rd) : lJ (planeJ z ξ) = 0 := by
  rw [lJ, mul_eq_zero]
  refine Or.inr (Finset.sum_eq_zero fun i _ => ?_)
  have h : cov ξ (e i) = (ξ i : ℂ) := by simp [cov, e, EuclideanSpace.inner_single_right]
  simp only [planeJ, ContinuousLinearMap.smul_apply, smul_eq_mul, h,
    ContinuousLinearMap.smulRight_apply, normSq_eq]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- **GC08: the hypotheses do not characterize `K_ε`.** Every smooth `φ` gives an admissible
operator. -/
theorem not_unique {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Admissible ε (family (d := d) ε φ) := by
  have hF : ContDiff ℝ ∞ fun J : V d => φ (‖J.1‖ ^ 2) * lJ J :=
    (hφ.comp (contDiff_normSq (contDiff_fst' (d := d)))).mul contDiff_lJ
  refine (classification hε).2 ⟨fun J => φ (‖J.1‖ ^ 2) * lJ J, ⟨hF, fun θ J => ?_, fun R _ J => ?_,
    (vanish_iff hF.continuous).1 fun z _ ξ => ?_⟩, fun u hu x => ?_⟩
  · have hn : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    simp only [lJ_scale hn]
    simp [scaleJ, hn]
  · simp only [lJ_rot]
    rfl
  · simp only [lJ_planeJ, mul_zero]
  · simp only [family, lapDensity_eq hu]
    rfl

/-- **The freedom is infinite-dimensional.** On smooth fields the operators `family ε φ` determine
`φ` on `[0, ∞)`. -/
theorem family_injective (hd : 0 < d) {ε : ℝ} {φ ψ : ℝ → ℝ}
    (h : ∀ u : Rd → ℂ, Smooth u → family ε φ u = family ε ψ u) : EqOn φ ψ (Ici 0) := by
  intro s hs
  have hs' : (0 : ℝ) ≤ s := hs
  obtain ⟨J, hJ⟩ : ∃ J : V d, J = ((Real.sqrt s : ℂ), cov (e ⟨0, hd⟩), 0) := ⟨_, rfl⟩
  have hsym : Sym J := fun v w => by rw [hJ]; simp
  have hp := smooth_poly J
  have h1 := congrFun (h _ hp) 0
  have h2 : ‖J.1‖ ^ 2 = s := by
    rw [hJ]; simp [Real.sq_sqrt hs']
  have h3 : lJ J = 2 := by
    have hc : ∀ i : Fin d, cov (e ⟨0, hd⟩) (e i) = if i = ⟨0, hd⟩ then (1 : ℂ) else 0 := fun i => by
      by_cases hi : i = ⟨0, hd⟩
      · simp [cov, e, EuclideanSpace.inner_single_right, hi]
      · simp [cov, e, EuclideanSpace.inner_single_right, hi, Pi.single_apply, Ne.symm hi]
    rw [lJ, hJ]
    simp only [hc, ContinuousLinearMap.zero_apply, mul_zero, Complex.zero_re, add_zero]
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have h4 : poly J 0 = J.1 := by simp [poly]
  simp only [family, lapDensity_eq hp, jet_poly hsym, h3, h4, h2] at h1
  linarith

/-! ### Uniqueness -/

/-- The response of `K_ε` to a local phase: `∇·(|u|²/(ε + |u|²) ∇φ)`. -/
def response (ε : ℝ) (u : Rd → ℂ) (φ : Rd → ℝ) (x : Rd) : ℝ :=
  ∑ i, fderiv ℝ (fun y => ‖u y‖ ^ 2 / (ε + ‖u y‖ ^ 2) * fderiv ℝ φ y (e i)) x (e i)

/-- The local phase-response law. -/
def PhaseResponse (ε : ℝ) (C : (Rd → ℂ) → Rd → ℝ) : Prop :=
  ∀ u, Smooth u → ∀ φ : Rd → ℝ, ContDiff ℝ ∞ φ → ∀ x,
    C (fun y => Complex.exp (φ y * Complex.I) * u y) x = C u x + response ε u φ x

/-- Vanishing on real fields. -/
def RealNormalized (C : (Rd → ℂ) → Rd → ℝ) : Prop :=
  ∀ v : Rd → ℝ, ContDiff ℝ ∞ v → ∀ x, C (fun y => (v y : ℂ)) x = 0

theorem smooth_ofReal {v : Rd → ℝ} (hv : ContDiff ℝ ∞ v) : Smooth fun y => (v y : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hv

theorem smooth_phase {u : Rd → ℂ} (hu : Smooth u) {φ : Rd → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Smooth fun y => Complex.exp (φ y * Complex.I) * u y :=
  (ContDiff.cexp ((smooth_ofReal hφ).mul contDiff_const)).mul hu

theorem Keps_real (ε : ℝ) : RealNormalized (Keps (d := d) ε) := by
  intro v hv x
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : (fun y => ((starRingEnd ℂ) ((v y : ℂ)) * fderiv ℝ (fun y => (v y : ℂ)) y (e i)).im /
      (ε + ‖(v y : ℂ)‖ ^ 2)) = fun _ => 0 := by
    funext y
    have h1 : HasFDerivAt (fun y => (v y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ v y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y
        ((hv.differentiable (by simp)) y).hasFDerivAt
    rw [h1.fderiv]
    simp [Complex.mul_im]
  rw [h]
  simp

theorem Keps_phase {ε : ℝ} (hε : 0 < ε) : PhaseResponse (d := d) ε (Keps ε) := by
  intro u hu φ hφ x
  rw [Keps, Keps, response, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hφ1 : ∀ y, HasFDerivAt φ (fderiv ℝ φ y) y := fun y =>
    ((hφ.differentiable (by simp)) y).hasFDerivAt
  have hden : ∀ y, ε + ‖u y‖ ^ 2 ≠ 0 := fun y => by positivity
  have hn : ∀ y, ‖Complex.exp (φ y * Complex.I) * u y‖ = ‖u y‖ := fun y => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have e1 : (fun y => ((starRingEnd ℂ) (Complex.exp (φ y * Complex.I) * u y) *
      fderiv ℝ (fun y => Complex.exp (φ y * Complex.I) * u y) y (e i)).im /
        (ε + ‖Complex.exp (φ y * Complex.I) * u y‖ ^ 2)) =
      fun y => ((starRingEnd ℂ) (u y) * fderiv ℝ u y (e i)).im / (ε + ‖u y‖ ^ 2) +
        ‖u y‖ ^ 2 / (ε + ‖u y‖ ^ 2) * fderiv ℝ φ y (e i) := by
    funext y
    have h1 : HasFDerivAt (fun y => ((φ y : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y (hφ1 y)
    have h2 : HasFDerivAt (fun y => Complex.exp (φ y * Complex.I) * u y)
        (Complex.exp (φ y * Complex.I) • fderiv ℝ u y + u y • Complex.exp (φ y * Complex.I) •
          (Complex.I • Complex.ofRealCLM.comp (fderiv ℝ φ y))) y :=
      ((h1.mul_const Complex.I).cexp).mul (hu.hd y)
    rw [hn, h2.fderiv, normSq_eq]
    obtain ⟨E, hE⟩ : ∃ E, E = Complex.exp (φ y * Complex.I) := ⟨_, rfl⟩
    have hEE : (starRingEnd ℂ) E * E = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hE,
        Complex.norm_exp_ofReal_mul_I]
      norm_num
    rw [← hE]
    have h3 : (starRingEnd ℂ) (E * u y) * ((E • fderiv ℝ u y + u y • E •
        (Complex.I • Complex.ofRealCLM.comp (fderiv ℝ φ y))) (e i)) =
        (starRingEnd ℂ) (u y) * fderiv ℝ u y (e i) +
          (starRingEnd ℂ) (u y) * u y * (Complex.I * (fderiv ℝ φ y (e i) : ℂ)) := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, map_mul]
      linear_combination ((starRingEnd ℂ) (u y) * fderiv ℝ u y (e i) +
          (starRingEnd ℂ) (u y) * u y * (Complex.I * (fderiv ℝ φ y (e i) : ℂ))) * hEE
    rw [h3, Complex.add_im, add_div]
    congr 1
    rw [div_mul_eq_mul_div]
    congr 1
    simp [Complex.mul_im, Complex.mul_re]
  rw [e1]
  have hnsq : ContDiff ℝ ∞ fun y => ‖u y‖ ^ 2 := by
    have h := (contDiff_normSq (contDiff_fst' (d := d)) : ContDiff ℝ ∞ fun J : V d => ‖J.1‖ ^ 2)
    have h2 : ContDiff ℝ ∞ fun z : ℂ => ‖z‖ ^ 2 := by
      simp_rw [normSq_eq]
      exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    exact h2.comp hu
  have hdu : ContDiff ℝ ∞ fun y => fderiv ℝ u y (e i) :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdφ : ContDiff ℝ ∞ fun y => fderiv ℝ φ y (e i) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hconj : ContDiff ℝ ∞ fun y => (starRingEnd ℂ) (u y) := Complex.conjCLE.contDiff.comp hu
  have hA : ContDiff ℝ ∞ fun y => ((starRingEnd ℂ) (u y) * fderiv ℝ u y (e i)).im /
      (ε + ‖u y‖ ^ 2) :=
    (Complex.imCLM.contDiff.comp (hconj.mul hdu)).div (contDiff_const.add hnsq) hden
  have hB : ContDiff ℝ ∞ fun y => ‖u y‖ ^ 2 / (ε + ‖u y‖ ^ 2) * fderiv ℝ φ y (e i) :=
    (hnsq.div (contDiff_const.add hnsq) hden).mul hdφ
  rw [fderiv_fun_add ((hA.differentiable (by simp)) x) ((hB.differentiable (by simp)) x)]
  rfl

theorem jet_congr {u v : Rd → ℂ} {x : Rd} (h : u =ᶠ[𝓝 x] v) : jet u x = jet v x := by
  rw [jet, jet, h.eq_of_nhds, h.fderiv_eq, h.fderiv.fderiv_eq]

/-- A function smooth on an open set agrees near each point with a globally smooth function. -/
theorem exists_extension {U : Set Rd} (hU : IsOpen U) {x : Rd} (hx : x ∈ U) {g : Rd → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) : ∃ G : Rd → ℝ, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 x] g := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => b y * g y, contDiff_iff_contDiffAt.2 fun y => ?_, ?_⟩
  · by_cases hy : y ∈ U
    · exact b.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds hy))
    · have h1 : y ∉ tsupport b := fun h => by
        rw [b.tsupport_eq] at h
        exact hy (hball (Metric.closedBall_subset_ball (by show r / 2 < r; linarith) h))
      have h2 : (fun y => b y * g y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with z hz
        rw [hz]; simp
      exact contDiffAt_const.congr_of_eventuallyEq h2
  · filter_upwards [b.eventuallyEq_one] with y hy
    rw [hy]; simp

/-- Near a point where it does not vanish, a smooth field is a phase times a real field. -/
theorem exists_polar {u : Rd → ℂ} (hu : Smooth u) {x : Rd} (hx : u x ≠ 0) :
    ∃ φ v : Rd → ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ v ∧
      u =ᶠ[𝓝 x] fun y => Complex.exp (φ y * Complex.I) * (v y : ℂ) := by
  obtain ⟨q, hq⟩ : ∃ q : Rd → ℂ, q = fun y => u y / u x := ⟨_, rfl⟩
  have hqs : ContDiff ℝ ∞ q := by rw [hq]; exact hu.div_const _
  have hU : IsOpen (q ⁻¹' Complex.slitPlane) := Complex.isOpen_slitPlane.preimage hqs.continuous
  have hxU : x ∈ q ⁻¹' Complex.slitPlane := by
    rw [mem_preimage, hq]; simp [hx]
  have hlog : ContDiffOn ℝ ∞ (fun y => Complex.log (q y)) (q ⁻¹' Complex.slitPlane) := by
    intro y hy
    have h1 : ContDiffAt ℝ ∞ Complex.log (q y) := (Complex.contDiffAt_log hy).restrict_scalars ℝ
    exact (h1.comp y hqs.contDiffAt).contDiffWithinAt
  obtain ⟨φ, hφ, hφe⟩ := exists_extension hU hxU
    (g := fun y => (Complex.log (q y)).im + (u x).arg)
    ((Complex.imCLM.contDiff.comp_contDiffOn hlog).add contDiffOn_const)
  obtain ⟨v, hv, hve⟩ := exists_extension hU hxU
    (g := fun y => Real.exp (Complex.log (q y)).re * ‖u x‖)
    ((Real.contDiff_exp.comp_contDiffOn (Complex.reCLM.contDiff.comp_contDiffOn hlog)).mul
      contDiffOn_const)
  refine ⟨φ, v, hφ, hv, ?_⟩
  filter_upwards [hφe, hve, hU.mem_nhds hxU] with y h1 h2 h3
  have hq0 : q y ≠ 0 := Complex.slitPlane_ne_zero h3
  rw [h1, h2]
  calc u y = Complex.exp (Complex.log (q y)) * u x := by
        rw [Complex.exp_log hq0, hq]; field_simp
    _ = Complex.exp (Complex.log (q y)) * (‖u x‖ * Complex.exp ((u x).arg * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by
        conv_lhs => rw [← Complex.re_add_im (Complex.log (q y))]
        push_cast
        rw [Complex.exp_add, add_mul, Complex.exp_add]
        ring

/-- **GC08: sharp uniqueness.** A local smooth operator of order at most two that obeys the local
phase-response law of `K_ε` and vanishes on real fields equals `K_ε`.  No symmetry or plane-wave
hypothesis is needed. -/
theorem unique_of_phase_response {ε : ℝ} (hε : 0 < ε) {C : (Rd → ℂ) → Rd → ℝ}
    (hloc : IsSecondOrder C) (hph : PhaseResponse ε C) (hre : RealNormalized C) :
    ∀ u, Smooth u → C u = Keps ε u := by
  obtain ⟨f, hf, hC⟩ := hloc
  have h1 : ∀ u, Smooth u → ∀ x, u x ≠ 0 → C u x = Keps ε u x := by
    intro u hu x hx
    obtain ⟨φ, v, hφ, hv, he⟩ := exists_polar hu hx
    have hw := smooth_phase (smooth_ofReal hv) hφ
    have hj := jet_congr he
    rw [hC u hu, hj, ← hC _ hw, hph _ (smooth_ofReal hv) φ hφ, hre v hv, Keps_eq hε hu, hj,
      ← Keps_eq hε hw, Keps_phase hε _ (smooth_ofReal hv) φ hφ, Keps_real ε v hv]
  intro u hu
  funext x
  by_cases hx : u x = 0
  · have hJt : ∀ t : ℝ, jet (fun y => u y + t) x = (u x + t, fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x) :=
      fun t => jet_eq rfl (fun y => (hu.hd y).add_const _) (hu.hdd x)
    have hst : ∀ t : ℝ, Smooth fun y => u y + (t : ℂ) := fun t => hu.add contDiff_const
    have hcurve : Continuous fun t : ℝ =>
        ((u x + t, fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x) : V d) := by fun_prop
    have hl : Tendsto (fun t : ℝ => f (x, jet (fun y => u y + t) x)) (𝓝[≠] 0) (𝓝 (C u x)) := by
      have h2 : Continuous fun t : ℝ => f (x, jet (fun y => u y + t) x) := by
        simp_rw [hJt]; exact hf.continuous.comp (continuous_const.prodMk hcurve)
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rw [hC u hu]
      simpa using h3
    have hr : Tendsto (fun t : ℝ => kJ ε (jet (fun y => u y + t) x)) (𝓝[≠] 0) (𝓝 (Keps ε u x)) := by
      have h2 : Continuous fun t : ℝ => kJ ε (jet (fun y => u y + t) x) := by
        simp_rw [hJt]; exact (contDiff_kJ (d := d) hε).continuous.comp hcurve
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rw [Keps_eq hε hu]
      simpa using h3
    refine tendsto_nhds_unique (hl.congr' ?_) hr
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
    rw [← hC _ (hst t), ← Keps_eq hε (hst t)]
    exact h1 _ (hst t) x (by rw [hx, zero_add]; exact ht')
  · exact h1 u hu x hx

/-- The phase-response law cannot be dropped: `2 K_ε` is admissible in all other respects. -/
theorem phase_response_irredundant (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : (Rd → ℂ) → Rd → ℝ, Admissible ε C ∧ RealNormalized C ∧
      ∃ u, Smooth u ∧ C u ≠ Keps ε u := by
  have hkp : ∀ (z : ℂ) (ξ : Rd), kJ ε (planeJ z ξ) = 0 := by
    intro z ξ
    have h : ∀ i, cov ξ (e i) = (ξ i : ℂ) := fun i => by
      simp [cov, e, EuclideanSpace.inner_single_right]
    rw [kJ]
    have h1 : ∀ i, ((starRingEnd ℂ) (planeJ z ξ).1 * (planeJ z ξ).2.2 (e i) (e i)).im = 0 := by
      intro i
      simp only [planeJ, ContinuousLinearMap.smul_apply, smul_eq_mul, h,
        ContinuousLinearMap.smulRight_apply]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    have h2 : ∀ i, ((starRingEnd ℂ) (planeJ z ξ).1 * (planeJ z ξ).2.1 (e i)).re = 0 := by
      intro i
      simp only [planeJ, ContinuousLinearMap.smul_apply, smul_eq_mul, h]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    simp [h1, h2]
  refine ⟨fun u x => 2 * Keps ε u x, (classification hε).2 ⟨kJ ε, ⟨contDiff_kJ (d := d) hε,
    fun θ J => kJ_scale ε (Complex.norm_exp_ofReal_mul_I θ) J, fun R _ J => kJ_rot ε R J,
    (vanish_iff (contDiff_kJ (d := d) hε).continuous).1 fun z _ ξ => hkp z ξ⟩,
    fun u hu x => by rw [← Keps_eq hε hu]; ring⟩, fun v hv x => by simp [Keps_real ε v hv], ?_⟩
  obtain ⟨J, hJ⟩ : ∃ J : V d, J = (1, 0, Complex.I • (cov (e ⟨0, hd⟩)).smulRight
    (cov (e ⟨0, hd⟩))) := ⟨_, rfl⟩
  have hsym : Sym J := fun v w => by
    rw [hJ]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have hp := smooth_poly J
  refine ⟨poly J, hp, fun h => ?_⟩
  have h1 := congrFun h 0
  simp only at h1
  have h2 : Keps ε (poly J) 0 = 0 := by linarith
  rw [Keps_eq hε hp, jet_poly hsym] at h2
  have hc : ∀ i : Fin d, cov (e ⟨0, hd⟩) (e i) = if i = ⟨0, hd⟩ then (1 : ℂ) else 0 := fun i => by
    by_cases hi : i = ⟨0, hd⟩
    · simp [cov, e, EuclideanSpace.inner_single_right, hi]
    · simp [cov, e, EuclideanSpace.inner_single_right, hi, Pi.single_apply, Ne.symm hi]
  have h3 : kJ ε J = 1 / (ε + 1) := by
    rw [kJ, hJ]
    simp only [dens, ContinuousLinearMap.zero_apply, mul_zero, Complex.zero_re, zero_mul, zero_div,
      Finset.sum_const_zero, sub_zero, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, hc, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [h3] at h2
  have : (0 : ℝ) < 1 / (ε + 1) := by positivity
  linarith

/-- Vanishing on real fields cannot be dropped: `K_ε + Δ|u|²` is admissible and obeys the
phase-response law. -/
theorem real_normalization_irredundant (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : (Rd → ℂ) → Rd → ℝ, Admissible ε C ∧ PhaseResponse ε C ∧
      ∃ u, Smooth u ∧ C u ≠ Keps ε u := by
  refine ⟨family ε fun _ => 1, not_unique hε contDiff_const, fun u hu φ hφ x => ?_, ?_⟩
  · have hn : ∀ y, ‖Complex.exp (φ y * Complex.I) * u y‖ = ‖u y‖ := fun y => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp only [family, Keps_phase hε u hu φ hφ x, lapDensity, hn]
    ring
  · by_contra h
    push_neg at h
    have h1 := family_injective hd (ε := ε) (φ := fun _ => 1) (ψ := fun _ => 0) fun u hu => by
      rw [h u hu]; funext x; simp [family]
    have h2 : (1 : ℝ) = 0 := h1 (mem_Ici.2 le_rfl)
    norm_num at h2

end ReyesMath.GC08.Classification
