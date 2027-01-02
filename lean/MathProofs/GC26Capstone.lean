import MathProofs.GC26HistoricalCompletion
import MathProofs.V18Identifiability
import MathProofs.LocalLevelSet

/-!
# GC26 and GC27: local injectivity, full rank and minimal augmentation

General theory for `C¹` maps `F` on an open `Θ ⊆ ℝ^n`:

* full column rank at a point gives local injectivity (`locallyInjective_of_fderiv_injective`);
* if `F` is injective on a nonempty open set, its derivative is injective somewhere in that set
  (`exists_injective_fderiv`), so `n ≤ N` and the locally injective points lie in the interior of
  the closure of the full-rank points (`locallyInjective_sandwich`).

For the fixed clipped 31-parameter model no point of any open `Θ` is a point of local injectivity
(`gc26_model`), and full column rank, even at every point, does not imply global injectivity: for
every nonempty open `Θ ⊆ ℝ^31` and `N ≥ 31` there is an analytic counterexample (`gc26_rank`).

For GC27, no family of functions of the model outputs is locally injective, every family of
observations containing the model outputs that is injective on a nonempty open set has at least 31
members, and 31 are attained by adding twenty explicit coordinates (`gc27_minimal`).
-/

open Filter Topology Set
namespace ReyesMath.GC26

universe u

/-- `F` is injective near `p`, relative to `Θ`. -/
def LocallyInjectiveAt {X Y : Type*} [TopologicalSpace X] (F : X → Y) (Θ : Set X) (p : X) : Prop :=
  ∃ U ∈ 𝓝 p, InjOn F (U ∩ Θ)

section General
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Full column rank implies local injectivity. -/
theorem locallyInjective_of_fderiv_injective {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → G} {p : E} (hF : ContDiffAt ℝ 1 F p)
    (hinj : Function.Injective (fderiv ℝ F p)) : ∃ U ∈ 𝓝 p, InjOn F U := by
  have hs := hF.hasStrictFDerivAt (by norm_num)
  obtain ⟨K, hK, hA⟩ := (fderiv ℝ F p).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hKr : (0 : ℝ) < K := hK
  have hlo := hs.isLittleO.def (c := 1 / (2 * K)) (by positivity)
  rw [nhds_prod_eq] at hlo
  obtain ⟨U, hU, h⟩ := Filter.mem_prod_self_iff.1 hlo
  refine ⟨U, hU, fun x hx y hy hxy => ?_⟩
  have h1 : ‖F x - F y - (fderiv ℝ F p) (x - y)‖ ≤ 1 / (2 * K) * ‖x - y‖ := h (mk_mem_prod hx hy)
  simp only [hxy, sub_self, zero_sub, norm_neg] at h1
  have h2 := hA.le_mul_dist x y
  rw [dist_eq_norm, dist_eq_norm] at h2
  have h3 : ‖(fderiv ℝ F p).toLinearMap x - (fderiv ℝ F p).toLinearMap y‖ =
      ‖(fderiv ℝ F p) (x - y)‖ := by rw [map_sub]; rfl
  rw [h3] at h2
  have h4 : ‖x - y‖ ≤ 1 / 2 * ‖x - y‖ := by
    calc ‖x - y‖ ≤ K * ‖(fderiv ℝ F p) (x - y)‖ := h2
      _ ≤ K * (1 / (2 * K) * ‖x - y‖) := by gcongr
      _ = 1 / 2 * ‖x - y‖ := by field_simp
  have h5 : ‖x - y‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

/-- **A `C¹` map that is injective on a nonempty open set has an injective derivative at some point
of that set.** -/
theorem exists_injective_fderiv (n : ℕ) : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E], Module.finrank ℝ E = n → ∀ {F : E → G} {U : Set E}, IsOpen U →
    U.Nonempty → ContDiffOn ℝ 1 F U → InjOn F U →
    ∃ x ∈ U, Function.Injective (fderiv ℝ F x) := by
  induction n with
  | zero =>
      intro E _ _ _ hn F U _ hne _ _
      obtain ⟨x, hx⟩ := hne
      haveI : Subsingleton E := Module.finrank_zero_iff.1 hn
      exact ⟨x, hx, Function.injective_of_subsingleton _⟩
  | succ n ih =>
      intro E _ _ _ hn F U hU hne hF hinj
      by_contra hcon
      push_neg at hcon
      haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
      haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      by_cases h0 : ∀ x ∈ U, fderiv ℝ F x = 0
      · obtain ⟨p, hp⟩ := hne
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU p hp
        have hconst : ∀ x ∈ Metric.ball p r, F x = F p := fun x hx =>
          (convex_ball p r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
            ((hF.mono hball).differentiableOn le_rfl)
            (fun y hy => by
              rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, h0 y (hball hy)])
            hx (Metric.mem_ball_self hr)
        have hev0 : ∀ᶠ x in 𝓝[≠] p, x ∈ Metric.ball p r :=
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hr)
        have hev : ∀ᶠ x in 𝓝[≠] p, x ∈ Metric.ball p r ∧ x ≠ p := hev0.and self_mem_nhdsWithin
        obtain ⟨x, hx, hxp⟩ := hev.exists
        exact hxp (hinj (hball hx) hp (hconst x hx))
      · push_neg at h0
        obtain ⟨p, hp, hDp⟩ := h0
        have hFat : ∀ x ∈ U, ContDiffAt ℝ 1 F x := fun x hx => hF.contDiffAt (hU.mem_nhds hx)
        have hFd : ∀ x ∈ U, HasFDerivAt F (fderiv ℝ F x) x := fun x hx =>
          ((hFat x hx).differentiableAt le_rfl).hasFDerivAt
        obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ F p v ≠ 0 := by
          by_contra h
          push_neg at h
          exact hDp (ContinuousLinearMap.ext h)
        obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv
        obtain ⟨J, hJ⟩ : ∃ J : E →L[ℝ] ℝ, J = l.comp (fderiv ℝ F p) := ⟨_, rfl⟩
        have hJs : Function.Surjective J := by
          intro c
          refine ⟨(c / l (fderiv ℝ F p v)) • v, ?_⟩
          rw [hJ, map_smul, ContinuousLinearMap.comp_apply, smul_eq_mul, div_mul_cancel₀ _ hl]
        obtain ⟨e, hae, hea, hec, hesc, he1⟩ := exists_c1_level_set_chart (fun x => l (F x)) p J
          (l.contDiff.contDiffAt.comp p (hFat p hp))
          (by rw [hJ]; exact l.hasFDerivAt.comp p (hFd p hp)) hJs
        have hker : Module.finrank ℝ (LinearMap.ker J.toLinearMap) = n := by
          have h1 := LinearMap.finrank_range_add_finrank_ker J.toLinearMap
          have h2 : LinearMap.range J.toLinearMap = ⊤ := LinearMap.range_eq_top.2 hJs
          rw [h2, finrank_top, Module.finrank_self, hn] at h1
          omega
        obtain ⟨g, hg⟩ : ∃ g : LinearMap.ker J.toLinearMap → E, g = fun y => e.symm (l (F p), y) :=
          ⟨_, rfl⟩
        have hin : Continuous fun y : LinearMap.ker J.toLinearMap => (l (F p), y) := by fun_prop
        obtain ⟨W, hW⟩ : ∃ W : Set (LinearMap.ker J.toLinearMap),
            W = (fun y => (l (F p), y)) ⁻¹' (e.target ∩ e.symm ⁻¹' U) := ⟨_, rfl⟩
        have hWo : IsOpen W := by
          rw [hW]; exact (e.symm.isOpen_inter_preimage hU).preimage hin
        have hW0 : (0 : LinearMap.ker J.toLinearMap) ∈ W := by
          rw [hW, mem_preimage, ← hea]
          exact ⟨e.map_source hae, by rw [mem_preimage, e.left_inv hae]; exact hp⟩
        have hWm : ∀ y ∈ W, (l (F p), y) ∈ e.target ∧ g y ∈ U := fun y hy => by
          rw [hW] at hy
          rw [hg]; exact hy
        have hgc : ContDiffOn ℝ 1 g W := by
          rw [hg]
          exact hesc.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy => (hWm y hy).1
        obtain ⟨y, hy, hyi⟩ := ih (E := LinearMap.ker J.toLinearMap) hker (F := F ∘ g) hWo ⟨0, hW0⟩
          (hF.comp hgc fun y hy => (hWm y hy).2) (fun a ha b hb hab => by
            have h1 := hinj (hWm a ha).2 (hWm b hb).2 hab
            rw [hg] at h1
            have h2 := e.symm.injOn (hWm a ha).1 (hWm b hb).1 h1
            exact (Prod.ext_iff.1 h2).2)
        obtain ⟨hyt, hyU⟩ := hWm y hy
        have hnot := hcon (g y) hyU
        apply hnot
        rw [injective_iff_map_eq_zero]
        intro v hv0
        have hsrc : g y ∈ e.source := by rw [hg]; exact e.map_target hyt
        have heg : e (g y) = (l (F p), y) := by rw [hg]; exact e.right_inv hyt
        have hDe : HasFDerivAt e (fderiv ℝ e (g y)) (g y) :=
          ((hec.contDiffAt (e.open_source.mem_nhds hsrc)).differentiableAt le_rfl).hasFDerivAt
        have hDs : HasFDerivAt e.symm (fderiv ℝ e.symm (l (F p), y)) (l (F p), y) :=
          ((hesc.contDiffAt (e.open_target.mem_nhds hyt)).differentiableAt le_rfl).hasFDerivAt
        have hfst : (fderiv ℝ e (g y) v).1 = 0 := by
          have h1 : HasFDerivAt (fun x => (e x).1)
              ((ContinuousLinearMap.fst ℝ ℝ _).comp (fderiv ℝ e (g y))) (g y) := hDe.fst
          have h2 : HasFDerivAt (fun x => (e x).1) (l.comp (fderiv ℝ F (g y))) (g y) := by
            have h3 := l.hasFDerivAt.comp (g y) (hFd _ hyU)
            exact h3.congr_of_eventuallyEq (Eventually.of_forall he1)
          have h3 := congrArg (fun L : E →L[ℝ] ℝ => L v) (h1.unique h2)
          simp only [ContinuousLinearMap.comp_apply, hv0, map_zero] at h3
          exact h3
        obtain ⟨w, hw⟩ : ∃ w, w = (fderiv ℝ e (g y) v).2 := ⟨_, rfl⟩
        have hpair : fderiv ℝ e (g y) v = (0, w) := Prod.ext hfst hw.symm
        have hid : (fderiv ℝ e.symm (l (F p), y)) (fderiv ℝ e (g y) v) = v := by
          have h1 : HasFDerivAt (e.symm ∘ e)
              ((fderiv ℝ e.symm (l (F p), y)).comp (fderiv ℝ e (g y))) (g y) := by
            rw [← heg] at hDs ⊢
            exact hDs.comp (g y) hDe
          have h2 : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ E) (g y) := by
            refine (hasFDerivAt_id (g y)).congr_of_eventuallyEq ?_
            filter_upwards [e.open_source.mem_nhds hsrc] with x hx
            exact e.left_inv hx
          have h3 := congrArg (fun L : E →L[ℝ] E => L v) (h1.unique h2)
          exact h3
        have hDg : HasFDerivAt g ((fderiv ℝ e.symm (l (F p), y)).comp
            (ContinuousLinearMap.inr ℝ ℝ (LinearMap.ker J.toLinearMap))) y := by
          rw [hg]
          have h1 : HasFDerivAt (fun y : LinearMap.ker J.toLinearMap => (l (F p), y))
              (ContinuousLinearMap.inr ℝ ℝ (LinearMap.ker J.toLinearMap)) y :=
            hasFDerivAt_prodMk_right (l (F p)) y
          exact HasFDerivAt.comp y (f := fun y : LinearMap.ker J.toLinearMap => (l (F p), y)) hDs h1
        have hgw : ((fderiv ℝ e.symm (l (F p), y)).comp
            (ContinuousLinearMap.inr ℝ ℝ (LinearMap.ker J.toLinearMap))) w = v := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← hpair, hid]
        have hcomp : fderiv ℝ (F ∘ g) y w = 0 := by
          rw [((hFd _ hyU).comp y hDg).fderiv, ContinuousLinearMap.comp_apply, hgw, hv0]
        have hw0 : w = 0 := by
          have := hyi (a₁ := w) (a₂ := 0) (by rw [hcomp, map_zero])
          exact this
        rw [← hid, hpair, hw0]
        exact map_zero _

/-- Dimension bound: a `C¹` map into `ℝ^N` that is injective on a nonempty open subset of an
`n`-dimensional space has `n ≤ N`. -/
theorem finrank_le_of_injOn {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] {F : E → G} {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) (hF : ContDiffOn ℝ 1 F U) (hinj : InjOn F U) :
    Module.finrank ℝ E ≤ Module.finrank ℝ G := by
  obtain ⟨x, _, hx⟩ := exists_injective_fderiv _ rfl hU hne hF hinj
  exact LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ F x).toLinearMap) hx

/-- **Location of the locally injective points of a `C¹` map.** They contain all points of full
column rank and lie in the interior of the closure of the set of such points. -/
theorem locallyInjective_sandwich {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → G} {Θ : Set E} (hΘ : IsOpen Θ) (hF : ContDiffOn ℝ 1 F Θ) :
    {p ∈ Θ | Function.Injective (fderiv ℝ F p)} ⊆ {p ∈ Θ | LocallyInjectiveAt F Θ p} ∧
      {p ∈ Θ | LocallyInjectiveAt F Θ p} ⊆
        interior (closure {p ∈ Θ | Function.Injective (fderiv ℝ F p)}) := by
  constructor
  · rintro p ⟨hp, hi⟩
    refine ⟨hp, ?_⟩
    obtain ⟨U, hU, h⟩ := locallyInjective_of_fderiv_injective (hF.contDiffAt (hΘ.mem_nhds hp)) hi
    exact ⟨U, hU, h.mono inter_subset_left⟩
  · rintro p ⟨hp, U, hU, hinj⟩
    rw [mem_interior]
    refine ⟨interior U ∩ Θ, fun q hq => ?_, isOpen_interior.inter hΘ,
      mem_interior_iff_mem_nhds.2 hU, hp⟩
    rw [mem_closure_iff]
    intro O hO hqO
    have hm1 : O ∩ (interior U ∩ Θ) ⊆ Θ := fun x hx => hx.2.2
    have hm2 : O ∩ (interior U ∩ Θ) ⊆ U ∩ Θ := fun x hx => ⟨interior_subset hx.2.1, hx.2.2⟩
    obtain ⟨x, hx, hxi⟩ := exists_injective_fderiv _ rfl (hO.inter (isOpen_interior.inter hΘ))
      ⟨q, hqO, hq⟩ (hF.mono hm1) (hinj.mono hm2)
    exact ⟨x, hx.1, hx.2.2, hxi⟩

end General

/-! ### The clipped model -/

open V18Forward

/-- **GC26, first question.** For the fixed clipped model and every open parameter set, no
parameter is a point of local injectivity. -/
theorem gc26_model {Θ : Set Params} (hΘ : IsOpen Θ) :
    {p ∈ Θ | LocallyInjectiveAt observed Θ p} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro p ⟨hp, U, hU, hinj⟩
  obtain ⟨q, hq, hne, he⟩ := observed_all_points_nonisolated p (U ∩ Θ)
    (inter_mem hU (hΘ.mem_nhds hp))
  exact hne (hinj hq ⟨mem_of_mem_nhds hU, hp⟩ he)

/-- The analytic map with full column rank everywhere used in `gc26_rank`. -/
noncomputable def spiral (R : ℝ) (N : ℕ) (x : Params) (i : Fin N) : ℝ :=
  if i.val = 0 then Real.exp (R * x 0) * Real.cos (R * x 1)
  else if i.val = 1 then Real.exp (R * x 0) * Real.sin (R * x 1)
  else if h : i.val < 31 then x ⟨i.val, h⟩ else 0

theorem contDiff_spiral (R : ℝ) (N : ℕ) : ContDiff ℝ ⊤ (spiral R N) := by
  rw [contDiff_pi]
  intro i
  unfold spiral
  split_ifs
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop

theorem spiral_fderiv_injective {R : ℝ} (hR : R ≠ 0) {N : ℕ} (hN : 31 ≤ N) (x : Params) :
    Function.Injective (fderiv ℝ (spiral R N) x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hd : HasFDerivAt (spiral R N) (fderiv ℝ (spiral R N) x) x :=
    (((contDiff_spiral R N).of_le le_top).differentiable (n := 1) le_rfl x).hasFDerivAt
  have hcomp : ∀ i : Fin N, HasFDerivAt (fun y => spiral R N y i)
      ((ContinuousLinearMap.proj i).comp (fderiv ℝ (spiral R N) x)) x := fun i =>
    (hasFDerivAt_pi'.1 hd) i
  have hzero : ∀ i : Fin N, ∀ L : Params →L[ℝ] ℝ, HasFDerivAt (fun y => spiral R N y i) L x →
      L v = 0 := by
    intro i L hL
    rw [hL.unique (hcomp i), ContinuousLinearMap.comp_apply, hv]
    rfl
  have hc : ∀ j : Fin 31, HasFDerivAt (fun y : Params => y j)
      (ContinuousLinearMap.proj j : Params →L[ℝ] ℝ) x := fun j => hasFDerivAt_apply j x
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (R * x 0) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have h0 := hzero ⟨0, by omega⟩ _ (by
    have h := (((hc 0).const_mul R).exp).mul (((hc 1).const_mul R).cos)
    exact h)
  have h1 := hzero ⟨1, by omega⟩ _ (by
    have h := (((hc 0).const_mul R).exp).mul (((hc 1).const_mul R).sin)
    exact h)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, ← hE] at h0 h1
  obtain ⟨c, hcd⟩ : ∃ c, c = Real.cos (R * x 1) := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = Real.sin (R * x 1) := ⟨_, rfl⟩
  have hcs : s ^ 2 + c ^ 2 = 1 := by rw [hcd, hsd]; exact Real.sin_sq_add_cos_sq _
  rw [← hcd, ← hsd] at h0 h1
  have hER : E * R ≠ 0 := mul_ne_zero hE0.ne' hR
  have e0 : c * v 0 - s * v 1 = 0 := by
    have : (E * R) * (c * v 0 - s * v 1) = 0 := by linear_combination h0
    exact (mul_eq_zero.1 this).resolve_left hER
  have e1 : s * v 0 + c * v 1 = 0 := by
    have : (E * R) * (s * v 0 + c * v 1) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 this).resolve_left hER
  have hv0 : v 0 = 0 := by linear_combination c * e0 + s * e1 - v 0 * hcs
  have hv1 : v 1 = 0 := by linear_combination c * e1 - s * e0 - v 1 * hcs
  funext j
  by_cases hj0 : j.val = 0
  · rw [show j = 0 from Fin.ext hj0]; exact hv0
  by_cases hj1 : j.val = 1
  · rw [show j = 1 from Fin.ext hj1]; exact hv1
  have h := hzero ⟨j.val, by omega⟩ (ContinuousLinearMap.proj j) (by
    have e : (fun y : Params => spiral R N y ⟨j.val, by omega⟩) = fun y => y j := by
      funext y
      simp [spiral, hj0, hj1]
    rw [e]
    exact hc j)
  exact h

/-- **GC26, second question.** Full column rank, even at every point, does not imply global
injectivity: for every nonempty open `Θ ⊆ ℝ^31` and every `N ≥ 31` there is an analytic map into
`ℝ^N` whose Jacobian has full column rank everywhere and which is not injective on `Θ`. -/
theorem gc26_rank {Θ : Set Params} (hΘ : IsOpen Θ) (hne : Θ.Nonempty) {N : ℕ} (hN : 31 ≤ N) :
    ∃ F : Params → (Fin N → ℝ), AnalyticOnNhd ℝ F univ ∧
      (∀ p, Function.Injective (fderiv ℝ F p)) ∧ (∀ p, LocallyInjectiveAt F Θ p) ∧ ¬ InjOn F Θ := by
  obtain ⟨p, hp⟩ := hne
  have hcont : Continuous fun t : ℝ => p + t • (Pi.single 1 1 : Params) := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • (Pi.single 1 1 : Params) ∈ Θ :=
    hcont.continuousAt.eventually (by simpa using hΘ.mem_nhds hp)
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • (Pi.single 1 1 : Params) ∈ Θ ∧ 0 < t :=
    (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, ht, ht0⟩ := hev'.exists
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * Real.pi / t := ⟨_, rfl⟩
  have hR0 : R ≠ 0 := by rw [hR]; positivity
  have hRt : R * t = 2 * Real.pi := by rw [hR]; field_simp
  refine ⟨spiral R N, contDiff_omega_iff_analyticOnNhd.1 (contDiff_spiral R N),
    spiral_fderiv_injective hR0 hN, fun q => ?_, fun h => ?_⟩
  · obtain ⟨U, hU, hi⟩ := locallyInjective_of_fderiv_injective
      (((contDiff_spiral R N).of_le le_top).contDiffAt (x := q)) (spiral_fderiv_injective hR0 hN q)
    exact ⟨U, hU, hi.mono inter_subset_left⟩
  · have h1 : spiral R N (p + t • (Pi.single 1 1 : Params)) = spiral R N p := by
      funext i
      have e0 : (p + t • (Pi.single 1 1 : Params)) 0 = p 0 := by simp
      have e1 : R * (p + t • (Pi.single 1 1 : Params)) 1 = R * p 1 + 2 * Real.pi := by
        simp [mul_add, hRt]
      unfold spiral
      rw [e0, e1, Real.cos_add_two_pi, Real.sin_add_two_pi]
      split_ifs with h2 h3 h4
      · rfl
      · rfl
      · have : (⟨i.val, h4⟩ : Fin 31) ≠ 1 := fun h => h3 (by simpa using congrArg Fin.val h)
        simp [Pi.single_eq_of_ne this]
      · rfl
    have h2 := h ht hp h1
    have h3 := congrFun h2 1
    simp at h3
    exact ht0.ne' h3

end ReyesMath.GC26
