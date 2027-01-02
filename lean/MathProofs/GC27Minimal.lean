import MathProofs.GC26Capstone
import MathProofs.V18Regularity
import MathProofs.V18Rank

/-!
# GC27: the minimal number of observations for the clipped 31-parameter model

* No function of the eleven model outputs is injective on a nonempty open parameter set, so no
  choice of output coordinates is locally injective (`outputs_never`).
* Any finite family of observations that are `C¹` on a dense family of open sets (this covers the
  clipped model outputs, parameter coordinates and every `C¹` function) and that is injective on a
  nonempty open parameter set has at least 31 members (`gc27_lower`).
* Thirty-one suffice: the eleven model outputs with the twenty parameter coordinates in
  `extraColumn` are injective near the published frozen parameters (`gc27_upper`).
-/

open Filter Topology Set
namespace ReyesMath.GC27
open V18Forward GC26

/-- `f` is `C¹` on some nonempty open subset of every nonempty open set. -/
def GenC1 (f : Params → ℝ) : Prop :=
  ∀ U : Set Params, IsOpen U → U.Nonempty → ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ContDiffOn ℝ 1 f V

theorem GenC1.of_contDiff {f : Params → ℝ} (hf : ContDiff ℝ 1 f) : GenC1 f :=
  fun U hU hne => ⟨U, Subset.rfl, hU, hne, hf.contDiffOn⟩

theorem GenC1.two {f g h : Params → ℝ} (hf : GenC1 f) (hg : GenC1 g)
    (hh : ∀ V : Set Params, IsOpen V → V.Nonempty → ContDiffOn ℝ 1 f V → ContDiffOn ℝ 1 g V →
      ∃ W ⊆ V, IsOpen W ∧ W.Nonempty ∧ ContDiffOn ℝ 1 h W) : GenC1 h := by
  intro U hU hne
  obtain ⟨V, hVU, hV, hVne, hfV⟩ := hf U hU hne
  obtain ⟨W, hWV, hW, hWne, hgW⟩ := hg V hV hVne
  obtain ⟨Z, hZW, hZ, hZne, hhZ⟩ := hh W hW hWne (hfV.mono hWV) hgW
  exact ⟨Z, hZW.trans (hWV.trans hVU), hZ, hZne, hhZ⟩

theorem GenC1.add {f g : Params → ℝ} (hf : GenC1 f) (hg : GenC1 g) : GenC1 fun p => f p + g p :=
  hf.two hg fun V hV hne h1 h2 => ⟨V, Subset.rfl, hV, hne, h1.add h2⟩

theorem GenC1.mul {f g : Params → ℝ} (hf : GenC1 f) (hg : GenC1 g) : GenC1 fun p => f p * g p :=
  hf.two hg fun V hV hne h1 h2 => ⟨V, Subset.rfl, hV, hne, h1.mul h2⟩

theorem GenC1.comp {f : Params → ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hf : GenC1 f) :
    GenC1 fun p => φ (f p) :=
  hf.two hf fun V hV hne h1 _ => ⟨V, Subset.rfl, hV, hne, hφ.comp_contDiffOn h1⟩

theorem GenC1.maxG {f g : Params → ℝ} (hf : GenC1 f) (hg : GenC1 g) :
    GenC1 fun p => max (f p) (g p) := by
  refine hf.two hg fun V hV hne h1 h2 => ?_
  have hopen : IsOpen (V ∩ {p | g p < f p}) := by
    have : V ∩ {p | g p < f p} = V ∩ (fun p => f p - g p) ⁻¹' Ioi 0 := by
      ext p; simp [sub_pos]
    rw [this]
    exact (h1.continuousOn.sub h2.continuousOn).isOpen_inter_preimage hV isOpen_Ioi
  by_cases h : (V ∩ {p | g p < f p}).Nonempty
  · exact ⟨_, inter_subset_left, hopen, h, (h1.mono inter_subset_left).congr fun p hp =>
      max_eq_left (le_of_lt hp.2)⟩
  · refine ⟨V, Subset.rfl, hV, hne, h2.congr fun p hp => max_eq_right ?_⟩
    by_contra hlt
    exact h ⟨p, hp, not_le.1 hlt⟩

theorem GenC1.const (c : ℝ) : GenC1 fun _ => c := .of_contDiff contDiff_const

theorem GenC1.neg {f : Params → ℝ} (hf : GenC1 f) : GenC1 fun p => -f p := hf.comp contDiff_neg

theorem GenC1.minG {f g : Params → ℝ} (hf : GenC1 f) (hg : GenC1 g) :
    GenC1 fun p => min (f p) (g p) := by
  have h := (hf.neg.maxG hg.neg).neg
  have e : (fun p => min (f p) (g p)) = fun p => -max (-f p) (-g p) := by
    funext p; rw [max_neg_neg, neg_neg]
  rw [e]; exact h

theorem GenC1.coord (j : Fin 31) : GenC1 fun p => p j := .of_contDiff (contDiff_apply ℝ ℝ j)

theorem GenC1.clip {f : Params → ℝ} (hf : GenC1 f) (lo hi : ℝ) : GenC1 fun p => clip lo hi (f p) :=
  (GenC1.const lo).maxG ((GenC1.const hi).minG hf)

theorem GenC1.const_rpow {f : Params → ℝ} (hf : GenC1 f) {a : ℝ} (ha : 0 < a) :
    GenC1 fun p => a ^ f p := by
  have e : (fun p => a ^ f p) = fun p => Real.exp (Real.log a * f p) := by
    funext p; rw [Real.rpow_def_of_pos ha]
  rw [e]
  exact ((GenC1.const (Real.log a)).mul hf).comp Real.contDiff_exp

theorem clip_pos (x : ℝ) : 0 < clip (1e-6) (1e6) x :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem genC1_light (n : ℕ) : GenC1 fun p => light p n := by
  have hbase : GenC1 fun p => p 0 * (if n = 0 then 0 else (n : ℝ) / ((n : ℝ) + 1)) + p 1 * topo n +
      p 2 * Real.log (1 + (n : ℝ)) + p 3 * (n : ℝ) ^ 2 + p 4 * (n : ℝ) ^ 3 +
      p 5 * Real.exp (V18Forward.clip (-50) 50 (p 6 * (n : ℝ))) +
      p 7 * (if n = 0 then (1 : ℝ) else (n : ℝ) ^ 2)⁻¹ :=
    ((((((((GenC1.coord 0).mul (.const _)).add ((GenC1.coord 1).mul (.const _))).add
      ((GenC1.coord 2).mul (.const _))).add ((GenC1.coord 3).mul (.const _))).add
      ((GenC1.coord 4).mul (.const _))).add ((GenC1.coord 5).mul
      ((((GenC1.coord 6).mul (.const _)).clip _ _).comp Real.contDiff_exp))).add
      ((GenC1.coord 7).mul (.const _)))
  have hsup : GenC1 fun p => (1 + Real.exp (p 29 * ((n : ℝ) - p 30)))⁻¹ := by
    refine .of_contDiff (ContDiff.inv ?_ fun p => by positivity)
    have h1 : ContDiff ℝ 1 fun p : Params => p 29 := contDiff_apply ℝ ℝ 29
    have h2 : ContDiff ℝ 1 fun p : Params => p 30 := contDiff_apply ℝ ℝ 30
    exact contDiff_const.add (h1.mul (contDiff_const.sub h2)).exp
  have hraw : GenC1 fun p => lightRaw p n := by
    by_cases h3 : n = 3
    · have h := (hbase.mul hsup).mul (GenC1.coord 8)
      refine cast (congrArg GenC1 (funext fun p => ?_)) h
      simp only [lightRaw, if_pos h3, div_eq_mul_inv]
    · have h := hbase.mul hsup
      refine cast (congrArg GenC1 (funext fun p => ?_)) h
      simp only [lightRaw, if_neg h3, div_eq_mul_inv]
  exact hraw.maxG (.const _)

theorem genC1_middle (n : ℕ) : GenC1 fun p => middle p n := by
  have c : ∀ j : Fin 31, ContDiff ℝ 1 fun p : Params => p j := fun j => contDiff_apply ℝ ℝ j
  have h : ContDiff ℝ 1 fun p => middleRaw p n := by
    unfold middleRaw
    exact (((c 14).add ((c 15).mul contDiff_const)).add
      ((c 13).mul ((c 11).mul contDiff_const).sin)).add
      ((c 9).mul (((c 10).mul contDiff_const).add (c 12)).sin)
  exact (GenC1.of_contDiff h).maxG (.const _)

theorem genC1_heavy (n : ℕ) : GenC1 fun p => heavy p n := by
  have c : ∀ j : Fin 31, ContDiff ℝ 1 fun p : Params => p j := fun j => contDiff_apply ℝ ℝ j
  have hcor : GenC1 fun p => heavyCorrection p n := by
    unfold heavyCorrection
    by_cases h1 : 19 ≤ n ∧ n ≤ 73
    · simp only [if_pos h1]
      exact (GenC1.coord 16).mul (((GenC1.coord 18).clip _ _).const_rpow (clip_pos _))
    · by_cases h2 : 91 ≤ n ∧ n ≤ 123
      · simp only [if_neg h1, if_pos h2]
        refine ((((((GenC1.coord 17).mul (((GenC1.coord 19).clip _ _).const_rpow (clip_pos _))).add
          ((GenC1.coord 20).mul ((GenC1.coord 21).const_rpow (clip_pos _)))).add
          ((GenC1.coord 22).mul ((GenC1.coord 23).const_rpow (clip_pos _)))).add ?_).add ?_)
        · split_ifs
          · exact .of_contDiff ((c 24).mul (((c 25).mul contDiff_const).add (c 26)).sin)
          · exact .const 0
        · split_ifs
          · exact .of_contDiff (((c 27).mul contDiff_const).add (c 28))
          · exact .const 0
      · simp only [if_neg h1, if_neg h2]
        exact .const 0
  exact ((genC1_light n).add hcor).maxG (.const _)

/-- Every clipped model output is an admissible observation. -/
theorem genC1_observed (i : Fin 11) : GenC1 fun p => observed p i := by
  fin_cases i
  · exact genC1_light 1
  · exact genC1_light 2
  · exact genC1_light 3
  · exact genC1_middle 12
  · exact genC1_middle 19
  · exact genC1_middle 53
  · exact genC1_middle 73
  · exact genC1_middle 91
  · exact genC1_heavy 95
  · exact genC1_heavy 96
  · exact genC1_heavy 123

theorem exists_common {ι : Type*} (s : Finset ι) {h : ι → Params → ℝ} (hh : ∀ i, GenC1 (h i)) :
    ∀ U : Set Params, IsOpen U → U.Nonempty →
      ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ i ∈ s, ContDiffOn ℝ 1 (h i) V := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun U hU hne => ⟨U, Subset.rfl, hU, hne, by simp⟩
  | insert a s _ ih =>
      intro U hU hne
      obtain ⟨V, hVU, hV, hVne, h1⟩ := ih U hU hne
      obtain ⟨W, hWV, hW, hWne, h2⟩ := hh a V hV hVne
      refine ⟨W, hWV.trans hVU, hW, hWne, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h2
      · exact (h1 i hi).mono hWV

/-- **GC27, obstruction for the model's own outputs.** No function of the eleven clipped outputs, in
particular no selection of output coordinates, is injective on a nonempty open parameter set. -/
theorem outputs_never {Y : Type*} (g : (Fin 11 → ℝ) → Y) {U : Set Params} (hU : IsOpen U)
    (hne : U.Nonempty) : ¬ InjOn (fun p => g (observed p)) U := by
  intro h
  obtain ⟨p, hp⟩ := hne
  obtain ⟨q, hq, hqp, he⟩ := observed_all_points_nonisolated p U (hU.mem_nhds hp)
  exact hqp (h hq hp (by simp only [he]))

/-- **GC27, lower bound.** A family of `N` admissible observations that is injective on a nonempty
open parameter set has `N ≥ 31`. -/
theorem gc27_lower {N : ℕ} {h : Fin N → Params → ℝ} (hh : ∀ i, GenC1 (h i)) {U : Set Params}
    (hU : IsOpen U) (hne : U.Nonempty) (hinj : InjOn (fun p i => h i p) U) : 31 ≤ N := by
  obtain ⟨V, hVU, hV, hVne, hc⟩ := exists_common Finset.univ hh U hU hne
  have h1 : ContDiffOn ℝ 1 (fun p (i : Fin N) => h i p) V :=
    contDiffOn_pi.2 fun i => hc i (Finset.mem_univ i)
  have h2 := finrank_le_of_injOn hV hVne h1 (hinj.mono hVU)
  simpa using h2

/-- The twenty parameter coordinates complementary to `selectedColumn`. -/
def extraColumn : Fin 20 → Fin 31 :=
  ![1, 2, 5, 6, 7, 8, 10, 11, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30]

theorem column_cover : ∀ k : Fin 31, (∃ j, selectedColumn j = k) ∨ ∃ i, extraColumn i = k := by
  decide

/-- The thirty-one observations: eleven model outputs and twenty parameter coordinates. -/
noncomputable def augmented (p : Params) : Fin 11 ⊕ Fin 20 → ℝ :=
  Sum.elim (observed p) fun i => p (extraColumn i)

theorem genC1_augmented (i : Fin 11 ⊕ Fin 20) : GenC1 fun p => augmented p i := by
  rcases i with i | i
  · exact genC1_observed i
  · exact GenC1.coord _

theorem contDiffAt_augmented (alpha : ℝ) (ha : 0 ≤ alpha) :
    ContDiffAt ℝ 1 augmented (frozen alpha 5) := by
  rw [contDiffAt_pi]
  rintro (i | i)
  · exact contDiffAt_pi.1 (contDiffAt_observed_frozen alpha ha) i
  · exact (contDiff_apply ℝ ℝ (extraColumn i)).contDiffAt

theorem augmented_fderiv_injective (alpha : ℝ) (ha : 0 ≤ alpha) :
    Function.Injective (fderiv ℝ augmented (frozen alpha 5)) := by
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = frozen alpha 5 := ⟨_, rfl⟩
  rw [← hp₀]
  have hc : ContDiffAt ℝ 1 augmented p₀ := hp₀ ▸ contDiffAt_augmented alpha ha
  have hd := (hc.differentiableAt le_rfl).hasFDerivAt
  have hobs : HasFDerivAt observed (jacobian p₀) p₀ := by
    have h := ((contDiffAt_observed_frozen alpha ha).differentiableAt le_rfl).hasFDerivAt
    rw [hp₀]; exact h
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hcomp : ∀ (i : Fin 11 ⊕ Fin 20) (L : Params →L[ℝ] ℝ),
      HasFDerivAt (fun p => augmented p i) L p₀ → L v = 0 := by
    intro i L hL
    rw [hL.unique ((hasFDerivAt_pi'.1 hd) i), ContinuousLinearMap.comp_apply, hv]
    rfl
  have hJ : jacobian p₀ v = 0 := by
    funext i
    exact hcomp (Sum.inl i) ((ContinuousLinearMap.proj i).comp (jacobian p₀))
      ((hasFDerivAt_pi'.1 hobs) i)
  have hex : ∀ i, v (extraColumn i) = 0 := fun i =>
    hcomp (Sum.inr i) (ContinuousLinearMap.proj (extraColumn i)) (hasFDerivAt_apply _ p₀)
  have hsum : v = ∑ j : Sector, v (selectedColumn (sectorEquiv j)) •
      (Pi.single (selectedColumn (sectorEquiv j)) 1 : Params) := by
    funext k
    rw [Finset.sum_apply]
    rcases column_cover k with ⟨j, hj⟩ | ⟨i, hi⟩
    · rw [Finset.sum_eq_single (sectorEquiv.symm j)]
      · simp [hj]
      · intro b _ hb
        have : k ≠ selectedColumn (sectorEquiv b) := fun h => hb (by
          rw [Equiv.eq_symm_apply]
          exact selectedColumn_injective (by rw [hj, h]))
        simp [Pi.single_eq_of_ne this]
      · simp
    · rw [← hi, hex i]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      by_cases h : extraColumn i = selectedColumn (sectorEquiv b)
      · simp [← h, hex i]
      · simp [Pi.single_eq_of_ne h]
  have hM : (selectedMinor p₀).mulVec (fun j => v (selectedColumn (sectorEquiv j))) = 0 := by
    funext i
    have h1 := congrFun hJ (sectorEquiv i)
    rw [hsum, map_sum, Finset.sum_apply] at h1
    rw [Matrix.mulVec, dotProduct]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
    rw [map_smul, Pi.smul_apply, smul_eq_mul, selectedMinor, mul_comm]
  have hdet : (selectedMinor p₀).det ≠ 0 := by rw [hp₀]; exact selectedMinor_det_ne_zero alpha ha
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hM
  rw [hsum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := congrFun hz j
  simp only [Pi.zero_apply] at this
  rw [this, zero_smul]

/-- **GC27, attainment.** The thirty-one observations `augmented` are injective on a nonempty open
set of parameters around every published frozen vector with `alpha ≥ 0`. -/
theorem gc27_upper (alpha : ℝ) (ha : 0 ≤ alpha) :
    ∃ U : Set Params, IsOpen U ∧ frozen alpha 5 ∈ U ∧ InjOn augmented U := by
  obtain ⟨U, hU, h⟩ := locallyInjective_of_fderiv_injective (contDiffAt_augmented alpha ha)
    (augmented_fderiv_injective alpha ha)
  obtain ⟨V, hVU, hV, hmem⟩ := mem_nhds_iff.1 hU
  exact ⟨V, hV, hmem, h.mono hVU⟩

/-- **GC27.** The minimal number of admissible observations that are jointly injective on some
nonempty open parameter set is exactly 31, attained with the eleven model outputs included. -/
theorem gc27_minimal :
    IsLeast {N : ℕ | ∃ h : Fin N → Params → ℝ, (∀ i, GenC1 (h i)) ∧
      ∃ U : Set Params, IsOpen U ∧ U.Nonempty ∧ InjOn (fun p i => h i p) U} 31 := by
  constructor
  · obtain ⟨U, hU, hmem, hinj⟩ := gc27_upper 0 le_rfl
    refine ⟨fun i p => augmented p (finSumFinEquiv.symm i), fun i => genC1_augmented _, U, hU,
      ⟨_, hmem⟩, fun p hp q hq hpq => hinj hp hq ?_⟩
    funext i
    have := congrFun hpq (finSumFinEquiv i)
    simpa using this
  · rintro N ⟨h, hh, U, hU, hne, hinj⟩
    exact gc27_lower hh hU hne hinj

end ReyesMath.GC27
