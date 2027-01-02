import MathProofs.GC18StrongShell
import MathProofs.GC16PairExclusion

/-! Multiplicity modulo phase and translation, without any hypothesis on winding. -/
open Filter Topology MeasureTheory Set
open scoped ComplexConjugate Real
namespace ReyesMath.GC18
open Sobolev Sobolev.H2 StrictBinding GC16Tube GC17Rot GC17Radial GC37 GC17
open GC16EulerLagrange GC06SpectralMerging

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

private theorem no_period {f : R2 → ℂ} (hf : Continuous f)
    (hd : Tendsto f (cocompact R2) (𝓝 0)) (hn : ∃ x, f x ≠ 0)
    (y : R2) (hy : ∀ x, ‖f (x + y)‖ = ‖f x‖) : y = 0 := by
  obtain ⟨z, hz⟩ := hn
  have h := hd.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ‖f z‖ by
    simpa using norm_pos_iff.mpr hz))
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp h
  have hc : IsCompact {x | ‖f z‖ ≤ ‖f x‖} := by
    refine hK.of_isClosed_subset (isClosed_le continuous_const hf.norm) ?_
    intro x hx
    by_contra hx'
    exact (not_lt.mpr (show ‖f z‖ ≤ ‖f x‖ from hx)) (hsub hx')
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn ⟨z, le_refl ‖f z‖⟩ continuous_norm.continuousOn
  have hp : ‖x + y‖ ≤ ‖x‖ := hmax (show x + y ∈ {w | ‖f z‖ ≤ ‖f w‖} by
    simp only [mem_setOf_eq, hy]; exact hx)
  have hm : ‖x - y‖ ≤ ‖x‖ := hmax (show x - y ∈ {w | ‖f z‖ ≤ ‖f w‖} by
    have hh := hy (x - y)
    rw [sub_add_cancel] at hh
    exact le_trans (show ‖f z‖ ≤ ‖f x‖ from hx) hh.le)
  by_contra hne
  nlinarith [parallelogram_law_with_norm ℝ x y, norm_nonneg (x + y), norm_nonneg (x - y),
    sq_pos_of_pos (norm_pos_iff.mpr hne)]

private theorem rep_equiv {U V : H2 2} {f g : R2 → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hu : (U.val : R2 → ℂ) =ᵐ[volume] f) (hv : (V.val : R2 → ℂ) =ᵐ[volume] g)
    (he : PhaseTranslationEquiv U V) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ y : R2, ∀ x, g x = c * f (x + y) := by
  obtain ⟨c, hc, y, rfl⟩ := he
  refine ⟨c, hc, y, congrFun (Measure.eq_of_ae_eq (μ := volume) ?_ hg
    (continuous_const.mul (hf.comp (continuous_id.add continuous_const))))⟩
  have h : ((smul c (translate y U)).val : R2 → ℂ) =ᵐ[volume] fun x => c * U.val (x + y) :=
    vl_partner_ae c y U
  filter_upwards [hv, h, (mp_add_right y).quasiMeasurePreserving.ae_eq_comp hu] with x h1 h2 h3
  exact h1.symm.trans (h2.trans (congrArg (c * ·) h3))

private theorem rep_rot (U : H2 2) {f : R2 → ℂ} (hu : (U.val : R2 → ℂ) =ᵐ[volume] f) (a : ℝ) :
    ((rotU a U).val : R2 → ℂ) =ᵐ[volume] fun x => f (rotE a x) :=
  (coeFn_rotL2 a U.val).trans ((rotE a).measurePreserving.quasiMeasurePreserving.ae_eq_comp hu)

private theorem centered {f : R2 → ℂ} (hf : Continuous f)
    (hd : Tendsto f (cocompact R2) (𝓝 0)) (hn : ∃ x, f x ≠ 0)
    (he : ∀ x, ‖f (-x)‖ = ‖f x‖)
    (hr : ∀ a : ℝ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ y : R2, ∀ x, f (rotE a x) = c * f (x + y))
    (hj : ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ y : R2, ∀ x, conj (f x) = c * f (x + y)) :
    ∀ a x, f (rotE a x) = f x := by
  obtain ⟨b, hb, z, hj⟩ := hj
  have hz : z = 0 := by
    apply no_period hf hd hn
    intro x
    simpa [norm_mul, hb] using (congrArg norm (hj x)).symm
  subst z
  simp only [add_zero] at hj
  intro a
  obtain ⟨c, hc, y, h⟩ := hr (a / 2)
  have hnorm : ∀ x, ‖f (rotE (a / 2) x)‖ = ‖f (x + y)‖ := fun x => by
    rw [h, norm_mul, hc, one_mul]
  have hy : y + y = 0 := by
    apply no_period hf hd hn
    intro x
    have hh := hnorm (-(x + y))
    rw [map_neg, he, hnorm, show -(x + y) + y = -x by abel, he] at hh
    rwa [← add_assoc]
  have hy' : y = 0 := by
    have hh : (2 : ℝ) • y = 0 := by rw [two_smul, hy]
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  subst y
  simp only [add_zero] at h
  obtain ⟨w, hw⟩ := hn
  have hreal : conj c = c := by
    have hh := hj (rotE (a / 2) w)
    rw [h, map_mul, hj, mul_left_comm b c] at hh
    exact mul_right_cancel₀ (mul_ne_zero (norm_ne_zero_iff.mp (hb.symm ▸ one_ne_zero)) hw) hh
  have hsq : c * c = 1 := by
    calc
      c * c = c * conj c := by rw [hreal]
      _ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  intro x
  have hr2 : rotE a x = rotE (a / 2) (rotE (a / 2) x) := by
    have hcos := Real.cos_add (a / 2) (a / 2)
    have hsin := Real.sin_add (a / 2) (a / 2)
    rw [add_halves] at hcos hsin
    ext i
    fin_cases i <;> simp [rotE_apply, hcos, hsin] <;> ring
  rw [hr2, h, h, ← mul_assoc, hsq, one_mul]

/-- If a mass has just one phase-translation class, it contains a genuinely
rotation-invariant representative. Conjugation rules out a nontrivial character. -/
theorem radial_of_one_class {m : ℝ} (hm : 0 < m)
    (hall : ∀ U V : H2 2, M U = m → IsMinimizer β γ k U → M V = m →
      IsMinimizer β γ k V → PhaseTranslationEquiv U V)
    (U : H2 2) (hu : M U = m) (hU : IsMinimizer β γ k U) : RadialAboutPoint U := by
  obtain ⟨g, hg, _, hgu⟩ := exists_cont_rep (toSp U)
  change (U.val : R2 → ℂ) =ᵐ[volume] g at hgu
  obtain ⟨c, hc, y, hy⟩ := rep_equiv hg (hg.comp (rotE π).continuous) hgu (rep_rot U hgu π)
    (hall U _ hu hU ((M_rotU π U).trans hu) (isMinimizer_rotU hU π))
  let z := (2 : ℝ)⁻¹ • y
  have hzz : z + z = y := by
    rw [← two_smul ℝ z]; unfold z; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  let W := translate z U
  have hw : M W = m := (M_translate z U).trans hu
  have hW := isMinimizer_translate hU z
  obtain ⟨f, hf, hd, hfw⟩ := exists_cont_rep (toSp W)
  change (W.val : R2 → ℂ) =ᵐ[volume] f at hfw
  have heq : f = fun x => g (x + z) := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_ hf (hg.comp (continuous_id.add continuous_const))
    exact hfw.symm.trans ((coeFn_transL2 z U.val).trans
      ((mp_add_right z).quasiMeasurePreserving.ae_eq_comp hgu))
  have he : ∀ x, ‖f (-x)‖ = ‖f x‖ := by
    intro x
    have hp : rotE π (x - z) = -x + z := by
      ext i; fin_cases i <;> simp [rotE_apply] <;> ring
    have h := hy (x - z)
    change g (rotE π (x - z)) = _ at h
    rw [hp, show x - z + y = x + z by rw [← hzz]; abel] at h
    simp only [heq, h, norm_mul, hc, one_mul]
  have hn : ∃ x, f x ≠ 0 := by
    by_contra! h
    have hz : W.val = 0 := by
      apply Lp.ext
      filter_upwards [hfw, Lp.coeFn_zero ℂ 2 (volume : Measure R2)] with x hx hx'
      rw [hx, h, hx']; rfl
    rw [M, hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hw
    exact hm.ne hw
  have hr : ∀ a : ℝ, ∃ b : ℂ, ‖b‖ = 1 ∧ ∃ t : R2, ∀ x, f (rotE a x) = b * f (x + t) :=
    fun a => rep_equiv hf (hf.comp (rotE a).continuous) hfw (rep_rot W hfw a)
      (hall W _ hw hW ((M_rotU a W).trans hw) (isMinimizer_rotU hW a))
  have hj : IsMinimizer β γ k (conjU W) := by
    refine ⟨by rw [M_conjU]; exact hW.1, ?_⟩
    rw [M_conjU, energy_conjU, hW.2]
  have hrep : ((conjU W).val : R2 → ℂ) =ᵐ[volume] fun x => conj (f x) := by
    filter_upwards [conjU_val_ae W, hfw] with x hx hx'
    rw [hx, hx']
  have hcon := rep_equiv hf (show Continuous (fun x => conj (f x)) from Complex.continuous_conj.comp hf) hfw hrep
    (hall W _ hw hW ((M_conjU W).trans hw) hj)
  refine ⟨z, fun a => ext_of_val ?_⟩
  apply Lp.ext
  filter_upwards [rep_rot W hfw a, hfw] with x hx hx'
  exact hx.trans ((centered hf hd hn he hr hcon a x).trans hx'.symm)

/-- Strong-shell multiplicity at every positive mass, modulo phase and translation only. -/
theorem strong_shell_two : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ β γ k : ℝ, 0 < β → 0 < γ →
    κ₀ * β ^ 2 ≤ k ^ 4 * γ → ∀ m : ℝ, 0 < m → ∃ U V : H2 2,
      M U = m ∧ IsMinimizer β γ k U ∧ M V = m ∧ IsMinimizer β γ k V ∧
      ¬ PhaseTranslationEquiv U V := by
  obtain ⟨κ, hk, h⟩ := strong_shell
  refine ⟨κ, hk, fun β γ k hb hg hs m hm => ?_⟩
  obtain ⟨U, hu, hE⟩ := GC16AllMass.minimizer_exists_all hb hg k hm
  have hU : IsMinimizer β γ k U := ⟨by rwa [hu], by rw [hu]; exact hE⟩
  by_contra! hall
  exact h β γ k hb hg hs U hU (radial_of_one_class hm hall U hu hU)

#print axioms strong_shell_two
end ReyesMath.GC18
