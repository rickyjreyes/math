import MathProofs.GC22Weak

/-!
# GC22, part 4: existence of weak solutions

`solU P g` applies the companion flow at each frequency to the data `g`; `isSol_solU` shows that it is a
weak solution whenever it is dominated by an `L²` function.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC22
open Sobolev SpectralConc FMult

variable {d n : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The function with Fourier transform `f`, or `0` if `f ∉ L²`. -/
def mk (f : Rd → ℂ) : L2 d :=
  open Classical in if h : MemLp f 2 volume then (FU (d := d)).symm (h.toLp f) else 0

theorem FU_mk {f : Rd → ℂ} (h : MemLp f 2 volume) : (FU (mk f) : Rd → ℂ) =ᵐ[volume] f := by
  rw [mk, dif_pos h, LinearIsometryEquiv.apply_symm_apply]; exact h.coeFn_toLp

theorem norm_mk {f : Rd → ℂ} (h : MemLp f 2 volume) : ‖mk f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 := by
  rw [← norm_FU, SpectralConc.norm_sq_L2]
  exact integral_congr_ae ((FU_mk h).mono fun ξ e => by simp only [e])

theorem continuousOn_mk {F : ℝ → Rd → ℂ} {s : Set ℝ} {G₀ : Rd → ℝ} (hG : MemLp G₀ 2 volume)
    (hm : ∀ t, AEStronglyMeasurable (F t) volume)
    (hb : ∀ᵐ ξ ∂(volume : Measure Rd), ∀ t ∈ s, ‖F t ξ‖ ≤ G₀ ξ)
    (hc : ∀ᵐ ξ ∂(volume : Measure Rd), Continuous fun t => F t ξ) :
    ContinuousOn (fun t => mk (F t)) s := by
  have hmem : ∀ t ∈ s, MemLp (F t) 2 volume := fun t ht =>
    hG.mono' (hm t) (hb.mono fun ξ h => h t ht)
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : ∀ t ∈ s, ‖mk (F t) - mk (F t₀)‖ ^ 2 = ∫ ξ, ‖F t ξ - F t₀ ξ‖ ^ 2 := fun t ht => by
    rw [← norm_FU, map_sub, SpectralConc.norm_sq_L2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (FU (mk (F t))) (FU (mk (F t₀))), FU_mk (hmem t ht),
      FU_mk (hmem t₀ ht₀)] with ξ e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]
  have h2 : Tendsto (fun t => ∫ ξ, ‖F t ξ - F t₀ ξ‖ ^ 2) (𝓝[s] t₀) (𝓝 (∫ _ : Rd, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => 4 * G₀ ξ ^ 2)
      (Eventually.of_forall fun t => ((hm t).sub (hm t₀)).norm.pow 2) ?_ (hG.integrable_sq.const_mul 4) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hb] with ξ h
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h3 := norm_sub_le (F t ξ) (F t₀ ξ)
      have h4 := h t ht
      have h5 := h t₀ ht₀
      have h6 : ‖F t ξ - F t₀ ξ‖ ≤ 2 * G₀ ξ := by linarith
      calc ‖F t ξ - F t₀ ξ‖ ^ 2 ≤ (2 * G₀ ξ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
        _ = _ := by ring
    · filter_upwards [hc] with ξ h
      have h3 : Continuous fun t => ‖F t ξ - F t₀ ξ‖ ^ 2 := (h.sub continuous_const).norm.pow 2
      have h4 := h3.tendsto t₀
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h4
      exact h4.mono_left nhdsWithin_le_nhds
  rw [integral_zero] at h2
  have h3 : Tendsto (fun t => ‖mk (F t) - mk (F t₀)‖ ^ 2) (𝓝[s] t₀) (𝓝 0) :=
    h2.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (h1 t ht).symm)
  have h4 := h3.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h4

theorem hasDerivAt_pair {F F' : ℝ → Rd → ℂ} {ψ : Rd → ℂ} {B : Rd → ℝ} {T t : ℝ} (ht : t ∈ Ioo 0 T)
    (hm : ∀ t, AEStronglyMeasurable (fun ξ => ψ ξ * F t ξ) volume)
    (hi : Integrable (fun ξ => ψ ξ * F t ξ) volume)
    (hm' : AEStronglyMeasurable (fun ξ => ψ ξ * F' t ξ) volume) (hB : Integrable B volume)
    (hb : ∀ᵐ ξ ∂(volume : Measure Rd), ∀ s ∈ Icc 0 T, ‖ψ ξ * F' s ξ‖ ≤ B ξ)
    (hd : ∀ᵐ ξ ∂(volume : Measure Rd), ∀ s, HasDerivAt (fun s => ψ ξ * F s ξ) (ψ ξ * F' s ξ) s) :
    HasDerivAt (fun s => ∫ ξ, ψ ξ * F s ξ) (∫ ξ, ψ ξ * F' t ξ) t := by
  have hε : 0 < min t (T - t) := lt_min ht.1 (by linarith [ht.2])
  have hsub : ∀ s ∈ Metric.ball t (min t (T - t)), s ∈ Icc 0 T := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have h1 := min_le_left t (T - t)
    have h2 := min_le_right t (T - t)
    constructor <;> linarith [hs.1, hs.2]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hε (Eventually.of_forall hm) hi hm'
    (hb.mono fun ξ h s hs => h s (hsub s hs)) hB (hd.mono fun ξ h s _ => h s)).2

/-- The coefficients of the monic polynomial at frequency `ξ`. -/
def co (P : Fin (n + 2) → MvPolynomial (Fin d) ℂ) (ξ : Rd) : Fin (n + 1) → ℂ := fun j =>
  sym (P j.castSucc) ξ / sym (P (Fin.last (n + 1))) ξ

/-- The Fourier transforms of the data. -/
def vec (g : Fin (n + 1) → L2 d) (ξ : Rd) : Fin (n + 1) → ℂ := fun j => FU (g j) ξ

/-- `û_j(t, ξ)`. -/
def uhat (P : Fin (n + 2) → MvPolynomial (Fin d) ℂ) (g : Fin (n + 1) → L2 d) (t : ℝ) (ξ : Rd) :
    Fin (n + 1) → ℂ := flow t (co P ξ) (vec g ξ)

/-- The solution obtained by solving the ordinary differential equation at each frequency. -/
def solU (P : Fin (n + 2) → MvPolynomial (Fin d) ℂ) (g : Fin (n + 1) → L2 d) (j : Fin (n + 1))
    (t : ℝ) : L2 d := mk fun ξ => uhat P g t ξ j

theorem measurable_co (P : Fin (n + 2) → MvPolynomial (Fin d) ℂ) : Measurable (co (d := d) P) :=
  measurable_pi_lambda _ fun _ => (continuous_sym _).measurable.div (continuous_sym _).measurable

theorem continuous_flow_apply (j : Fin (n + 1)) :
    Continuous fun q : ℝ × (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) => flow q.1 q.2.1 q.2.2 j :=
  (continuous_apply j).comp continuous_flow

theorem aesm_vec (g : Fin (n + 1) → L2 d) : AEStronglyMeasurable (vec g) (volume : Measure Rd) :=
  (aemeasurable_pi_iff.2 fun j =>
    (Lp.aestronglyMeasurable (FU (g j))).aemeasurable).aestronglyMeasurable

theorem aesm_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : Rd → X} {h : Rd → Y}
    (hf : AEStronglyMeasurable f volume) (hh : AEStronglyMeasurable h volume)
    {k : ℝ × X × Y → ℂ} (hk : Continuous k) (t : ℝ) :
    AEStronglyMeasurable (fun ξ => k (t, f ξ, h ξ)) volume :=
  hk.comp_aestronglyMeasurable (aestronglyMeasurable_const.prodMk (hf.prodMk hh))

theorem aesm_uhat (P : Fin (n + 2) → MvPolynomial (Fin d) ℂ) (g : Fin (n + 1) → L2 d) (t : ℝ)
    (j : Fin (n + 1)) : AEStronglyMeasurable (fun ξ => uhat P g t ξ j) volume :=
  aesm_comp (measurable_co P).aestronglyMeasurable (aesm_vec g) (continuous_flow_apply j) t

theorem uhat_deriv (P : Fin (n + 2) → MvPolynomial (Fin d) ℂ) (g : Fin (n + 1) → L2 d) (ξ : Rd)
    (t : ℝ) (j : Fin (n + 1)) :
    HasDerivAt (fun t => uhat P g t ξ j) (comp (co P ξ) (uhat P g t ξ) j) t :=
  hasDerivAt_pi.1 (hasDerivAt_flow _ _ t) j

theorem isSol_solU {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} (hP : P (Fin.last (n + 1)) ≠ 0)
    (g : Fin (n + 1) → L2 d) {T : ℝ} {G₀ : Rd → ℝ} (hG : MemLp G₀ 2 volume)
    (hb : ∀ᵐ ξ ∂(volume : Measure Rd), ∀ t ∈ Icc 0 T, ‖uhat P g t ξ‖ ≤ G₀ ξ) :
    IsSol P T g (solU P g) ∧
      ∀ j, ∀ t ∈ Icc 0 T, (FU (solU P g j t) : Rd → ℂ) =ᵐ[volume] fun ξ => uhat P g t ξ j := by
  have hbj : ∀ j, ∀ᵐ ξ ∂(volume : Measure Rd), ∀ t ∈ Icc 0 T, ‖uhat P g t ξ j‖ ≤ G₀ ξ := fun j =>
    hb.mono fun ξ h t ht => (norm_le_pi_norm _ j).trans (h t ht)
  have hmem : ∀ j, ∀ t ∈ Icc 0 T, MemLp (fun ξ => uhat P g t ξ j) 2 volume := fun j t ht =>
    hG.mono' (aesm_uhat P g t j) ((hbj j).mono fun ξ h => h t ht)
  have hFU : ∀ j, ∀ t ∈ Icc 0 T, (FU (solU P g j t) : Rd → ℂ) =ᵐ[volume] fun ξ => uhat P g t ξ j :=
    fun j t ht => FU_mk (hmem j t ht)
  -- pairings with test functions
  have hpair : ∀ (Q : MvPolynomial (Fin d) ℂ) (φ : SchwartzMap Rd ℂ) j, ∀ t ∈ Icc 0 T,
      ⟪toL2 (adj Q φ), solU P g j t⟫_ℂ =
        ∫ ξ, (conj (FU (toL2 φ) ξ) * sym Q ξ) * uhat P g t ξ j := fun Q φ j t ht => by
    rw [inner_adj]
    exact integral_congr_ae ((hFU j t ht).mono fun ξ e => by simp only [e]; ring)
  have hψm : ∀ (Q : MvPolynomial (Fin d) ℂ) (φ : SchwartzMap Rd ℂ),
      MemLp (fun ξ => conj (FU (toL2 φ) ξ) * sym Q ξ) 2 volume := fun Q φ => by
    refine (Lp.memLp (FU (toL2 (adj Q φ)))).star.ae_eq ((FU_adj Q φ).mono fun ξ e => ?_)
    show conj (FU (toL2 (adj Q φ)) ξ) = _
    rw [e, map_mul, Complex.conj_conj, mul_comm]
  have hone : ∀ φ : SchwartzMap Rd ℂ, adj (1 : MvPolynomial (Fin d) ℂ) φ = φ := fun φ => by
    apply toL2_injective
    apply (FU (d := d)).injective
    rw [Lp.ext_iff]
    filter_upwards [FU_adj (1 : MvPolynomial (Fin d) ℂ) φ] with ξ e
    rw [e, sym, map_one, map_one, one_mul]
  have hder : ∀ (Q : MvPolynomial (Fin d) ℂ) (φ : SchwartzMap Rd ℂ) (j : Fin (n + 1)) (F' : ℝ → Rd → ℂ),
      (∀ t, AEStronglyMeasurable (F' t) volume) →
      (∀ᵐ ξ ∂(volume : Measure Rd), ∀ s, HasDerivAt
        (fun s => (conj (FU (toL2 φ) ξ) * sym Q ξ) * uhat P g s ξ j) (F' s ξ) s) →
      ∀ B : Rd → ℝ, Integrable B volume →
      (∀ᵐ ξ ∂(volume : Measure Rd), ∀ s ∈ Icc 0 T, ‖F' s ξ‖ ≤ B ξ) → ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => ⟪toL2 (adj Q φ), solU P g j s⟫_ℂ) (∫ ξ, F' t ξ) t := by
    intro Q φ j F' hm' hd B hB hb' t ht
    have h1 := hasDerivAt_pair (ψ := fun _ => 1) (F := fun s ξ =>
      (conj (FU (toL2 φ) ξ) * sym Q ξ) * uhat P g s ξ j) (F' := F') (B := B) ht
      (fun s => by simpa using (hψm Q φ).1.mul (aesm_uhat P g s j))
      (by simpa using (hψm Q φ).integrable_mul (hmem j t ⟨ht.1.le, ht.2.le⟩))
      (by simpa using hm' t) hB (by simpa using hb') (by simpa using hd)
    simp only [one_mul] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hpair Q φ j s ⟨hs.1.le, hs.2.le⟩
  refine ⟨⟨fun j => ?_, fun j => ?_, fun j φ t ht => ?_, fun φ t ht => ?_⟩, hFU⟩
  · have h1 : (fun ξ => uhat P g 0 ξ j) = (FU (g j) : Rd → ℂ) := by
      funext ξ; rw [uhat, flow_zero]; rfl
    rw [solU, h1, mk, dif_pos (Lp.memLp _), Lp.toLp_coeFn, LinearIsometryEquiv.symm_apply_apply]
  · exact continuousOn_mk hG (fun t => aesm_uhat P g t j) (hbj j)
      (Eventually.of_forall fun ξ => continuous_iff_continuousAt.2 fun t => (uhat_deriv P g ξ t j).continuousAt)
  · have h1 := hder 1 φ j.castSucc (fun s ξ => (conj (FU (toL2 φ) ξ) * sym 1 ξ) * uhat P g s ξ j.succ)
      (fun s => (hψm 1 φ).1.mul (aesm_uhat P g s _))
      (Eventually.of_forall fun ξ s => by
        refine ((uhat_deriv P g ξ s j.castSucc).const_mul _).congr_deriv ?_
        rw [comp_apply_lt _ _ _ (by simp)]; rfl)
      (fun ξ => ‖conj (FU (toL2 φ) ξ) * sym 1 ξ‖ * G₀ ξ) ((hψm 1 φ).norm.integrable_mul hG)
      ((hbj j.succ).mono fun ξ h s hs => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h s hs) (norm_nonneg _)) t ht
    rw [← hpair 1 φ j.succ t ⟨ht.1.le, ht.2.le⟩, hone] at h1
    exact h1
  · have h1 := hder (P (Fin.last (n + 1))) φ (Fin.last n)
      (fun s ξ => -∑ j : Fin (n + 1), (conj (FU (toL2 φ) ξ) * sym (P j.castSucc) ξ) * uhat P g s ξ j)
      (fun s => (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (hψm (P j.castSucc) φ).1.mul (aesm_uhat P g s j)).neg)
      (by
        filter_upwards [ae_sym_ne_zero hP] with ξ h0 s
        refine ((uhat_deriv P g ξ s (Fin.last n)).const_mul _).congr_deriv ?_
        rw [comp_apply_last _ _ _ (by simp), mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [co]; field_simp)
      (fun ξ => ∑ j : Fin (n + 1), ‖conj (FU (toL2 φ) ξ) * sym (P j.castSucc) ξ‖ * G₀ ξ)
      (integrable_finset_sum _ fun j _ => (hψm (P j.castSucc) φ).norm.integrable_mul hG)
      (by
        filter_upwards [ae_all_iff.2 hbj] with ξ h s hs
        rw [norm_neg]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h j s hs) (norm_nonneg _)) t ht
    refine h1.congr_deriv ?_
    have hI : ∀ j : Fin (n + 1), Integrable (fun ξ =>
        (conj (FU (toL2 φ) ξ) * sym (P j.castSucc) ξ) * uhat P g t ξ j) volume := fun j =>
      (hψm (P j.castSucc) φ).integrable_mul (hmem j t ⟨ht.1.le, ht.2.le⟩)
    rw [integral_neg, integral_finset_sum _ fun j _ => hI j]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (hpair _ φ j t ⟨ht.1.le, ht.2.le⟩).symm

end ReyesMath.GC22
