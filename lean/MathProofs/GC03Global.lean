import MathProofs.GC03Exist

/-!
# Global weak energy solutions: the limit
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal NNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- Uniformly bounded families of truncated solutions. -/
theorem trunc_family {p : ℕ} {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ)
    (ha : 0 < (s - 1) / 2) (hb : 0 < (r - 1) / 2) {u₀ : L2 d} (hu : InX p s u₀) :
    ∃ W : ℕ → ℝ → L2 d, ∃ B : ℝ, (∀ n, W n 0 = u₀) ∧
      (∀ n t, HasDerivAt (W n) ((-I) • Gr p ha hb β γ n (W n t)) t) ∧ (∀ n t, ‖W n t‖ = ‖u₀‖) ∧
      (∀ n t, EN p ((s - 1) / 2) ((r - 1) / 2) β γ n (W n t) =
        EN p ((s - 1) / 2) ((r - 1) / 2) β γ n u₀) ∧
      (∀ n t, ‖W n t‖ ^ 2 ≤ B) ∧ (∀ n t, qN p n (W n t) ≤ B) ∧
      ∀ n t, Ph ((s - 1) / 2) n (W n t) ≤ B := by
  choose W h1 h2 h3 h4 using fun n : ℕ => trunc_solution p ha hb β γ n u₀
  obtain ⟨C, hC, h5⟩ := EN_coercive (d := d) p (β := β) hb (by linarith : (r - 1) / 2 < (s - 1) / 2) hγ
  obtain ⟨M, hM⟩ := (EN_tendsto (β := β) (γ := γ) hr hrs hu).bddAbove_range
  have h6 : ∀ n : ℕ, EN p ((s - 1) / 2) ((r - 1) / 2) β γ n u₀ ≤ M := fun n => hM ⟨n, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = M + C * ‖u₀‖ ^ 2 := ⟨_, rfl⟩
  have h7 : ∀ n t, qN p n (W n t) / 2 + γ / 2 * Ph ((s - 1) / 2) n (W n t) ≤ L := fun n t => by
    have := h5 n (W n t)
    rw [h4, h3] at this
    linarith [h6 n]
  have h8 : ∀ n t, qN p n (W n t) ≤ 2 * L := fun n t => by
    have := mul_nonneg (half_pos hγ).le (Ph_nonneg (a := (s - 1) / 2) n (W n t))
    linarith [h7 n t]
  have h9 : ∀ n t, Ph ((s - 1) / 2) n (W n t) ≤ 2 * L / γ := fun n t => by
    rw [le_div_iff₀ hγ]
    have := qN_nonneg p n (W n t)
    linarith [h7 n t]
  refine ⟨W, max (‖u₀‖ ^ 2) (max (2 * L) (2 * L / γ)), h1, h2, h3, h4, fun n t => ?_, fun n t => ?_,
    fun n t => ?_⟩
  · rw [h3]; exact le_max_left _ _
  · exact (h8 n t).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h9 n t).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- A curve of bounded elements of the energy space solving the tested equation conserves mass. -/
theorem mass_conserved {p : ℕ} {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s) {u : ℝ → L2 d} {B : ℝ}
    (hB : ∀ t, 0 ≤ t → u t ∈ Bd (d := d) p s B)
    (hc : ∀ ζ : L2 d, ∀ T > 0, ∀ τ ∈ Icc 0 T,
      Tendsto (fun t => inner ℂ (u t) ζ) (𝓝[Icc 0 T] τ) (𝓝 (inner ℂ (u τ) ζ)))
    (hi : ∀ η, InX p s η → ∀ T, 0 ≤ T → IntervalIntegrable (fun t => rhs p 1 β γ r s (u t) η) volume 0 T)
    (he : ∀ η, InX p s η → ∀ t, 0 ≤ t →
      inner ℂ η (u t) - inner ℂ η (u 0) = ∫ τ in (0 : ℝ)..t, rhs p 1 β γ r s (u τ) η)
    {T : ℝ} (hT : 0 ≤ T) : ‖u T‖ = ‖u 0‖ := by
  rcases hT.eq_or_lt with h0 | h0
  · rw [← h0]
  obtain ⟨C, hC⟩ := rhs_bound (d := d) (p := p) (δ := 1) (β := β) (γ := γ) hr hrs B
  have hlim : ∀ τ ∈ Icc 0 T, Tendsto (fun t => rhs p 1 β γ r s (u τ) (u t)) (𝓝[Icc 0 T] τ)
      (𝓝 (rhs p 1 β γ r s (u τ) (u τ))) := fun τ hτ =>
    tendsto_rhs hr hrs (hB τ hτ.1).1
      (by filter_upwards [self_mem_nhdsWithin] with t ht using hB t ht.1) (hB τ hτ.1)
      fun ζ => hc ζ T h0 τ hτ
  have key := product_rule (𝒦 := Bd (d := d) p s B) (y := u) (z := u)
    (R := fun τ η => rhs p 1 β γ r s (u τ) η) (Q := fun τ η => rhs p 1 β γ r s (u τ) η) (B := C) h0
    (fun t ht => hB t ht.1) (fun t ht => hB t ht.1) (fun η hη => hi η hη.1 T hT)
    (fun η hη t ht => he η hη.1 t ht.1) (fun η hη => hi η hη.1 T hT)
    (fun η hη t ht => he η hη.1 t ht.1) (fun τ hτ η hη => hC _ (hB τ hτ.1) _ hη)
    (fun τ hτ η hη => hC _ (hB τ hτ.1) _ hη) hlim hlim
  simp only [rhs_self, intervalIntegral.integral_zero] at key
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, sub_eq_zero] at key
  have h1 : ‖u T‖ ^ 2 = ‖u 0‖ ^ 2 := by exact_mod_cast key
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

set_option maxHeartbeats 1000000 in
/-- **Global weak energy solutions.**  Every datum of the energy space has a global weak energy
solution.  Mass is conserved and the solution stays in a bounded subset of the energy space. -/
theorem exists_global {p : ℕ} (hp : 1 ≤ p) {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ)
    {u₀ : L2 d} (hu : InX p s u₀) : ∃ u : ℝ → L2 d, u 0 = u₀ ∧ (∀ T, 0 ≤ T → WeakSol p 1 β γ r s T u) ∧
      (∀ t, 0 ≤ t → ‖u t‖ = ‖u₀‖) ∧ ∃ B : ℝ, ∀ t, 0 ≤ t → u t ∈ Bd (d := d) p s B := by
  have hs : 1 < s := hr.trans hrs
  have ha : 0 < (s - 1) / 2 := by linarith
  have hb : 0 < (r - 1) / 2 := by linarith
  obtain ⟨W, B, w0, w1, w2, w3, b1, b2, b3⟩ := trunc_family (β := β) hr hrs hγ ha hb hu
  -- equicontinuity
  have hder : ∀ η : L2 d, ∀ n t, HasDerivAt (fun t => inner ℂ η (W n t))
      (-I * inner ℂ η (Gr p ha hb β γ n (W n t))) t := fun η n t => by
    have h1 := ((innerSL ℂ η).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (w1 n t)
    rw [ContinuousLinearMap.coe_restrictScalars', innerSL_apply, inner_smul_right] at h1
    exact h1
  have hG : ∀ η : L2 d, InX p s η → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t,
      ‖-I * inner ℂ η (Gr p ha hb β γ n (W n t))‖ ≤ C := fun η hη => by
    obtain ⟨C, hC, h1⟩ := gr_bound (β := β) (γ := γ) hr hrs ha hb (B := B) hη
    refine ⟨C, hC, fun n t => ?_⟩
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact h1 n _ (b1 n t) (b2 n t) (b3 n t)
  have hLip : ∀ η : L2 d, InX p s η → ∃ C : ℝ, ∀ n t t',
      ‖inner ℂ η (W n t) - inner ℂ η (W n t')‖ ≤ C * |t - t'| := fun η hη => by
    obtain ⟨C, -, h1⟩ := hG η hη
    refine ⟨C, fun n t t' => ?_⟩
    have h2 := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => inner ℂ η (W n t)) (fun x _ => (hder η n x).hasDerivWithinAt) (fun x _ => h1 n x) (mem_univ t') (mem_univ t)
    rwa [Real.norm_eq_abs] at h2
  obtain ⟨φ, hφ, u, hw⟩ := weak_all_times (energyspace_dense (d := d) p hs) W
    (fun n t => (w2 n t).le) hLip
  have hφt := hφ.tendsto_atTop
  have hu0 : u 0 = u₀ := by
    refine ext_inner_left ℂ fun z => ?_
    have h1 := hw 0 z
    simp only [w0] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hmem : ∀ t, InX p s (u t) ∧ Kin p (u t) ≤ B ∧ Pw (s + 1) (u t) ≤ (s + 1) * B := fun t =>
    mem_lim hp ha hφt (hw t) (fun n => b1 _ t) (fun n => b2 _ t) fun n => b3 _ t
  have hle : ∀ t, ‖u t‖ ≤ ‖u₀‖ := fun t => norm_le_of_weak (fun n => (w2 (φ n) t).le) (hw t (u t))
  obtain ⟨B', hB'⟩ : ∃ B', B' = max ‖u₀‖ (max B ((s + 1) * B)) := ⟨_, rfl⟩
  have hBd : ∀ t, u t ∈ Bd (d := d) p s B' := fun t => by
    rw [hB']
    exact ⟨(hmem t).1, (hle t).trans (le_max_left _ _),
      (hmem t).2.1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hmem t).2.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  -- the equation
  have hlimG : ∀ η : L2 d, InX p s η → ∀ t, Tendsto (fun n => -I *
      inner ℂ η (Gr p ha hb β γ (φ n) (W (φ n) t))) atTop (𝓝 (rhs p 1 β γ r s (u t) η)) := by
    intro η hη t
    have h1 := (gr_lim (β := β) (γ := γ) hp hr hrs ha hb hφt (hw t) (fun n => b1 _ t) (fun n => b2 _ t)
      (fun n => b3 _ t) (hmem t).1 hη).const_mul (-I)
    rw [rhs, Complex.ofReal_one, one_mul]; exact h1
  have hcont : ∀ η : L2 d, ∀ n, Continuous fun t => -I * inner ℂ η (Gr p ha hb β γ n (W n t)) := by
    intro η n
    have h1 : Continuous (W n) := continuous_iff_continuousAt.2 fun t => (w1 n t).continuousAt
    exact continuous_const.mul (continuous_const.inner ((Gr_lip p ha hb β γ n).continuous.comp h1))
  have hint : ∀ η : L2 d, InX p s η → ∀ T : ℝ,
      IntervalIntegrable (fun t => rhs p 1 β γ r s (u t) η) volume 0 T := by
    intro η hη T
    obtain ⟨C, hC, h1⟩ := hG η hη
    have hm : AEStronglyMeasurable (fun t => rhs p 1 β γ r s (u t) η) (volume : Measure ℝ) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hcont η (φ n)).aestronglyMeasurable)
        (Eventually.of_forall fun t => hlimG η hη t)
    refine (intervalIntegrable_const (c := C)).mono_fun hm.restrict (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg hC]
    exact le_of_tendsto' (hlimG η hη t).norm fun n => h1 (φ n) t
  have hweak : ∀ η : L2 d, InX p s η → ∀ t : ℝ,
      inner ℂ η (u t) - inner ℂ η (u 0) = ∫ τ in (0 : ℝ)..t, rhs p 1 β γ r s (u τ) η := by
    intro η hη t
    obtain ⟨C, hC, h1⟩ := hG η hη
    have h2 := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (a := 0) (b := t) (l := atTop)
      (F := fun n τ => -I * inner ℂ η (Gr p ha hb β γ (φ n) (W (φ n) τ)))
      (f := fun τ => rhs p 1 β γ r s (u τ) η) (fun _ => C)
      (Eventually.of_forall fun n => (hcont η (φ n)).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun τ _ => h1 (φ n) τ) intervalIntegrable_const
      (Eventually.of_forall fun τ _ => hlimG η hη τ)
    have h3 : ∀ n, ∫ τ in (0 : ℝ)..t, -I * inner ℂ η (Gr p ha hb β γ (φ n) (W (φ n) τ)) =
        inner ℂ η (W (φ n) t) - inner ℂ η (W (φ n) 0) := fun n =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hder η (φ n) τ)
        ((hcont η (φ n)).intervalIntegrable _ _)
    simp only [h3] at h2
    exact tendsto_nhds_unique ((hw t η).sub (hw 0 η)) h2
  -- weak continuity
  have hwc : ∀ ζ : L2 d, ∀ T > 0, ∀ τ ∈ Icc 0 T,
      Tendsto (fun t => inner ℂ (u t) ζ) (𝓝[Icc 0 T] τ) (𝓝 (inner ℂ (u τ) ζ)) := by
    intro ζ T _ τ _
    have h1 : Tendsto (fun t => inner ℂ ζ (u t)) (𝓝 τ) (𝓝 (inner ℂ ζ (u τ))) := by
      refine tendsto_of_dense (energyspace_dense (d := d) p hs) hle (hle τ) (fun η hη => ?_) ζ
      obtain ⟨C, hC⟩ := hLip η hη
      have h2 : ∀ t, ‖inner ℂ η (u t) - inner ℂ η (u τ)‖ ≤ C * |t - τ| := fun t =>
        le_of_tendsto' ((hw t η).sub (hw τ η)).norm fun n => hC (φ n) t τ
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) h2 ?_
      have h3 : Continuous fun t : ℝ => C * |t - τ| := by fun_prop
      have h4 := h3.tendsto τ
      rwa [sub_self, abs_zero, mul_zero] at h4
    have h5 := (Complex.continuous_conj.tendsto _).comp h1
    rw [inner_conj_symm] at h5
    exact (h5.congr fun t => by rw [Function.comp_apply, inner_conj_symm]).mono_left nhdsWithin_le_nhds
  have hmass : ∀ t, 0 ≤ t → ‖u t‖ = ‖u₀‖ := fun t ht => by
    rw [mass_conserved (β := β) (γ := γ) hr hrs (fun t _ => hBd t) hwc (fun η hη T _ => hint η hη T)
      (fun η hη t _ => hweak η hη t) ht, hu0]
  refine ⟨u, hu0, fun T hT => ⟨fun t _ => (hmem t).1, fun t ht => by rw [hmass t ht.1, hu0],
    fun t ht => ?_, fun η hη => hint η hη T, fun η hη t _ => hweak η hη t⟩, hmass, B', fun t _ => hBd t⟩
  rw [hu0]
  exact energy_lim hp hr hrs hγ hφt (hw t) (fun n => b1 _ t) (fun n => b2 _ t)
    (fun n => by rw [w2, hmass t ht.1]) (fun n => (w3 (φ n) t).le)
    ((EN_tendsto hr hrs hu).comp hφt) (hmem t).1

end ReyesMath.GC03
