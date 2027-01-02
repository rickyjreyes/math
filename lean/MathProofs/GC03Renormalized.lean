import MathProofs.GC03Main

/-!
# The renormalized identity for distributional solutions
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The mollified right-hand side is continuous. -/
theorem continuous_rhs_rx [NeZero d] {p : ℕ} {σ M : ℝ} (hσ0 : 0 ≤ σ) (hσ : 2 * σ < d)
    {δ β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (n : ℕ) {f : L2 d} (h1 : Hom σ M f)
    (h2 : ∀ R : ℝ, IntegrableOn (fun x => ‖f x‖ ^ s) (Metric.ball (0 : Rd) R)) :
    Continuous fun x => rhs p δ β γ r s f (toL2 (rx n x)) := by
  have hFloc : LocallyIntegrable (fun y => Fnl β γ r s (f y)) volume :=
    locInt_of_balls fun R => (Fnl_intOn hr hrs (h2 R)).1
  have c1 : Continuous fun x => form p f (toL2 (rx n x)) :=
    continuous_form_rx n f (form_hom0 hσ0 hσ h1 (r0 n)).1
  have c2 : Continuous (mo n fun y => Fnl β γ r s (f y)) := (mo_smooth n hFloc).continuous
  have c3 : Continuous fun x => -I * ((δ : ℂ) * form p f (toL2 (rx n x)) +
      mo n (fun y => Fnl β γ r s (f y)) x) :=
    continuous_const.mul ((continuous_const.mul c1).add c2)
  exact c3.congr fun x => (rhs_rx p n δ β γ r s f x).symm

/-- Pointwise bound of the mollified right-hand side on a ball. -/
theorem norm_rhs_rx_le [NeZero d] {p : ℕ} {σ M : ℝ} (hσ0 : 0 ≤ σ) (hσ : 2 * σ < d)
    {γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (n : ℕ) (R : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ β : ℝ, 0 ≤ δ → δ ≤ 1 → |β| ≤ 1 → ∀ f : L2 d, Hom σ M f →
      IntegrableOn (fun x => ‖f x‖ ^ s) (Metric.ball (0 : Rd) (R + 1)) →
      ∀ x ∈ Metric.ball (0 : Rd) R, ‖rhs p δ β γ r s f (toL2 (rx n x))‖ ≤
        A * (1 + ∫ y in Metric.ball (0 : Rd) (R + 1), ‖f y‖ ^ s) := by
  obtain ⟨c, hc0, hc⟩ := rn_bdd (d := d) n
  obtain ⟨A, hA⟩ : ∃ A, A = (∫ x : Rd, ‖r0 n x‖) * ((lowc d (2 * p) σ + M) / 2) +
    (M + ∫ ξ : Rd, (freq ξ ^ (2 * p)) ^ 2 * ‖fS (r0 n) ξ‖ ^ 2) / 2 := ⟨_, rfl⟩
  obtain ⟨V', hV'⟩ : ∃ V', V' = volume.real (Metric.ball (0 : Rd) (R + 1)) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V' := hV' ▸ ENNReal.toReal_nonneg
  refine ⟨|A| + c * ((|γ| + 1) * (V' + 1)), by positivity, fun δ β hδ hδ1 hβ f h1 h2 x hx => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∫ y in Metric.ball (0 : Rd) (R + 1), ‖f y‖ ^ s := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [← hN, rhs_rx, norm_mul, norm_neg, Complex.norm_I, one_mul]
  obtain ⟨i0, b0⟩ := form_hom0 hσ0 hσ h1 (r0 n)
  have b1 : ‖(δ : ℂ) * form p f (toL2 (rx n x))‖ ≤ |A| := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ]
    have b2 := (norm_form_rx_le n f x i0).trans b0
    rw [← hA] at b2
    exact ((mul_le_of_le_one_left (norm_nonneg _) hδ1).trans b2).trans (le_abs_self A)
  obtain ⟨j1, j2⟩ := Fnl_intOn (β := β) (γ := γ) hr hrs h2
  rw [← hV', ← hN] at j2
  have b3 : ‖mo n (fun y => Fnl β γ r s (f y)) x‖ ≤ c * ((|γ| + 1) * ((V' + 1) * (1 + N))) := by
    refine (norm_mo_ball n j1 hc0 hc hx).trans (mul_le_mul_of_nonneg_left (j2.trans ?_) hc0)
    have a0 := abs_nonneg γ
    have a1 := abs_nonneg β
    exact mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
  refine (norm_add_le _ _).trans ?_
  nlinarith [mul_nonneg (abs_nonneg A) hN0]

/-- Removing the mollification in `∫ W(t,x,f)`. -/
theorem W_lim {W : ℝ × Rd × ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W) (t : ℝ) (f : L2 d) :
    Tendsto (fun n => ∫ x, W (t, x, mo n f x)) atTop (𝓝 (∫ x, W (t, x, f x))) := by
  obtain ⟨R, hR0, hR⟩ := W_radius hWc
  obtain ⟨K', hK'⟩ := hW.continuous.bounded_above_of_compact_support hWc
  have hone : Integrable ((Metric.ball (0 : Rd) R).indicator fun _ => K') :=
    locInt_indicator (integrableOn_const measure_ball_lt_top.ne)
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hone
    (fun n => Eventually.of_forall fun x => ?_) ?_
  · exact (hW.continuous.comp (continuous_const.prodMk (continuous_id.prodMk
      (mo_smooth n (locInt_L2 f)).continuous))).aestronglyMeasurable
  · by_cases hx : x ∈ Metric.ball (0 : Rd) R
    · rw [indicator_of_mem hx]; exact hK' _
    · rw [(hR (t, x, mo n f x) (by rw [mem_ball_zero_iff] at hx; exact not_lt.1 hx)).1, norm_zero,
        indicator_of_notMem hx]
  · filter_upwards [mo_tendsto (locInt_L2 f)] with x hx
    have h1 : Continuous fun z : ℂ => W (t, x, z) := hW.continuous.comp (by fun_prop)
    exact (h1.tendsto _).comp hx

/-- The integrated identity for the mollified solution. -/
theorem mollified_identity [NeZero d] {W : ℝ × Rd × ℂ → ℝ} (hW : ContDiff ℝ ∞ W)
    (hWc : HasCompactSupport W) {p : ℕ} {σ M : ℝ} (hσ0 : 0 ≤ σ) (hσ : 2 * σ < d)
    {γ r s δ β T : ℝ} (hr : 1 < r) (hrs : r < s) {u₀ : L2 d} {u : ℝ → L2 d} (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hβ : |β| ≤ 1) (hu : DistSol p δ β γ r s T u₀ u)
    (hHom : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Hom σ M (u t)) (n : ℕ) :
    ∃ J : ℝ → ℝ, IntegrableOn J (Icc 0 T) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), J t = Jn W p δ β γ r s t (u t) n) ∧
      ∀ᵐ t ∂(volume.restrict (Icc 0 T)), (∫ x, W (t, x, mo n (u t) x)) - ∫ x, W (0, x, mo n u₀ x) =
        ∫ τ in Ioc 0 t, J τ := by
  obtain ⟨R, hR0, hR⟩ := W_radius hWc
  have hlocall := hu.loc_all
  have hmem : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  have hvc : ∀ τ, Continuous fun x => mo n (u τ) x := fun τ => (mo_smooth n (locInt_L2 (u τ))).continuous
  have hgc : ∀ᵐ τ ∂(volume.restrict (Icc 0 T)),
      Continuous fun x => rhs p δ β γ r s (u τ) (toL2 (rx n x)) := by
    filter_upwards [hHom, hlocall] with τ h1 h2
    exact continuous_rhs_rx hσ0 hσ hr hrs n h1 h2
  have hgi : ∀ x, IntegrableOn (fun τ => rhs p δ β γ r s (u τ) (toL2 (rx n x))) (Icc 0 T) := fun x =>
    hu.int (rx n x) (rx_cs n x)
  have hweak : ∀ x, ∀ᵐ t ∂(volume.restrict (Icc 0 T)), mo n (u t) x =
      mo n u₀ x + ∫ τ in (0 : ℝ)..t, rhs p δ β γ r s (u τ) (toL2 (rx n x)) := by
    intro x
    filter_upwards [hu.weak (rx n x) (rx_cs n x)] with t ht
    rw [inner_rx, inner_rx] at ht
    rw [← ht]; ring
  have hvm : ∀ x, AEStronglyMeasurable (fun t => mo n (u t) x) (volume.restrict (Icc 0 T)) := by
    intro x
    have h0 : ContinuousOn (fun t => mo n u₀ x +
        ∫ τ in (0 : ℝ)..t, rhs p δ β γ r s (u τ) (toL2 (rx n x))) (Icc 0 T) :=
      continuousOn_const.add (by
        have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
          (f := fun τ => rhs p δ β γ r s (u τ) (toL2 (rx n x))) (by rw [uIcc_of_le hT]; exact hgi x)
        rwa [uIcc_of_le hT] at this)
    refine (h0.aestronglyMeasurable measurableSet_Icc).congr ?_
    filter_upwards [hweak x] with t ht using ht.symm
  obtain ⟨G, hG1, -, hG3⟩ := joint_meas hgc (fun x => (hgi x).aestronglyMeasurable)
  obtain ⟨V, hV1, -, hV3⟩ := joint_meas (Eventually.of_forall hvc) hvm
  obtain ⟨g₀, hg1, hg2⟩ := hu.loc (R + 1)
  obtain ⟨A, hA0, hA⟩ := norm_rhs_rx_le (M := M) hσ0 hσ (γ := γ) hr hrs n R
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hB : IntegrableOn (fun τ => A * (1 + g₀ τ)) (Icc 0 T) :=
    ((integrable_const 1).add hg1).const_mul A
  have hGB : ∀ᵐ τ ∂(volume.restrict (Icc 0 T)), ∀ x ∈ Metric.ball (0 : Rd) R, ‖G τ x‖ ≤ A * (1 + g₀ τ) := by
    filter_upwards [hHom, hg2, hG3] with τ a1 a2 a3 x hx
    rw [a3]
    exact (hA δ β hδ hδ1 hβ (u τ) a1 a2.1 x hx).trans
      (mul_le_mul_of_nonneg_left (by linarith [a2.2]) hA0)
  have hGe : ∀ x, ∀ᵐ τ ∂(volume.restrict (Icc 0 T)), rhs p δ β γ r s (u τ) (toL2 (rx n x)) = G τ x := by
    intro x
    filter_upwards [hG3] with τ a3
    rw [a3]
  have hGi : ∀ x, IntegrableOn (fun τ => G τ x) (Icc 0 T) := fun x => (hgi x).congr (hGe x)
  have hid : ∀ x, ∀ᵐ t ∂(volume.restrict (Icc 0 T)), V t x = mo n u₀ x + ∫ τ in (0 : ℝ)..t, G τ x := by
    intro x
    filter_upwards [hweak x, hV3, hmem] with t a1 a2 a3
    rw [a2]
    change mo n (u t) x = _
    rw [a1, intervalIntegral.integral_of_le a3.1, intervalIntegral.integral_of_le a3.1]
    congr 1
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have h4 := (ae_restrict_iff' measurableSet_Icc).1 (hGe x)
    filter_upwards [h4] with τ hs hs'
    exact hs ⟨hs'.1.le, hs'.2.trans a3.2⟩
  obtain ⟨j1, j2⟩ := integrated hW hWc hG1 hV1 (mo_smooth n (locInt_L2 u₀)).continuous hR hB hGB hGi hid
  refine ⟨_, j1, ?_, ?_⟩
  · filter_upwards [hG3, hV3] with t a1 a2
    rw [Jn, a1, a2]
  · filter_upwards [j2, hV3] with t a1 a2
    rw [← a1, a2]

set_option maxHeartbeats 1000000 in
/-- **The renormalized identity.** -/
theorem renormalized [NeZero d] {W : ℝ × Rd × ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W)
    {p : ℕ} {σ M : ℝ} (hM : 0 ≤ M) (hp : 2 * (p : ℝ) - 1 ≤ σ) (h1σ : 1 ≤ σ) (hσ : 2 * σ < d)
    {γ r s : ℝ} (hr : 1 < r) (hrs : r < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ β T : ℝ) (u₀ : L2 d) (u : ℝ → L2 d), 0 ≤ T → 0 ≤ δ → δ ≤ 1 → |β| ≤ 1 →
      (∀ t ∈ Icc 0 T, ∀ x z, fderiv ℝ W (t, x, z) (1, 0, -I * Fnl 0 γ r s z) = 0) →
      DistSol p δ β γ r s T u₀ u → (∀ᵐ t ∂(volume.restrict (Icc 0 T)), Hom σ M (u t)) →
      ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        |(∫ x, W (t, x, u t x)) - ∫ x, W (0, x, u₀ x)| ≤ C * (δ + |β|) * T := by
  obtain ⟨C, R₁, C', hC0, hC0', hJ⟩ := Jn_bound hW hWc hM hp h1σ hσ (γ := γ) hr hrs
  refine ⟨C, hC0, fun δ β T u₀ u hT hδ hδ1 hβ hODE hu hHom => ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hlocall := hu.loc_all
  have hmem : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  choose J hJ1 hJ2 hJ3 using fun n =>
    mollified_identity hW hWc (by linarith : 0 ≤ σ) hσ hr hrs hT hδ hδ1 hβ hu hHom n
  obtain ⟨g₁, hg1, hg2⟩ := hu.loc R₁
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = C * (δ + |β|) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hpt : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), (∀ n, |J n t| ≤ C' * (1 + g₁ t)) ∧
      Tendsto (fun n => max (|J n t| - κ) 0) atTop (𝓝 0) := by
    filter_upwards [hHom, hlocall, hmem, hg2, ae_all_iff.2 hJ2] with t a1 a2 a3 a4 a5
    obtain ⟨b1, b2⟩ := hJ δ β t hδ hδ1 hβ (hODE t a3) (u t) a1 a2
    rw [hκ]
    simp only [a5]
    exact ⟨fun n => (b1 n).trans (mul_le_mul_of_nonneg_left (by linarith [a4.2]) hC0'), b2⟩
  have hE : Tendsto (fun n => ∫ t in Icc 0 T, max (|J n t| - κ) 0) atTop (𝓝 0) := by
    have h1 : IntegrableOn (fun s => C' * (1 + g₁ s)) (Icc 0 T) :=
      ((integrable_const 1).add hg1).const_mul C'
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc 0 T))
      (F := fun n t => max (|J n t| - κ) 0) (f := fun _ => (0 : ℝ)) (fun s => C' * (1 + g₁ s))
      (fun n => ((hJ1 n).aestronglyMeasurable.norm.sub aestronglyMeasurable_const).sup
        aestronglyMeasurable_const) h1 (fun n => by
        filter_upwards [hpt] with t ht
        have a1 := ht.1 n
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) ((abs_nonneg _).trans a1)) (by
        filter_upwards [hpt] with t ht using ht.2)
    simpa using this
  have hn : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      |(∫ x, W (t, x, mo n (u t) x)) - ∫ x, W (0, x, mo n u₀ x)| ≤
        κ * T + ∫ t in Icc 0 T, max (|J n t| - κ) 0 := by
    intro n
    filter_upwards [hJ3 n, hmem] with t a1 a2
    have hsub : Ioc 0 t ⊆ Icc 0 T := fun s hs => ⟨hs.1.le, hs.2.trans a2.2⟩
    have i1 : IntegrableOn (fun t => max (|J n t| - κ) 0) (Icc 0 T) :=
      ((hJ1 n).abs.sub (integrable_const κ)).pos_part
    have hfin' : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := ⟨by simp⟩
    rw [a1, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrable_const κ).add (i1.mono_set hsub))
      (Eventually.of_forall fun s => ?_)).trans ?_
    · simp only [Pi.add_apply]
      have := le_max_left (|J n s| - κ) 0
      rw [Real.norm_eq_abs]; linarith
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const κ) (i1.mono_set hsub), setIntegral_const, smul_eq_mul]
      refine add_le_add ?_ (setIntegral_mono_set i1 (Eventually.of_forall fun s => le_max_right _ _)
        hsub.eventuallyLE)
      rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal a2.1, mul_comm]
      exact mul_le_mul_of_nonneg_left a2.2 hκ0
  filter_upwards [ae_all_iff.2 hn] with t ht
  have h1 := ((W_lim hW hWc t (u t)).sub (W_lim hW hWc 0 u₀)).abs
  have h2 : Tendsto (fun n => κ * T + ∫ t in Icc 0 T, max (|J n t| - κ) 0) atTop (𝓝 (κ * T)) := by
    simpa using hE.const_add (κ * T)
  rw [← hκ]
  exact le_of_tendsto_of_tendsto' h1 h2 ht

end ReyesMath.GC03
