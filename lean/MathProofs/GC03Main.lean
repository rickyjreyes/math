import MathProofs.GC03Ident

/-!
# The renormalized identity in time
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The chain rule for `W(t,x,·)` at a fixed `x`. -/
theorem chain_slice {W : ℝ × Rd × ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W) (x : Rd)
    {g : ℝ → ℂ} {T : ℝ} (hg : IntegrableOn g (Icc 0 T)) (y₀ : ℂ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    W (t, x, y₀ + ∫ τ in (0 : ℝ)..t, g τ) - W (0, x, y₀) =
      ∫ s in (0 : ℝ)..t, fderiv ℝ W (s, x, y₀ + ∫ τ in (0 : ℝ)..s, g τ) (1, 0, g s) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℂ → ℝ, w = fun P => W (P.1, x, P.2) := ⟨_, rfl⟩
  have hi : ContDiff ℝ ∞ fun P : ℝ × ℂ => ((P.1, x, P.2) : ℝ × Rd × ℂ) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have h1 : ContDiff ℝ ∞ w := hw ▸ hW.comp hi
  have h2 : HasCompactSupport w := by
    have hcl : IsClosedEmbedding fun P : ℝ × ℂ => ((P.1, x, P.2) : ℝ × Rd × ℂ) := by
      refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hi.continuous ?_ ?_
      · intro P Q h
        simp only [Prod.mk.injEq, true_and] at h
        exact Prod.ext h.1 h.2
      · intro S hS
        have e : (fun P : ℝ × ℂ => ((P.1, x, P.2) : ℝ × Rd × ℂ)) '' S =
            {Q : ℝ × Rd × ℂ | Q.2.1 = x} ∩ (fun Q : ℝ × Rd × ℂ => (Q.1, Q.2.2)) ⁻¹' S := by
          ext ⟨a, b, c⟩
          simp only [mem_image, Prod.mk.injEq, mem_inter_iff, mem_setOf_eq, mem_preimage, Prod.exists]
          constructor
          · rintro ⟨a', c', h, rfl, rfl, rfl⟩; exact ⟨rfl, h⟩
          · rintro ⟨rfl, h⟩; exact ⟨a, c, h, rfl, rfl, rfl⟩
        rw [e]
        exact (isClosed_eq (by fun_prop) continuous_const).inter (hS.preimage (by fun_prop))
    rw [hw]; exact hWc.comp_isClosedEmbedding hcl
  have h3 : ∀ (P : ℝ × ℂ) (a : ℝ) (b : ℂ), fderiv ℝ w P (a, b) = fderiv ℝ W (P.1, x, P.2) (a, 0, b) := by
    intro P a b
    have k1 : HasFDerivAt (fun P : ℝ × ℂ => ((P.1, x, P.2) : ℝ × Rd × ℂ))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((0 : ℝ × ℂ →L[ℝ] Rd).prod (ContinuousLinearMap.snd ℝ ℝ ℂ))) P :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.prodMk
        ((hasFDerivAt_const x P).prodMk (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt)
    have k2 := ((hW.differentiable (by simp)) (P.1, x, P.2)).hasFDerivAt
    have k3 := (k2.comp P k1).fderiv
    have k4 : (W ∘ fun P : ℝ × ℂ => ((P.1, x, P.2) : ℝ × Rd × ℂ)) = w := by rw [hw]; rfl
    rw [k4] at k3
    rw [k3]; rfl
  have h4 := chain_ac (h1.of_le (by simp)) h2 hg y₀ ht
  simp only [h3] at h4
  rw [hw] at h4
  exact h4

/-- **The integrated identity**, for a jointly measurable curve. -/
theorem integrated {W : ℝ × Rd × ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W) {T : ℝ}
    {G V : ℝ → Rd → ℂ} (hG : StronglyMeasurable (Function.uncurry G))
    (hV : StronglyMeasurable (Function.uncurry V)) {v₀ : Rd → ℂ} (hv₀ : Continuous v₀)
    {R : ℝ} (hR : ∀ P : ℝ × Rd × ℂ, R ≤ ‖P.2.1‖ → W P = 0 ∧ fderiv ℝ W P = 0)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 T))
    (hGB : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), ∀ x ∈ Metric.ball (0 : Rd) R, ‖G s x‖ ≤ B s)
    (hGi : ∀ x, IntegrableOn (fun s => G s x) (Icc 0 T))
    (hid : ∀ x, ∀ᵐ t ∂(volume.restrict (Icc 0 T)), V t x = v₀ x + ∫ s in (0 : ℝ)..t, G s x) :
    IntegrableOn (fun s => ∫ x, fderiv ℝ W (s, x, V s x) (1, 0, G s x)) (Icc 0 T) ∧
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), (∫ x, W (t, x, V t x)) - ∫ x, W (0, x, v₀ x) =
      ∫ s in Ioc 0 t, ∫ x, fderiv ℝ W (s, x, V s x) (1, 0, G s x) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ, μ = volume.restrict (Icc 0 T) := ⟨_, rfl⟩
  have hμf : IsFiniteMeasure μ := by rw [hμ]; exact ⟨by simp⟩
  have hmem : ∀ᵐ t ∂μ, t ∈ Icc 0 T := by rw [hμ]; exact ae_restrict_mem measurableSet_Icc
  have hDc : Continuous (fderiv ℝ W) := hW.continuous_fderiv (by simp)
  obtain ⟨K, hK0, -, hK2, -, -⟩ := W_const hW hWc 2 one_lt_two
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → Rd → ℝ, Φ = fun s x => fderiv ℝ W (s, x, V s x) (1, 0, G s x) := ⟨_, rfl⟩
  have hΦ' : ∀ s x, fderiv ℝ W (s, x, V s x) (1, 0, G s x) = Φ s x := fun s x => by rw [hΦ]
  simp only [hΦ']
  have hPm : Measurable fun z : ℝ × Rd => ((z.1, z.2, V z.1 z.2) : ℝ × Rd × ℂ) :=
    measurable_fst.prodMk (measurable_snd.prodMk hV.measurable)
  have hΦm : StronglyMeasurable (Function.uncurry Φ) := by
    rw [hΦ]
    have h2 : StronglyMeasurable fun z : ℝ × Rd => fderiv ℝ W (z.1, z.2, V z.1 z.2) :=
      hDc.comp_stronglyMeasurable hPm.stronglyMeasurable
    have h3 : StronglyMeasurable fun z : ℝ × Rd => (((1 : ℝ), (0 : Rd), G z.1 z.2) : ℝ × Rd × ℂ) :=
      stronglyMeasurable_const.prodMk (stronglyMeasurable_const.prodMk hG)
    exact isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable (h2.prodMk h3)
  have hbd : ∀ᵐ s ∂μ, ∀ x, ‖Φ s x‖ ≤
      (Metric.ball (0 : Rd) R).indicator (fun _ => (1 : ℝ)) x * (K * (1 + B s)) := by
    rw [← hμ] at hGB
    filter_upwards [hGB] with s hs x
    rw [hΦ]; simp only
    by_cases hx : x ∈ Metric.ball (0 : Rd) R
    · rw [indicator_of_mem hx, one_mul]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hK2 _) ?_ (norm_nonneg _) hK0)
      rw [Prod.norm_def, Prod.norm_def]
      simp only [norm_one, norm_zero]
      have b1 := hs x hx
      have b2 := norm_nonneg (G s x)
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    · rw [(hR (s, x, V s x) (by rw [mem_ball_zero_iff] at hx; exact not_lt.1 hx)).2,
        indicator_of_notMem hx, zero_mul, ContinuousLinearMap.zero_apply, norm_zero]
  have hone : Integrable ((Metric.ball (0 : Rd) R).indicator fun _ => (1 : ℝ)) :=
    locInt_indicator (integrableOn_const measure_ball_lt_top.ne)
  have hΦi : Integrable (Function.uncurry Φ) (μ.prod volume) := by
    have hB' : Integrable (fun s => K * (1 + B s)) μ := by
      rw [hμ] at hμf ⊢; exact ((integrable_const 1).add hB).const_mul K
    refine (hB'.mul_prod hone).mono' hΦm.aestronglyMeasurable ?_
    have h2 : ∀ᵐ z ∂(μ.prod (volume : Measure Rd)), ∀ x, ‖Φ z.1 x‖ ≤
        (Metric.ball (0 : Rd) R).indicator (fun _ => (1 : ℝ)) x * (K * (1 + B z.1)) :=
      Measure.quasiMeasurePreserving_fst.ae hbd
    filter_upwards [h2] with z hz
    rw [mul_comm]; exact hz z.2
  have hfub : Integrable (fun s => ∫ x, Φ s x) μ := hΦi.integral_prod_left
  refine ⟨by rw [IntegrableOn, ← hμ]; exact hfub, ?_⟩
  rw [← hμ] at hid ⊢
  -- the identity at fixed `x`
  have hx1 : ∀ x, ∀ᵐ t ∂μ, W (t, x, V t x) - W (0, x, v₀ x) =
      ∫ s, (Ioc 0 t).indicator (fun s => Φ s x) s ∂μ := by
    intro x
    filter_upwards [hmem, hid x] with t ht h1
    have h3 := chain_slice hW hWc x (hGi x) (v₀ x) ht
    rw [h1, h3, intervalIntegral.integral_of_le ht.1]
    have e1 : ∫ s, (Ioc 0 t).indicator (fun s => Φ s x) s ∂μ = ∫ s in Ioc 0 t, Φ s x := by
      rw [hμ, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
      congr 2
      exact inter_eq_left.2 fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [e1]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have h4 := hid x
    rw [hμ, ae_restrict_iff' measurableSet_Icc] at h4
    filter_upwards [h4] with s hs hs'
    rw [← hs ⟨hs'.1.le, hs'.2.trans ht.2⟩, hΦ]
  -- joint measurability
  have hQ : StronglyMeasurable fun q : (ℝ × Rd) × ℝ =>
      (Ioc 0 q.1.1).indicator (fun s => Φ s q.1.2) q.2 := by
    have h1 : MeasurableSet {q : (ℝ × Rd) × ℝ | q.2 ∈ Ioc 0 q.1.1} := by
      have a1 : MeasurableSet {q : (ℝ × Rd) × ℝ | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
      have a2 : MeasurableSet {q : (ℝ × Rd) × ℝ | q.2 ≤ q.1.1} :=
        measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)
      exact a1.inter a2
    have h2 : StronglyMeasurable fun q : (ℝ × Rd) × ℝ => Φ q.2 q.1.2 :=
      hΦm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact h2.indicator h1
  have hS : MeasurableSet {z : Rd × ℝ | W (z.2, z.1, V z.2 z.1) - W (0, z.1, v₀ z.1) =
      ∫ s, (Ioc 0 z.2).indicator (fun s => Φ s z.1) s ∂μ} := by
    have h1 : StronglyMeasurable fun z : ℝ × Rd => ∫ s, (Ioc 0 z.1).indicator (fun s => Φ s z.2) s ∂μ :=
      hQ.integral_prod_right'
    refine measurableSet_eq_fun ?_ (h1.measurable.comp measurable_swap)
    exact ((hW.continuous.measurable.comp hPm).comp measurable_swap).sub
      ((hW.continuous.comp (continuous_const.prodMk (continuous_id.prodMk hv₀))).measurable.comp measurable_fst)
  have hx2 := (Measure.ae_ae_comm (μ := (volume : Measure Rd)) (ν := μ)
    (p := fun x t => W (t, x, V t x) - W (0, x, v₀ x) = ∫ s, (Ioc 0 t).indicator (fun s => Φ s x) s ∂μ) hS).1
    (Eventually.of_forall hx1)
  obtain ⟨K', hK'⟩ := hW.continuous.bounded_above_of_compact_support hWc
  have hWi : ∀ (t : ℝ) {v : Rd → ℂ}, AEStronglyMeasurable v volume → Integrable fun x => W (t, x, v x) := by
    intro t v hv
    refine (hone.const_mul K').mono' (hW.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk (aestronglyMeasurable_id.prodMk hv)))
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : Rd) R
    · rw [indicator_of_mem hx, mul_one]; exact hK' _
    · rw [(hR (t, x, v x) (by rw [mem_ball_zero_iff] at hx; exact not_lt.1 hx)).1, norm_zero,
        indicator_of_notMem hx, mul_zero]
  filter_upwards [hx2, hmem] with t h1 ht
  have hVt : AEStronglyMeasurable (V t) volume :=
    (hV.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [← integral_sub (hWi t hVt) (hWi 0 hv₀.aestronglyMeasurable), integral_congr_ae h1]
  have hswap : Integrable (fun z : Rd × ℝ => (Ioc 0 t).indicator (fun s => Φ s z.1) z.2)
      ((volume : Measure Rd).prod μ) := by
    have h2 := hΦi.swap
    have h3 := h2.indicator (s := {z : Rd × ℝ | z.2 ∈ Ioc 0 t}) (measurable_snd measurableSet_Ioc)
    exact h3
  rw [integral_integral_swap hswap]
  have e2 : ∀ s, ∫ x, (Ioc 0 t).indicator (fun s => Φ s x) s = (Ioc 0 t).indicator (fun s => ∫ x, Φ s x) s := by
    intro s
    by_cases hs : s ∈ Ioc 0 t
    · simp only [indicator_of_mem hs]
    · simp only [indicator_of_notMem hs, integral_zero]
  simp only [e2]
  rw [hμ, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
  congr 2
  exact inter_eq_left.2 fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩

end ReyesMath.GC03
