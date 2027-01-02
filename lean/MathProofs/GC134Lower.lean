import MathProofs.GC134Uniform
import MathProofs.GC16TubeTransform

/-!
# GC134: an interface costs at least its projected length

For a Schwartz function whose local `H²` size is at most `Λ`, the set `S = {|φ|² ≥ 3/8}` satisfies
`|π₁S| ≤ C(Λ) ∫ pot φ` and `|π₂S| ≤ C(Λ) ∫ pot φ`, because every line that meets `S` crosses the level `3/8`.  As
`|S| ≤ |π₁S| |π₂S|`, the mass is at most `C(Λ) ((∫ pot φ)² + ∫ pot φ)`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC134
open Sobolev Sobolev.H2 StrictBinding GC47 GC18 GC37

local notation "R2" => EuclideanSpace ℝ (Fin 2)

theorem translate_ofSchwartz (φ : SchwartzMap R2 ℂ) (y : R2) :
    translate y (ofSchwartz φ) = ofSchwartz (transS y φ) := ext_of_val (toL2_transS y φ).symm

theorem mulH_ofSchwartz (g : TestFun 2) (ψ : SchwartzMap R2 ℂ) : g.mulH (ofSchwartz ψ) = ofSchwartz (g.mulS ψ) :=
  ext_of_val (TestFun.toL2_mulS g ψ).symm

theorem toL2_cut (φ : SchwartzMap R2 ℂ) (y : R2) :
    ‖toL2 (lapS ((chi 0).mulS (transS y φ)))‖ ^ 2 + ‖toL2 ((chi 0).mulS (transS y φ))‖ ^ 2 =
      D ((chi 0).mulH (translate y (ofSchwartz φ))) + M ((chi 0).mulH (translate y (ofSchwartz φ))) := by
  rw [translate_ofSchwartz, mulH_ofSchwartz]; rfl

/-- Uniform sup and Hölder bounds from a uniform local `H²` bound. -/
theorem schwartz_local : ∃ C : ℝ, 1 ≤ C ∧ ∀ (φ : SchwartzMap R2 ℂ) (Λ : ℝ), (∀ y, F 6 (translate y (ofSchwartz φ)) ≤ Λ) →
    (∀ x, ‖φ x‖ ^ 2 ≤ C * Λ) ∧ ∀ x z, ‖z - x‖ ≤ 1 → ‖φ z - φ x‖ ^ 2 ≤ C * Λ * ‖z - x‖ := by
  obtain ⟨C, hC, h⟩ := hess_cut
  have hH := CH_nonneg
  refine ⟨1 + C + CH * C, by nlinarith [mul_nonneg hH hC.le], fun φ Λ hΛ => ?_⟩
  have hΛ0 : 0 ≤ Λ := (F_nonneg _ _).trans (hΛ 0)
  have key : ∀ x, ‖toL2 (lapS ((chi 0).mulS (transS x φ)))‖ ^ 2 + ‖toL2 ((chi 0).mulS (transS x φ))‖ ^ 2 ≤ C * Λ := fun x => by
    rw [toL2_cut]
    exact (h _).trans (mul_le_mul_of_nonneg_left (hΛ x) hC.le)
  have hv : ∀ x w : R2, ‖w‖ ≤ 1 → (chi 0).mulS (transS x φ) w = φ (w + x) := fun x w hw => by
    rw [TestFun.mulS_apply, transS_apply, chi_eq_one (by simpa using hw)]; simp
  constructor
  · intro x
    have h1 := sup_bound_schwartz ((chi 0).mulS (transS x φ)) one_pos 0
    rw [hv x 0 (by simp), zero_add] at h1
    have h2 := key x
    have h3 : ‖φ x‖ ^ 2 ≤ C * Λ := by
      refine h1.trans ?_
      rw [Real.sqrt_one, div_le_iff₀ (by norm_num)]
      have : 0 ≤ C * Λ := by positivity
      linarith
    have : 0 ≤ (1 + CH * C) * Λ := by positivity
    linarith
  · intro x z hz
    have h1 := holder_schwartz ((chi 0).mulS (transS x φ)) (z - x) 0
    rw [hv x _ hz, hv x 0 (by simp), zero_add, sub_add_cancel, sub_zero] at h1
    refine h1.trans ?_
    calc CH * ‖z - x‖ * _ ≤ CH * ‖z - x‖ * (C * Λ) := by gcongr; exact key x
      _ = CH * C * Λ * ‖z - x‖ := by ring
      _ ≤ _ := by gcongr; linarith

/-- Within distance `ρ` of a point at the level `3/8` the potential is at least `1/192`. -/
theorem near_cost {g : ℝ → ℂ} {L ρ c : ℝ} (hcv : ‖g c‖ ^ 2 = 3 / 8) (hL : ∀ t, ‖g t‖ ^ 2 ≤ L) (hρ1 : ρ ≤ 1)
    (hH : ∀ s t, |s - t| ≤ 1 → ‖g s - g t‖ ^ 2 ≤ L * |s - t|) (hρL : 1024 * L ^ 2 * ρ ≤ 1) {t : ℝ} (h1 : |t - c| ≤ ρ) :
    1 / 192 ≤ pot (g t) := by
  have hL0 : 0 ≤ L := (sq_nonneg _).trans (hL 0)
  have h2 := hH t c (h1.trans hρ1)
  have h3 : ‖g t - g c‖ ^ 2 ≤ L * ρ := h2.trans (by gcongr)
  have h4 : |‖g t‖ ^ 2 - ‖g c‖ ^ 2| ≤ 1 / 16 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have e : ‖g t‖ ^ 2 - ‖g c‖ ^ 2 = (‖g t‖ - ‖g c‖) * (‖g t‖ + ‖g c‖) := by ring
    have h5 : (‖g t‖ - ‖g c‖) ^ 2 ≤ L * ρ := by
      refine le_trans ?_ h3
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
    have h6 : (‖g t‖ + ‖g c‖) ^ 2 ≤ 4 * L := by nlinarith [sq_nonneg (‖g t‖ - ‖g c‖), hL t, hL c]
    rw [e, mul_pow]
    calc (‖g t‖ - ‖g c‖) ^ 2 * (‖g t‖ + ‖g c‖) ^ 2 ≤ (L * ρ) * (4 * L) := by gcongr; exact (sq_nonneg _).trans h5
      _ ≤ (1 / 16) ^ 2 := by nlinarith
  rw [hcv] at h4
  obtain ⟨h5, h6⟩ := abs_le.1 h4
  obtain ⟨s, hs⟩ : ∃ s, s = ‖g t‖ ^ 2 := ⟨_, rfl⟩
  unfold pot
  rw [← hs] at h5 h6 ⊢
  have h7 : (5 / 16 : ℝ) ^ 2 ≤ (s - 3 / 4) ^ 2 := by nlinarith
  have h8 : (5 / 16 : ℝ) * (5 / 16) ^ 2 ≤ s * (s - 3 / 4) ^ 2 :=
    mul_le_mul (by linarith) h7 (by positivity) (by linarith)
  linarith

/-- On a line that meets `{|φ|² ≥ 3/8}` the potential has integral at least `ρ/96`. -/
theorem line_cost {g : ℝ → ℂ} (hg : Continuous g) {b L ρ : ℝ} (hb : 3 / 8 ≤ ‖g b‖ ^ 2) (h0 : Tendsto g atTop (𝓝 0))
    (hL : ∀ t, ‖g t‖ ^ 2 ≤ L) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hH : ∀ s t, |s - t| ≤ 1 → ‖g s - g t‖ ^ 2 ≤ L * |s - t|) (hρL : 1024 * L ^ 2 * ρ ≤ 1)
    (hi : Integrable fun t => pot (g t)) : ρ / 96 ≤ ∫ t, pot (g t) := by
  have hc : Continuous fun t => ‖g t‖ ^ 2 := by fun_prop
  have hlow : ∃ t, ‖g t‖ ^ 2 ≤ 3 / 8 := by
    have h1 : Tendsto (fun t => ‖g t‖ ^ 2) atTop (𝓝 0) := by simpa using (h0.norm).pow 2
    exact ((h1.eventually (ge_mem_nhds (show (0 : ℝ) < 3 / 8 by norm_num))).exists)
  obtain ⟨t₀, ht₀⟩ := hlow
  obtain ⟨c, hcv⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t₀, ht₀⟩ ⟨b, hb⟩
  have hnear : ∀ t ∈ Icc (c - ρ) (c + ρ), 1 / 192 ≤ pot (g t) := fun t ht =>
    near_cost hcv hL hρ1 hH hρL (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  calc ρ / 96 = ∫ t in Icc (c - ρ) (c + ρ), (1 / 192 : ℝ) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
    _ ≤ ∫ t in Icc (c - ρ) (c + ρ), pot (g t) :=
        setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) hi.integrableOn measurableSet_Icc hnear
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun _ => pot_nonneg _)

/-- A segment of length at least `2ρ` that contains a point of `{|φ|² ≥ 3/8}` and a point outside of it costs at least
`ρ/192`. -/
theorem seg_cost {g : ℝ → ℂ} (hg : Continuous g) {p q b t₀ L ρ : ℝ} (hpq : p + 2 * ρ ≤ q) (hb : b ∈ Icc p q)
    (ht₀ : t₀ ∈ Icc p q) (hbS : 3 / 8 ≤ ‖g b‖ ^ 2) (htS : ‖g t₀‖ ^ 2 < 3 / 8) (hL : ∀ t, ‖g t‖ ^ 2 ≤ L) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hH : ∀ s t, |s - t| ≤ 1 → ‖g s - g t‖ ^ 2 ≤ L * |s - t|) (hρL : 1024 * L ^ 2 * ρ ≤ 1) :
    ρ / 192 ≤ ∫ t in Icc p q, pot (g t) := by
  have hc : Continuous fun t => ‖g t‖ ^ 2 := by fun_prop
  obtain ⟨c, hcI, hcv⟩ := isPreconnected_Icc.intermediate_value ht₀ hb hc.continuousOn ⟨htS.le, hbS⟩
  have hi : IntegrableOn (fun t => pot (g t)) (Icc p q) := (continuous_pot.comp hg).integrableOn_Icc
  obtain ⟨d, hd1, hd2, hd3⟩ : ∃ d, Icc d (d + ρ) ⊆ Icc p q ∧ d ≤ c ∧ c ≤ d + ρ := by
    rcases le_total (c + ρ) q with h | h
    · exact ⟨c, Icc_subset_Icc hcI.1 h, le_rfl, by linarith⟩
    · exact ⟨c - ρ, Icc_subset_Icc (by linarith) (by linarith [hcI.2]), by linarith, by linarith⟩
  calc ρ / 192 = ∫ t in Icc d (d + ρ), (1 / 192 : ℝ) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
    _ ≤ ∫ t in Icc d (d + ρ), pot (g t) :=
        setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) (hi.mono_set hd1) measurableSet_Icc fun t ht =>
          near_cost hcv hL hρ1 hH hρL (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun _ => pot_nonneg _) hd1.eventuallyLE

/-- The same for a function on `ℝ × ℝ`: the first projection of `S` has length at most `96/ρ · ∫ pot`. -/
theorem proj_cost {G : ℝ × ℝ → ℂ} (hG : Continuous G) (h0 : Tendsto G (cocompact _) (𝓝 0)) {L ρ : ℝ}
    (hL : ∀ x, ‖G x‖ ^ 2 ≤ L) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hH : ∀ a s t, |s - t| ≤ 1 → ‖G (a, s) - G (a, t)‖ ^ 2 ≤ L * |s - t|) (hρL : 1024 * L ^ 2 * ρ ≤ 1)
    (hi : Integrable fun x => pot (G x)) :
    IsCompact {x | 3 / 8 ≤ ‖G x‖ ^ 2} ∧
      ρ / 96 * volume.real (Prod.fst '' {x | 3 / 8 ≤ ‖G x‖ ^ 2}) ≤ ∫ x, pot (G x) := by
  obtain ⟨S, hS⟩ : ∃ S, S = {x | 3 / 8 ≤ ‖G x‖ ^ 2} := ⟨_, rfl⟩
  have hSc : IsCompact S := by
    have h1 : Tendsto (fun x => ‖G x‖ ^ 2) (cocompact _) (𝓝 0) := by simpa using (h0.norm).pow 2
    have h2 := h1.eventually (gt_mem_nhds (show (0 : ℝ) < 3 / 8 by norm_num))
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 h2
    refine hK.of_isClosed_subset (by rw [hS]; exact isClosed_le continuous_const (by fun_prop)) fun x hx => ?_
    by_contra h
    have h3 : ‖G x‖ ^ 2 < 3 / 8 := hKs h
    rw [hS] at hx
    exact absurd hx (not_le.2 h3)
  rw [← hS]
  refine ⟨hSc, ?_⟩
  have hπ : IsCompact (Prod.fst '' S) := hSc.image continuous_fst
  have hi' := hi
  rw [Measure.volume_eq_prod] at hi'
  rw [Measure.volume_eq_prod, integral_prod _ hi']
  calc ρ / 96 * volume.real (Prod.fst '' S) = ∫ a in Prod.fst '' S, (ρ / 96 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ a in Prod.fst '' S, ∫ t, pot (G (a, t)) := by
        refine setIntegral_mono_on_ae (integrableOn_const hπ.measure_lt_top.ne) hi'.integral_prod_left.integrableOn
          hπ.measurableSet ?_
        filter_upwards [hi'.prod_right_ae] with a ha hmem
        obtain ⟨⟨a', b⟩, hx, rfl⟩ := hmem
        rw [hS] at hx
        have hemb : Topology.IsClosedEmbedding fun t : ℝ => (a', t) :=
          ((Isometry.of_dist_eq fun s t => by simp [Prod.dist_eq])).isClosedEmbedding
        exact line_cost (g := fun t => G (a', t)) (by fun_prop) hx
          ((h0.comp hemb.tendsto_cocompact).mono_left atTop_le_cocompact) (fun t => hL _) hρ hρ1 (fun s t h => hH a' s t h) hρL ha
    _ ≤ _ := setIntegral_le_integral hi'.integral_prod_left
        (Eventually.of_forall fun a => integral_nonneg fun t => pot_nonneg _)

end ReyesMath.GC134
