import MathProofs.GC134Cost

/-!
# GC134: a relative isoperimetric inequality in squares

`cell_cost`: if `S = {|G|² ≥ 3/8}` fills at most a quarter of a closed square `Q`, then
`|S ∩ Q| ≤ (192/ρ · ∫_Q pot G)²`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
noncomputable section
namespace ReyesMath.GC134
open GC18

/-- One direction of the inequality: the projection of `S ∩ Q` exceeds the set of full lines by at most `192/ρ · ∫_Q pot`. -/
theorem cell_proj {G : ℝ × ℝ → ℂ} (hG : Continuous G) {L ρ p p' q q' : ℝ} (hL : ∀ x, ‖G x‖ ^ 2 ≤ L) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hH : ∀ a s t, |s - t| ≤ 1 → ‖G (a, s) - G (a, t)‖ ^ 2 ≤ L * |s - t|) (hρL : 1024 * L ^ 2 * ρ ≤ 1)
    (hq : q + 2 * ρ ≤ q') {A E : Set ℝ} (hA : A = Prod.fst '' ({x | 3 / 8 ≤ ‖G x‖ ^ 2} ∩ Icc p p' ×ˢ Icc q q'))
    (hE : E = {a | a ∈ Icc p p' ∧ ∀ t ∈ Icc q q', 3 / 8 ≤ ‖G (a, t)‖ ^ 2}) :
    IsCompact A ∧ IsCompact E ∧ volume.real A ≤ 192 / ρ * (∫ x in Icc p p' ×ˢ Icc q q', pot (G x)) + volume.real E := by
  have hSc : IsClosed {x | 3 / 8 ≤ ‖G x‖ ^ 2} := isClosed_le continuous_const (by fun_prop)
  have hQ : IsCompact (Icc p p' ×ˢ Icc q q') := isCompact_Icc.prod isCompact_Icc
  have hAc : IsCompact A := by rw [hA]; exact (hQ.inter_left hSc).image continuous_fst
  have hEc : IsCompact E := by
    have h1 : E = Icc p p' ∩ ⋂ t ∈ Icc q q', {a | 3 / 8 ≤ ‖G (a, t)‖ ^ 2} := by
      rw [hE]; ext a; simp
    rw [h1]
    exact isCompact_Icc.inter_right (isClosed_biInter fun t _ => isClosed_le continuous_const (by fun_prop))
  refine ⟨hAc, hEc, ?_⟩
  have hi : IntegrableOn (fun x => pot (G x)) (Icc p p' ×ˢ Icc q q') :=
    (continuous_pot.comp hG).continuousOn.integrableOn_compact hQ
  have hi' := hi
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi'
  have e : ∫ x in Icc p p' ×ˢ Icc q q', pot (G x) = ∫ a in Icc p p', ∫ t in Icc q q', pot (G (a, t)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hi']
  have h1 : ρ / 192 * volume.real (A \ E) ≤ ∫ x in Icc p p' ×ˢ Icc q q', pot (G x) := by
    have hsub : A \ E ⊆ Icc p p' := by
      rintro a ⟨ha, -⟩
      rw [hA] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      exact hx.2.1
    have hm : MeasurableSet (A \ E) := hAc.measurableSet.diff hEc.measurableSet
    calc ρ / 192 * volume.real (A \ E) = ∫ a in A \ E, (ρ / 192 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ a in A \ E, ∫ t in Icc q q', pot (G (a, t)) := by
          refine setIntegral_mono_on (integrableOn_const (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hsub)))
            (IntegrableOn.mono_set (s := A \ E) (t := Icc p p') hi'.integral_prod_left hsub) hm ?_
          rintro a ⟨ha, hna⟩
          have haI := hsub ⟨ha, hna⟩
          rw [hA] at ha
          obtain ⟨⟨a', b⟩, hx, rfl⟩ := ha
          rw [hE] at hna
          have : ∃ t₀ ∈ Icc q q', ‖G (a', t₀)‖ ^ 2 < 3 / 8 := by
            by_contra hcon
            push_neg at hcon
            exact hna ⟨haI, hcon⟩
          obtain ⟨t₀, ht₀, h2⟩ := this
          exact seg_cost (g := fun t => G (a', t)) (by fun_prop) hq hx.2.2 ht₀ hx.1 h2 (fun t => hL _) hρ hρ1 (hH a') hρL
      _ ≤ ∫ a in Icc p p', ∫ t in Icc q q', pot (G (a, t)) :=
          setIntegral_mono_set hi'.integral_prod_left (Eventually.of_forall fun a => integral_nonneg fun t => pot_nonneg _)
            hsub.eventuallyLE
      _ = _ := e.symm
  have h2 : volume.real A ≤ volume.real (A \ E) + volume.real E := by
    have h3 : A ⊆ (A \ E) ∪ E := by rw [diff_union_self]; exact subset_union_left
    exact (measureReal_mono h3 (measure_union_lt_top
      ((measure_mono diff_subset).trans_lt hAc.measure_lt_top) hEc.measure_lt_top).ne).trans (measureReal_union_le _ _)
  have h3 : volume.real (A \ E) ≤ 192 / ρ * ∫ x in Icc p p' ×ˢ Icc q q', pot (G x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith
  linarith

/-- **Relative isoperimetric inequality in a square.** -/
theorem cell_cost {G : ℝ × ℝ → ℂ} (hG : Continuous G) {L ρ p q l : ℝ} (hL : ∀ x, ‖G x‖ ^ 2 ≤ L) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hH1 : ∀ a s t, |s - t| ≤ 1 → ‖G (a, s) - G (a, t)‖ ^ 2 ≤ L * |s - t|)
    (hH2 : ∀ a s t, |s - t| ≤ 1 → ‖G (s, a) - G (t, a)‖ ^ 2 ≤ L * |s - t|) (hρL : 1024 * L ^ 2 * ρ ≤ 1)
    (hl : 2 * ρ ≤ l) (hS : volume.real ({x | 3 / 8 ≤ ‖G x‖ ^ 2} ∩ Icc p (p + l) ×ˢ Icc q (q + l)) ≤ l ^ 2 / 4) :
    volume.real ({x | 3 / 8 ≤ ‖G x‖ ^ 2} ∩ Icc p (p + l) ×ˢ Icc q (q + l)) ≤
      (192 / ρ * ∫ x in Icc p (p + l) ×ˢ Icc q (q + l), pot (G x)) ^ 2 := by
  have hl0 : 0 < l := by linarith
  obtain ⟨B, hB⟩ : ∃ B, B = {x | 3 / 8 ≤ ‖G x‖ ^ 2} ∩ Icc p (p + l) ×ˢ Icc q (q + l) := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A, A = Prod.fst '' ({x | 3 / 8 ≤ ‖G x‖ ^ 2} ∩ Icc p (p + l) ×ˢ Icc q (q + l)) := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ E, E = {a | a ∈ Icc p (p + l) ∧ ∀ t ∈ Icc q (q + l), 3 / 8 ≤ ‖G (a, t)‖ ^ 2} := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A, A = Prod.fst '' ({x : ℝ × ℝ | 3 / 8 ≤ ‖G x.swap‖ ^ 2} ∩ Icc q (q + l) ×ˢ Icc p (p + l)) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E, E = {a | a ∈ Icc q (q + l) ∧ ∀ t ∈ Icc p (p + l), 3 / 8 ≤ ‖G (t, a)‖ ^ 2} := ⟨_, rfl⟩
  obtain ⟨cA₁, cE₁, h1⟩ := cell_proj hG hL hρ hρ1 hH1 hρL (by linarith : q + 2 * ρ ≤ q + l) hA₁ hE₁
  obtain ⟨cA₂, cE₂, h2⟩ := cell_proj (G := fun x => G x.swap) (hG.comp continuous_swap) (fun x => hL _) hρ hρ1
    (fun a s t h => hH2 a s t h) hρL (by linarith : p + 2 * ρ ≤ p + l) hA₂ hE₂
  have hswap : ∫ x in Icc q (q + l) ×ˢ Icc p (p + l), pot (G x.swap) = ∫ x in Icc p (p + l) ×ˢ Icc q (q + l), pot (G x) := by
    have h3 : Icc q (q + l) ×ˢ Icc p (p + l) = Prod.swap ⁻¹' (Icc p (p + l) ×ˢ Icc q (q + l)) := by
      rw [preimage_swap_prod]
    rw [h3]
    exact Measure.measurePreserving_swap.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
      (fun x => pot (G x)) _
  rw [hswap] at h2
  obtain ⟨x, hx⟩ : ∃ x, x = 192 / ρ * ∫ x in Icc p (p + l) ×ˢ Icc q (q + l), pot (G x) := ⟨_, rfl⟩
  rw [← hx] at h1 h2 ⊢
  rw [← hB] at hS ⊢
  have hQ : IsCompact (Icc p (p + l) ×ˢ Icc q (q + l)) := isCompact_Icc.prod isCompact_Icc
  have hBfin : volume B ≠ ⊤ := by
    rw [hB]; exact ne_top_of_le_ne_top hQ.measure_lt_top.ne (measure_mono inter_subset_right)
  have hprod : volume.real B ≤ volume.real A₁ * volume.real A₂ := by
    have k1 : B ⊆ A₁ ×ˢ A₂ := fun y hy => by
      rw [hB] at hy
      exact ⟨by rw [hA₁]; exact ⟨y, hy, rfl⟩, by rw [hA₂]; exact ⟨y.swap, ⟨hy.1, hy.2.2, hy.2.1⟩, rfl⟩⟩
    refine (measureReal_mono k1 (cA₁.prod cA₂).measure_lt_top.ne).trans (le_of_eq ?_)
    rw [Measure.volume_eq_prod, measureReal_prod_prod]
  have hIcc : ∀ c : ℝ, volume.real (Icc c (c + l)) = l := fun c => by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have full₁ : volume.real E₁ * l ≤ l ^ 2 / 4 := by
    have k1 : E₁ ×ˢ Icc q (q + l) ⊆ B := fun y hy => by
      rw [hB]
      have h3 := hy.1
      rw [hE₁] at h3
      exact ⟨h3.2 _ hy.2, h3.1, hy.2⟩
    have k2 := measureReal_mono k1 hBfin
    rw [Measure.volume_eq_prod, measureReal_prod_prod, hIcc, ← Measure.volume_eq_prod] at k2
    linarith
  have full₂ : volume.real E₂ * l ≤ l ^ 2 / 4 := by
    have k1 : Icc p (p + l) ×ˢ E₂ ⊆ B := fun y hy => by
      rw [hB]
      have h3 := hy.2
      rw [hE₂] at h3
      exact ⟨h3.2 _ hy.1, hy.1, h3.1⟩
    have k2 := measureReal_mono k1 hBfin
    rw [Measure.volume_eq_prod, measureReal_prod_prod, hIcc, ← Measure.volume_eq_prod] at k2
    linarith
  have f₁ : volume.real E₁ ≤ l / 4 := by
    have : volume.real E₁ * l ≤ l / 4 * l := by linarith [full₁, sq l]
    exact le_of_mul_le_mul_right this hl0
  have f₂ : volume.real E₂ ≤ l / 4 := by
    have : volume.real E₂ * l ≤ l / 4 * l := by linarith [full₂, sq l]
    exact le_of_mul_le_mul_right this hl0
  rcases E₁.eq_empty_or_nonempty with e1 | ⟨a, ha⟩
  · rcases E₂.eq_empty_or_nonempty with e2 | ⟨a, ha⟩
    · rw [e1, measureReal_empty, add_zero] at h1
      rw [e2, measureReal_empty, add_zero] at h2
      refine hprod.trans ?_
      rw [sq]
      exact mul_le_mul h1 h2 measureReal_nonneg (measureReal_nonneg.trans h1)
    · have k1 : Icc p (p + l) ⊆ A₁ := fun t ht => by
        rw [hE₂] at ha
        rw [hA₁]; exact ⟨(t, a), ⟨ha.2 t ht, ht, ha.1⟩, rfl⟩
      have k2 := measureReal_mono (μ := volume) k1 cA₁.measure_lt_top.ne
      rw [hIcc] at k2
      nlinarith
  · have k1 : Icc q (q + l) ⊆ A₂ := fun t ht => by
      rw [hE₁] at ha
      rw [hA₂]; exact ⟨(t, a), ⟨ha.2 t ht, ht, ha.1⟩, rfl⟩
    have k2 := measureReal_mono (μ := volume) k1 cA₂.measure_lt_top.ne
    rw [hIcc] at k2
    nlinarith

end ReyesMath.GC134
