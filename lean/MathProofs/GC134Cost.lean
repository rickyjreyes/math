import MathProofs.GC134Lower

/-!
# GC134: the excess energy of every minimizer is at least `c √m`

* `schwartz_lower`: `∫|φ|² ≤ C(Λ)((∫ pot φ)² + ∫ pot φ)` for Schwartz functions with local `H²` size at most `Λ`;
* `excess_lower`: `c(k) √(M U) ≤ P U` for every minimizer with `M U ≥ 1`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC134
open Sobolev Sobolev.H2 StrictBinding GC47 GC18 GC37

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- The point with coordinates `(a, b)`. -/
def J (x : ℝ × ℝ) : R2 := GC16Tube.frame 0 x

theorem J_mp : MeasurePreserving J volume volume := GC16Tube.frame_measurePreserving 0

theorem J_emb : MeasurableEmbedding J := (GC16Tube.frame 0).measurableEmbedding

theorem J_apply (x : ℝ × ℝ) : J x = !₂[x.1, x.2] := by
  obtain ⟨t, s⟩ := x
  rw [J, GC16Tube.frame_apply]; simp

theorem continuous_J : Continuous J := by
  have h : J = fun x => !₂[x.1, x.2] := funext J_apply
  rw [h]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

theorem norm_J (x : ℝ × ℝ) : ‖J x‖ ^ 2 = x.1 ^ 2 + x.2 ^ 2 := GC16Tube.norm_frame_sq 0 x.1 x.2

theorem J_sub (x y : ℝ × ℝ) : J x - J y = J (x - y) := by
  rw [J_apply, J_apply, J_apply]
  ext i; fin_cases i <;> simp

theorem tendsto_J : Tendsto J (cocompact _) (cocompact _) := by
  rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun x => ?_) tendsto_norm_cobounded_atTop
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_J, Prod.norm_def]
  rcases max_cases ‖x.1‖ ‖x.2‖ with h | h <;> rw [h.1, Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

theorem schwartz_lower (Λ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ φ : SchwartzMap R2 ℂ, (∀ y, F 6 (translate y (ofSchwartz φ)) ≤ Λ) →
    ∫ x, ‖φ x‖ ^ 2 ≤ C * ((∫ x, pot (φ x)) ^ 2 + ∫ x, pot (φ x)) := by
  obtain ⟨C₀, hC₀, hloc⟩ := schwartz_local
  obtain ⟨L, hLdef⟩ : ∃ L, L = C₀ * |Λ| + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hLdef]; have : 0 ≤ C₀ * |Λ| := by positivity
                         linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = 1 / (1024 * L ^ 2) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρL : 1024 * L ^ 2 * ρ ≤ 1 := by rw [hρdef]; field_simp; exact le_rfl
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef, div_le_one (by positivity)]; nlinarith
  refine ⟨L * (96 / ρ) ^ 2 + 22, by positivity, fun φ hφ => ?_⟩
  obtain ⟨h1, h2⟩ := hloc φ Λ hφ
  have hΛL : C₀ * Λ ≤ L := by
    rw [hLdef]; have := mul_le_mul_of_nonneg_left (le_abs_self Λ) (by linarith : 0 ≤ C₀); linarith
  have hsup : ∀ x, ‖φ x‖ ^ 2 ≤ L := fun x => (h1 x).trans hΛL
  have hhol : ∀ x z, ‖z - x‖ ≤ 1 → ‖φ z - φ x‖ ^ 2 ≤ L * ‖z - x‖ := fun x z h =>
    (h2 x z h).trans (mul_le_mul_of_nonneg_right hΛL (norm_nonneg _))
  have hi2 : Integrable fun x => ‖φ x‖ ^ 2 := integrable_normSq φ
  have hip : Integrable fun x => pot (φ x) := integrable_pot φ.continuous.aestronglyMeasurable (K := √L)
    (Eventually.of_forall fun x => Real.le_sqrt_of_sq_le (hsup x)) hi2
  obtain ⟨p, hp⟩ : ∃ p, p = ∫ x, pot (φ x) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact integral_nonneg fun _ => pot_nonneg _
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℂ, G = fun x => φ (J x) := ⟨_, rfl⟩
  have hGc : Continuous G := by rw [hG]; exact φ.continuous.comp continuous_J
  have hG0 : Tendsto G (cocompact _) (𝓝 0) := by
    rw [hG]; exact (φ.toZeroAtInfty.zero_at_infty').comp tendsto_J
  have hGL : ∀ x, ‖G x‖ ^ 2 ≤ L := fun x => by rw [hG]; exact hsup _
  have hGi2 : Integrable fun x => ‖G x‖ ^ 2 := by rw [hG]; exact J_mp.integrable_comp_of_integrable hi2
  have hGip : Integrable fun x => pot (G x) := by rw [hG]; exact J_mp.integrable_comp_of_integrable hip
  have hGp : ∫ x, pot (G x) = p := by rw [hG, hp]; exact J_mp.integral_comp J_emb fun x => pot (φ x)
  have hGM : ∫ x, ‖G x‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 := by rw [hG]; exact J_mp.integral_comp J_emb fun x => ‖φ x‖ ^ 2
  have hGH : ∀ x y : ℝ × ℝ, ∀ d : ℝ, ‖J (x - y)‖ = |d| → |d| ≤ 1 → ‖G x - G y‖ ^ 2 ≤ L * |d| := fun x y d hd h => by
    have := hhol (J y) (J x) (by rw [J_sub, hd]; exact h)
    rw [J_sub, hd] at this
    rw [hG]; exact this
  have hJ1 : ∀ d : ℝ, ‖J (0, d)‖ = |d| := fun d => by
    rw [← abs_of_nonneg (norm_nonneg (J (0, d)))]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by rw [norm_J]; simp)
  have hJ2 : ∀ d : ℝ, ‖J (d, 0)‖ = |d| := fun d => by
    rw [← abs_of_nonneg (norm_nonneg (J (d, 0)))]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by rw [norm_J]; simp)
  obtain ⟨S, hS⟩ : ∃ S, S = {x | 3 / 8 ≤ ‖G x‖ ^ 2} := ⟨_, rfl⟩
  obtain ⟨hSc, hS1⟩ := proj_cost hGc hG0 hGL hρ hρ1
    (fun a s t h => hGH (a, s) (a, t) (s - t) (by rw [← hJ1]; congr 2; ext <;> simp) h) hρL hGip
  obtain ⟨-, hS2⟩ := proj_cost (G := fun x => G x.swap) (hGc.comp continuous_swap)
    (hG0.comp (Homeomorph.prodComm ℝ ℝ).isClosedEmbedding.tendsto_cocompact) (fun x => hGL _) hρ hρ1
    (fun a s t h => hGH (s, a) (t, a) (s - t) (by rw [← hJ2]; congr 2; ext <;> simp) h) hρL
    (Measure.measurePreserving_swap.integrable_comp_of_integrable hGip)
  have e2 : ∫ x : ℝ × ℝ, pot (G x.swap) = p := by
    rw [← hGp]; exact Measure.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding fun x => pot (G x)
  have e3 : Prod.fst '' {x : ℝ × ℝ | 3 / 8 ≤ ‖G x.swap‖ ^ 2} = Prod.snd '' S := by
    rw [hS]; ext b; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.swap, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.swap, by simpa using hx, rfl⟩
  rw [e2, e3] at hS2
  rw [← hS, hGp] at hS1
  rw [← hS] at hSc
  have hA : volume.real S ≤ (96 / ρ * p) ^ 2 := by
    have k1 : S ⊆ (Prod.fst '' S) ×ˢ (Prod.snd '' S) := fun x hx => ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
    have c1 : IsCompact (Prod.fst '' S) := hSc.image continuous_fst
    have c2 : IsCompact (Prod.snd '' S) := hSc.image continuous_snd
    have k2 : volume.real S ≤ volume.real (Prod.fst '' S) * volume.real (Prod.snd '' S) := by
      refine (measureReal_mono k1 (c1.prod c2).measure_lt_top.ne).trans (le_of_eq ?_)
      rw [Measure.volume_eq_prod, measureReal_prod_prod]
    have k3 : volume.real (Prod.fst '' S) ≤ 96 / ρ * p := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith
    have k4 : volume.real (Prod.snd '' S) ≤ 96 / ρ * p := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith
    refine k2.trans ?_
    rw [sq]
    exact mul_le_mul k3 k4 measureReal_nonneg (by positivity)
  have hM : ∫ x, ‖G x‖ ^ 2 ≤ L * volume.real S + 22 * p := by
    have j1 : Integrable fun x => S.indicator (fun _ => L) x :=
      (integrableOn_const hSc.measure_lt_top.ne).integrable_indicator hSc.measurableSet
    have j2 : ∫ x, S.indicator (fun _ => L) x = L * volume.real S := by
      rw [integral_indicator hSc.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← j2, ← hGp, ← integral_const_mul, ← integral_add j1 (hGip.const_mul _)]
    refine integral_mono hGi2 (j1.add (hGip.const_mul _)) fun x => ?_
    simp only [Pi.add_apply]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have := pot_nonneg (G x)
      linarith [hGL x]
    · rw [indicator_of_notMem hx]
      rw [hS, mem_setOf_eq, not_le] at hx
      obtain ⟨s, hs⟩ : ∃ s, s = ‖G x‖ ^ 2 := ⟨_, rfl⟩
      have hs0 : 0 ≤ s := by rw [hs]; positivity
      unfold pot
      rw [← hs] at hx ⊢
      have : (3 / 8 : ℝ) ^ 2 ≤ (s - 3 / 4) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hs0]
  rw [← hGM, ← hp]
  refine hM.trans ?_
  have h5 : L * volume.real S ≤ L * (96 / ρ * p) ^ 2 := by gcongr
  have h6 : 0 ≤ L * (96 / ρ) ^ 2 * p := by positivity
  nlinarith [sq_nonneg p]

/-- Schwartz approximation with convergence of the potential. -/
theorem exists_approx (U : H2 2) : ∃ φ : ℕ → SchwartzMap R2 ℂ, Tendsto (fun n => toL2 (φ n)) atTop (𝓝 U.val) ∧
    Tendsto (fun n => toL2 (lapS (φ n))) atTop (𝓝 U.lap) ∧ Tendsto (fun n => ∫ x, pot (φ n x)) atTop (𝓝 (P U)) := by
  obtain ⟨φ, h0, -, h2⟩ := U.approx
  have hm : MemLp (U.val : R2 → ℂ) 2 volume := Lp.memLp U.val
  have hL2 : Tendsto (fun n => ∫ x, ‖φ n x - U.val x‖ ^ 2) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => ‖toL2 (φ n) - U.val‖ ^ 2) atTop (𝓝 0) := by simpa using (h0.sub_const U.val).norm.pow 2
    refine h3.congr fun n => ?_
    rw [normSq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (toL2 (φ n)) U.val, coeFn_toL2 (φ n)] with x hx hx'
    rw [hx, Pi.sub_apply, hx']
  have hdiff := tendsto_sq_diff (fun n => (φ n).memLp 2) hm hL2
  have hbd : Tendsto (fun n => (‖toL2 (lapS (φ n))‖ ^ 2 + 1 * ‖toL2 (φ n)‖ ^ 2) / (8 * Real.sqrt 1)) atTop
      (𝓝 ((D U + 1 * M U) / (8 * Real.sqrt 1))) :=
    (((h2.norm.pow 2).add ((h0.norm.pow 2).const_mul 1)).div_const _)
  obtain ⟨B, hB⟩ : ∃ B, B = (D U + 1 * M U) / (8 * Real.sqrt 1) + 1 := ⟨_, rfl⟩
  have hKn : ∀ᶠ n in atTop, ∀ x, ‖φ n x‖ ≤ √B := by
    filter_upwards [hbd.eventually (gt_mem_nhds (by rw [hB]; linarith : _ < B))] with n hn x
    exact Real.le_sqrt_of_sq_le ((sup_bound_schwartz (φ n) one_pos x).trans hn.le)
  have hKu : ∀ᵐ x ∂(volume : Measure R2), ‖U.val x‖ ≤ √B := by
    filter_upwards [ae_sup_bound U one_pos] with x hx
    exact Real.le_sqrt_of_sq_le (hx.trans (by rw [hB]; linarith))
  refine ⟨φ, h0, h2, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun n => (3 * √B ^ 4 + 3 * √B ^ 2 + 1) * ∫ x, |‖φ n x‖ ^ 2 - ‖U.val x‖ ^ 2|) atTop (𝓝 0) := by
    simpa using hdiff.const_mul (3 * √B ^ 4 + 3 * √B ^ 2 + 1)
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h3
  filter_upwards [hKn] with n hn
  have i1 := integrable_pot (φ n).continuous.aestronglyMeasurable (Eventually.of_forall hn) (integrable_normSq (φ n))
  have i2 := integrable_pot hm.1 hKu (integrable_sq_val U)
  rw [P, ← integral_sub i1 i2, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (i1.sub i2).norm
    (((integrable_normSq (φ n)).sub (integrable_sq_val U)).abs.const_mul _) ?_)
  filter_upwards [hKu] with x hx
  exact pot_sub_le (hn x) hx

/-- Approximants eventually inherit a uniform local bound. -/
theorem approx_local {U : H2 2} {φ : ℕ → SchwartzMap R2 ℂ} (h0 : Tendsto (fun n => toL2 (φ n)) atTop (𝓝 U.val))
    (h2 : Tendsto (fun n => toL2 (lapS (φ n))) atTop (𝓝 U.lap)) {Λ : ℝ} (hU : ∀ y, F 6 (translate y U) ≤ Λ) :
    ∀ᶠ n in atTop, ∀ y, F 6 (translate y (ofSchwartz (φ n))) ≤ 2 * Λ + 2 := by
  have hsmall : Tendsto (fun n => 2 * (‖toL2 (lapS (φ n)) - U.lap‖ ^ 2 + ‖toL2 (φ n) - U.val‖ ^ 2)) atTop (𝓝 0) := by
    simpa using (((h2.sub_const U.lap).norm.pow 2).add ((h0.sub_const U.val).norm.pow 2)).const_mul 2
  filter_upwards [hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))] with n hn
  intro y
  have key : ∀ v w : L2 2, BI 6 (transL2 y v) ≤ 2 * BI 6 (transL2 y w) + 2 * ‖v - w‖ ^ 2 := fun v w => by
    have h4 := BI_add_smul_le 6 1 (transL2 y w) (transL2 y (v - w))
    rw [one_smul, map_sub, add_sub_cancel, norm_one, one_pow, mul_one, ← map_sub] at h4
    have h5 : BI 6 (transL2 y (v - w)) ≤ ‖v - w‖ ^ 2 := by
      rw [BI_translate, normSq_eq_integral]
      exact setIntegral_le_integral (int_sq _) (Eventually.of_forall fun _ => sq_nonneg _)
    linarith
  have a1 := key (toL2 (lapS (φ n))) U.lap
  have a2 := key (toL2 (φ n)) U.val
  have a3 := hU y
  have e1 : F 6 (translate y (ofSchwartz (φ n))) = BI 6 (transL2 y (toL2 (lapS (φ n)))) + BI 6 (transL2 y (toL2 (φ n))) := rfl
  have e2 : F 6 (translate y U) = BI 6 (transL2 y U.lap) + BI 6 (transL2 y U.val) := rfl
  rw [e2] at a3
  rw [e1]
  linarith

/-- **Lower bound for the cost of a minimizer**, in any function class with a uniform local bound. -/
theorem cost_lower (Λ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ U : H2 2, (∀ y, F 6 (translate y U) ≤ Λ) → M U ≤ C * (P U ^ 2 + P U) := by
  obtain ⟨C, hC, h⟩ := schwartz_lower (2 * Λ + 2)
  refine ⟨C, hC, fun U hU => ?_⟩
  obtain ⟨φ, h0, h2, h3⟩ := exists_approx U
  have hM : Tendsto (fun n => ∫ x, ‖φ n x‖ ^ 2) atTop (𝓝 (M U)) := (h0.norm.pow 2).congr fun n => norm_toL2_sq (φ n)
  refine le_of_tendsto_of_tendsto hM (((h3.pow 2).add h3).const_mul C) ?_
  filter_upwards [approx_local h0 h2 hU] with n hn
  exact h (φ n) hn

/-- **The excess energy of every minimizer is at least `c √M`.** -/
theorem excess_lower (k : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ U : H2 2, IsMinimizer 1 1 k U → 1 ≤ M U → c * √(M U) ≤ P U := by
  obtain ⟨Λ, hΛ, h⟩ := local_bound k
  obtain ⟨C, hC, h'⟩ := cost_lower Λ
  refine ⟨min 1 (1 / (2 * C)), by positivity, fun U hU hM => ?_⟩
  have h1 := h' U (h U hU)
  have hp := P_nonneg U
  obtain ⟨m, hm⟩ : ∃ m, m = √(M U) := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; exact Real.one_le_sqrt.2 hM
  have hm2 : m ^ 2 = M U := by rw [hm]; exact Real.sq_sqrt (by linarith)
  rw [← hm]
  by_contra hc
  push_neg at hc
  have c1 : min 1 (1 / (2 * C)) * m ≤ 1 / (2 * C) * m := by gcongr; exact min_le_right _ _
  have c2 : min 1 (1 / (2 * C)) * m ≤ 1 * m := by gcongr; exact min_le_left _ _
  have h3 : P U * (P U + 1) < 1 / (2 * C) * m * (2 * m) := by
    have : P U < 1 / (2 * C) * m := by linarith
    have h4 : P U + 1 ≤ 2 * m := by linarith
    exact mul_lt_mul this h4 (by linarith) (by positivity)
  have h5 : C * (1 / (2 * C) * m * (2 * m)) = m ^ 2 := by field_simp
  have h6 := mul_lt_mul_of_pos_left h3 hC
  rw [h5] at h6
  nlinarith

end ReyesMath.GC134
