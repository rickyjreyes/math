import MathProofs.GC134Cost

/-!
# GC134: large-mass asymptotics, uniformly over all minimizers

For `β = γ = 1` and every real `k` (the W model is `k = 1`), with constants depending only on `k`, every minimizer `U`
of mass `m ≥ 12` satisfies

* `excess_bounds`: `c √m ≤ I(m) + (3/16) m ≤ C √m`;
* `multiplier_asymp`: `|ω(U) + 3/16| ≤ C m^{-1/4}`;
* `amplitude`: `3/4 - C m^{-1/4} ≤ ‖U‖_∞² ≤ C`;
* `radius_lower`: if a disc of radius `r` carries `θ m`, then `r² ≥ (4θ/(3π)) m - C m^{3/4}`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
noncomputable section
namespace ReyesMath.GC134
open Sobolev Sobolev.H2 StrictBinding GC47 GC18 GC37 GC06SpectralMerging

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- **The excess energy is of order `√m`.** -/
theorem excess_bounds (k : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ U : H2 2, IsMinimizer 1 1 k U → 12 ≤ M U →
    c * √(M U) ≤ P U ∧ T k U + P U ≤ C * √(M U) := by
  obtain ⟨c, hc, h1⟩ := excess_lower k
  obtain ⟨C, hC, h2⟩ := droplet_general
  refine ⟨c, C * (4 + k ^ 2), hc, by positivity, fun U hU hM => ⟨h1 U hU (by linarith), ?_⟩⟩
  have h3 := h2 k 1 1 (M U) one_pos one_pos (by linarith)
  rw [← hU.2, energy_excess] at h3
  refine h3.trans (le_of_eq ?_)
  norm_num

/-- The supremum norm of a minimizer, as the essential supremum of `|U|`. -/
def supNorm (U : H2 2) : ℝ := (eLpNorm U.val ⊤ volume).toReal

/-- **Uniform amplitude bound** in the form `|U|² ≤ C` almost everywhere. -/
theorem sup_bound (k : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ U : H2 2, IsMinimizer 1 1 k U → ∀ᵐ x, ‖U.val x‖ ^ 2 ≤ C := by
  obtain ⟨Λ, hΛ, h⟩ := local_bound k
  obtain ⟨C, hC, h'⟩ := hess_cut
  refine ⟨C * Λ, by positivity, fun U hU => ?_⟩
  obtain ⟨t, ht, htd⟩ := TopologicalSpace.exists_countable_dense R2
  have key : ∀ y : R2, ∀ᵐ x, ‖x - y‖ ≤ 1 → ‖U.val x‖ ^ 2 ≤ C * Λ := fun y => by
    have h1 := (h' (translate y U)).trans (mul_le_mul_of_nonneg_left (h U hU y) hC.le)
    obtain ⟨V, hV⟩ : ∃ V, V = (chi 0).mulH (translate y U) := ⟨_, rfl⟩
    rw [← hV] at h1
    have h2 := ae_sup_bound_opt V
    have h3 : Real.sqrt (M V * D V) / 4 ≤ C * Λ := by
      have : Real.sqrt (M V * D V) ≤ C * Λ := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        nlinarith [M_nonneg V, D_nonneg V]
      have h0 : 0 ≤ C * Λ := by positivity
      linarith
    have h4 : ∀ᵐ x, ‖x‖ ≤ 1 → ‖U.val (x + y)‖ ^ 2 ≤ C * Λ := by
      have e : V.val = (chi 0).mul (transL2 y U.val) := by rw [hV]; rfl
      rw [e] at h2
      filter_upwards [h2, (chi 0).coeFn_mul (transL2 y U.val), coeFn_transL2 y U.val] with x hx h5 h6 hxn
      rw [h5, h6, chi_eq_one (by simpa using hxn)] at hx
      simpa using hx.trans h3
    have h5 := (measurePreserving_add_right (volume : Measure R2) (-y)).quasiMeasurePreserving.ae h4
    filter_upwards [h5] with x hx hxn
    have := hx (by rwa [← sub_eq_add_neg])
    rwa [neg_add_cancel_right] at this
  have h1 : ∀ᵐ x, ∀ y ∈ t, ‖x - y‖ ≤ 1 → ‖U.val x‖ ^ 2 ≤ C * Λ := (ae_ball_iff ht).2 fun y _ => key y
  filter_upwards [h1] with x hx
  obtain ⟨y, hy, hyx⟩ := htd.exists_dist_lt x one_pos
  exact hx y hy (by rw [← dist_eq_norm]; exact hyx.le)

theorem ae_le_supNorm (U : H2 2) : ∀ᵐ x, ‖U.val x‖ ≤ supNorm U := by
  have hfin : eLpNorm U.val ⊤ volume ≠ ⊤ := by
    rw [eLpNorm_exponent_top]
    exact (eLpNormEssSup_lt_top_of_ae_bound (C := √(Real.sqrt (M U * D U) / 4)) (by
      filter_upwards [ae_sup_bound_opt U] with x hx using Real.le_sqrt_of_sq_le hx)).ne
  rw [eLpNorm_exponent_top] at hfin
  filter_upwards [ae_le_eLpNormEssSup (f := U.val) (μ := volume)] with x hx
  have := ENNReal.toReal_mono hfin hx
  rwa [toReal_enorm] at this

theorem supNorm_le {U : H2 2} {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ x, ‖U.val x‖ ^ 2 ≤ C) : supNorm U ^ 2 ≤ C := by
  have h1 : supNorm U ≤ √C := by
    refine ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) ?_
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [h] with x hx using Real.le_sqrt_of_sq_le hx
  have h2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
  rwa [Real.sq_sqrt hC] at h2

theorem integrable_potU (U : H2 2) : Integrable fun x => pot (U.val x) :=
  integrable_pot (Lp.aestronglyMeasurable _) (ae_le_supNorm U) (integrable_sq_val U)

theorem quarter (m : ℝ) (hm : 1 ≤ m) : ∃ μ : ℝ, 1 ≤ μ ∧ μ ^ 4 = m ∧ √m = μ ^ 2 ∧ m ^ (-(1 / 4) : ℝ) = 1 / μ ∧
    m ^ (3 / 4 : ℝ) = μ ^ 3 := by
  have h0 : (0 : ℝ) ≤ m := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = m ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have h1 : 1 ≤ μ := by rw [hμ]; exact Real.one_le_rpow hm (by norm_num)
  have h4 : μ ^ 4 = m := by rw [hμ, ← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  refine ⟨μ, h1, h4, ?_, ?_, ?_⟩
  · rw [← h4, show μ ^ 4 = (μ ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  · rw [hμ, Real.rpow_neg h0]; exact (one_div _).symm
  · rw [hμ, ← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num

/-- **Amplitude.** `3/4 - C m^{-1/4} ≤ ‖U‖_∞² ≤ C` for every minimizer. -/
theorem amplitude (k : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ U : H2 2, IsMinimizer 1 1 k U → 12 ≤ M U →
    3 / 4 - C * M U ^ (-(1 / 4) : ℝ) ≤ supNorm U ^ 2 ∧ supNorm U ^ 2 ≤ C := by
  obtain ⟨c, C, hc, hC, h⟩ := excess_bounds k
  obtain ⟨C', hC', h'⟩ := sup_bound k
  refine ⟨C' + 3 * C + 1, by positivity, fun U hU hM => ⟨?_, (supNorm_le hC'.le (h' U hU)).trans (by linarith)⟩⟩
  obtain ⟨μ, hμ1, hμ4, hμ2, hμq, -⟩ := quarter (M U) (by linarith)
  have h1 := (h U hU hM).2
  have hT := T_nonneg k U
  rw [hμ2] at h1
  rw [hμq]
  obtain ⟨A, hA⟩ : ∃ A, A = supNorm U ^ 2 := ⟨_, rfl⟩
  rw [← hA]
  by_contra hcon
  push_neg at hcon
  have hμ0 : 0 < μ := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (C' + 3 * C + 1) * (1 / μ) := ⟨_, rfl⟩
  rw [← hδ] at hcon
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hP : δ ^ 2 / 3 * M U ≤ P U := by
    rw [M, normSq_eq_integral, P, ← integral_const_mul]
    refine integral_mono_ae ((integrable_sq_val U).const_mul _) (integrable_potU U) ?_
    filter_upwards [ae_le_supNorm U] with x hx
    have h2 : ‖U.val x‖ ^ 2 ≤ A := by rw [hA]; gcongr
    obtain ⟨s, hs⟩ : ∃ s, s = ‖U.val x‖ ^ 2 := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by rw [hs]; positivity
    unfold pot
    rw [← hs] at h2 ⊢
    have h3 : δ ^ 2 ≤ (s - 3 / 4) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hs0]
  have h3 : δ ^ 2 / 3 * μ ^ 4 ≤ C * μ ^ 2 := by rw [hμ4]; linarith
  have h4 : δ * μ = C' + 3 * C + 1 := by rw [hδ]; field_simp
  have h5 : δ ^ 2 / 3 * μ ^ 4 = (δ * μ) ^ 2 / 3 * μ ^ 2 := by ring
  rw [h5, h4] at h3
  have h6 := le_of_mul_le_mul_right h3 (by positivity)
  nlinarith

theorem excess_pointwise {s l : ℝ} (hs : 0 ≤ s) (hl : 0 < l) : s ≤ 3 / 4 + l + s * (s - 3 / 4) ^ 2 / 3 / l := by
  rcases le_total s (3 / 4) with h | h
  · have : 0 ≤ s * (s - 3 / 4) ^ 2 / 3 / l := by positivity
    linarith
  · have h1 : (s - 3 / 4) ^ 2 / 4 ≤ s * (s - 3 / 4) ^ 2 / 3 := by nlinarith [sq_nonneg (s - 3 / 4)]
    have h2 : s - 3 / 4 ≤ l + (s - 3 / 4) ^ 2 / 4 / l := by
      have h3 : 0 ≤ (2 * l - (s - 3 / 4)) ^ 2 / (4 * l) := by positivity
      have e : (2 * l - (s - 3 / 4)) ^ 2 / (4 * l) = l + (s - 3 / 4) ^ 2 / 4 / l - (s - 3 / 4) := by field_simp; ring
      linarith
    have h3 : (s - 3 / 4) ^ 2 / 4 / l ≤ s * (s - 3 / 4) ^ 2 / 3 / l := by gcongr
    linarith

/-- **Lower bound for confinement radii.** A disc of radius `r` that carries the fraction `θ` of the mass has
`r² ≥ (4θ/(3π)) m - C m^{3/4}`; the leading term is the radius of a disc of density `3/4`. -/
theorem radius_lower (k : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ U : H2 2, IsMinimizer 1 1 k U → 12 ≤ M U →
    ∀ (a : R2) (r θ : ℝ), 0 ≤ r → θ ≤ 1 → θ * M U ≤ ∫ x in Metric.closedBall a r, ‖U.val x‖ ^ 2 →
      4 * θ / (3 * Real.pi) * M U - C * M U ^ (3 / 4 : ℝ) ≤ r ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := excess_bounds k
  refine ⟨1 + C, by positivity, fun U hU hM a r θ hr hθ hmass => ?_⟩
  obtain ⟨μ, hμ1, hμ4, hμ2, -, hμ3⟩ := quarter (M U) (by linarith)
  have h1 := (h U hU hM).2
  have hT := T_nonneg k U
  have hP := P_nonneg U
  rw [hμ2] at h1
  rw [hμ3]
  have hμ0 : 0 < μ := by linarith
  have hπ := Real.pi_pos
  have hvol : volume.real (Metric.closedBall a r) = Real.pi * r ^ 2 := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal hπ.le, mul_comm]
  have h2 : ∫ x in Metric.closedBall a r, ‖U.val x‖ ^ 2 ≤ (3 / 4 + 1 / μ) * (Real.pi * r ^ 2) + P U * μ := by
    have i1 : IntegrableOn (fun _ : R2 => 3 / 4 + 1 / μ) (Metric.closedBall a r) volume :=
      integrableOn_const measure_closedBall_lt_top.ne
    have i2 : Integrable fun x => pot (U.val x) * μ := (integrable_potU U).mul_const _
    have h3 : ∫ x in Metric.closedBall a r, ‖U.val x‖ ^ 2 ≤
        ∫ x in Metric.closedBall a r, ((3 / 4 + 1 / μ) + pot (U.val x) * μ) := by
      refine setIntegral_mono (integrable_sq_val U).integrableOn (i1.add i2.integrableOn) fun x => ?_
      have := excess_pointwise (sq_nonneg ‖U.val x‖) (show 0 < 1 / μ by positivity)
      rw [div_div_eq_mul_div, div_one] at this
      exact this
    refine h3.trans ?_
    rw [integral_add i1 i2.integrableOn, setIntegral_const, smul_eq_mul, hvol, mul_comm]
    refine add_le_add_left ?_ _
    refine (setIntegral_le_integral i2 (Eventually.of_forall fun x => mul_nonneg (pot_nonneg _) hμ0.le)).trans (le_of_eq ?_)
    rw [integral_mul_const, P]
  have h3 := hmass.trans h2
  rw [← hμ4] at h3 ⊢
  have h4 : P U * μ ≤ C * μ ^ 3 := by nlinarith
  obtain ⟨V, hV⟩ : ∃ V, V = Real.pi * r ^ 2 := ⟨_, rfl⟩
  rw [← hV] at h3
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have hr2 : r ^ 2 = V / Real.pi := by rw [hV]; field_simp
  have hμ3' : 0 < μ ^ 3 := by positivity
  have hμ4' : 0 < μ ^ 4 := by positivity
  rw [hr2, le_div_iff₀ hπ]
  have e : (4 * θ / (3 * Real.pi) * μ ^ 4 - (1 + C) * μ ^ 3) * Real.pi = 4 / 3 * (θ * μ ^ 4) - (1 + C) * Real.pi * μ ^ 3 := by
    field_simp
  rw [e]
  have h8 : 3 * ((1 + C) * μ ^ 3) ≤ (1 + C) * Real.pi * μ ^ 3 := by
    have : 0 ≤ (1 + C) * μ ^ 3 := by positivity
    nlinarith [Real.pi_gt_three]
  have hCμ : 0 < C * μ ^ 3 := by positivity
  rcases le_total (2 * μ ^ 4) V with h5 | h5
  · have h6 : θ * μ ^ 4 ≤ 1 * μ ^ 4 := by gcongr
    linarith
  · have h6 : 1 / μ * V ≤ 2 * μ ^ 3 := by
      calc 1 / μ * V ≤ 1 / μ * (2 * μ ^ 4) := by gcongr
        _ = 2 * μ ^ 3 := by field_simp
    have h7 : (3 / 4 + 1 / μ) * V = 3 / 4 * V + 1 / μ * V := by ring
    rw [h7] at h3
    linarith

theorem mult_pointwise {s C' μ : ℝ} (hs0 : 0 ≤ s) (hx : s ≤ C') (hμ0 : 0 < μ) :
    |s ^ 3 - s ^ 2 + 3 / 16 * s| ≤ (C' ^ 2 + 1) / μ * s + μ * (s * (s - 3 / 4) ^ 2 / 3) := by
  have e2 : s ^ 3 - s ^ 2 + 3 / 16 * s = s * ((s - 1 / 4) * (s - 3 / 4)) := by ring
  have h3 : (s - 1 / 4) ^ 2 ≤ C' ^ 2 + 1 := by nlinarith
  have h4 : |(s - 1 / 4) * (s - 3 / 4)| ≤ (s - 1 / 4) ^ 2 / μ + μ * ((s - 3 / 4) ^ 2 / 3) := by
    have h5 : 0 ≤ (2 * |s - 1 / 4| - μ * |s - 3 / 4|) ^ 2 / (4 * μ) := by positivity
    have h6 : (2 * |s - 1 / 4| - μ * |s - 3 / 4|) ^ 2 / (4 * μ) =
        |s - 1 / 4| ^ 2 / μ + μ * |s - 3 / 4| ^ 2 / 4 - |s - 1 / 4| * |s - 3 / 4| := by field_simp; ring
    rw [abs_mul, ← sq_abs (s - 1 / 4), ← sq_abs (s - 3 / 4)]
    have h7 : 0 ≤ μ * |s - 3 / 4| ^ 2 := by positivity
    linarith
  rw [e2, abs_mul, abs_of_nonneg hs0]
  have h8 : (s - 1 / 4) ^ 2 / μ ≤ (C' ^ 2 + 1) / μ := by gcongr
  calc s * |(s - 1 / 4) * (s - 3 / 4)| ≤ s * ((C' ^ 2 + 1) / μ + μ * ((s - 3 / 4) ^ 2 / 3)) := by gcongr; linarith
    _ = _ := by ring

/-- **The Lagrange multiplier tends to `-3/16`**, uniformly over all minimizers. -/
theorem multiplier_asymp (k : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ U : H2 2, IsMinimizer 1 1 k U → 12 ≤ M U →
    |multiplier 1 1 k U + 3 / 16| ≤ C * M U ^ (-(1 / 4) : ℝ) := by
  obtain ⟨c, C, hc, hC, h⟩ := excess_bounds k
  obtain ⟨C', hC', h'⟩ := sup_bound k
  refine ⟨2 * C + C' ^ 2 + 1, by positivity, fun U hU hM => ?_⟩
  obtain ⟨μ, hμ1, hμ4, hμ2, hμq, -⟩ := quarter (M U) (by linarith)
  have h1 := (h U hU hM).2
  have hT := T_nonneg k U
  have hP := P_nonneg U
  rw [hμ2] at h1
  rw [hμq]
  have hμ0 : 0 < μ := by linarith
  have hM0 := hU.1
  have i6 := integrable_S U
  have i4 := integrable_Q U
  have i2 := integrable_sq_val U
  have e1 : multiplier 1 1 k U + 3 / 16 = (T k U + ∫ x, (‖U.val x‖ ^ 6 - ‖U.val x‖ ^ 4 + 3 / 16 * ‖U.val x‖ ^ 2)) / M U := by
    have i64 : Integrable fun x => ‖U.val x‖ ^ 6 - ‖U.val x‖ ^ 4 := i6.sub i4
    rw [integral_add i64 (i2.const_mul _), integral_sub i6 i4, integral_const_mul, ← M_eq_integral]
    unfold multiplier Q S
    field_simp; ring
  have h2 : |∫ x, (‖U.val x‖ ^ 6 - ‖U.val x‖ ^ 4 + 3 / 16 * ‖U.val x‖ ^ 2)| ≤ (C' ^ 2 + 1) / μ * M U + μ * P U := by
    rw [M, normSq_eq_integral, P, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i2.const_mul _) ((integrable_potU U).const_mul _)]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae ((i6.sub i4).add (i2.const_mul _)).abs
      ((i2.const_mul _).add ((integrable_potU U).const_mul _)) ?_)
    filter_upwards [h' U hU] with x hx
    have := mult_pointwise (sq_nonneg ‖U.val x‖) hx hμ0
    unfold pot
    rw [show ‖U.val x‖ ^ 6 = (‖U.val x‖ ^ 2) ^ 3 by ring, show ‖U.val x‖ ^ 4 = (‖U.val x‖ ^ 2) ^ 2 by ring]
    exact this
  rw [e1, abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hT]
  have h3 : (2 * C + C' ^ 2 + 1) * (1 / μ) * M U = (C' ^ 2 + 1) / μ * M U + 2 * C * μ ^ 3 := by
    rw [← hμ4]; field_simp; ring
  rw [h3]
  have h4 : μ * P U ≤ μ * (C * μ ^ 2) := by gcongr; linarith
  have h5 : C * μ ^ 2 ≤ C * μ ^ 3 := by gcongr <;> norm_num [hμ1]
  nlinarith

end ReyesMath.GC134
