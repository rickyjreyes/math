import MathProofs.GC16AllMass

/-!
# GC37: the masses and frequencies of localized minimizers are not discrete

For `E(u) = ∫ |(Δ + k²)u|² - (β/2)|u|⁴ + (γ/3)|u|⁶` on `H²(ℝ²; ℂ)`, `β, γ > 0`, `k` real:

* `standing_wave`: every fixed-mass minimizer `U` generates the standing wave `e^{-iωt}U` of the
  flow, with `ω = multiplier β γ k U`;
* `multiplier_neg_all`: every such frequency is strictly negative;
* `minimizer_masses`: the set of masses of minimizers is the whole half-line `(0, ∞)`;
* `frequencies_accumulate`: the frequencies of minimizers accumulate at `0` (which is not a
  frequency), so the frequency set is infinite and not a discrete closed subset of `ℝ`.
Masses and frequencies are invariant under the phase and translation symmetries
(`GC16EulerLagrange.M_partner`, `multiplier_partner`), so the quotient changes nothing.
-/

open Filter Topology Set MeasureTheory
namespace ReyesMath.GC37
open Sobolev Sobolev.H2 StrictBinding GC06SpectralMerging GC16EulerLagrange GC16AllMass GC16Tube

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

/-- `U` is a fixed-mass minimizer of positive mass. -/
def IsMinimizer (β γ k : ℝ) (U : H2 2) : Prop := 0 < M U ∧ energy β γ k U = Imin β γ k (M U)

/-- A minimizer is stationary under the mass-preserving dilations. -/
theorem IsMinimizer.stationary (hγ : 0 < γ) {U : H2 2} (hU : IsMinimizer β γ k U) :
    IsStationary β γ k U := by
  obtain ⟨P, hP⟩ : ∃ P, P = D U + γ / 3 * S U := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * k ^ 2 * K U + β / 2 * Q U := ⟨_, rfl⟩
  have hf : ∀ s : ℝ, 0 < s → P - B ≤ s ^ 2 * P - s * B := by
    intro s hs
    have h1 := Imin_le_energy (β := β) (k := k) hγ (M_dil (Real.sqrt_pos.2 hs) U)
    rw [← hU.2] at h1
    have h2 := energy_dil β γ k (Real.sqrt_pos.2 hs) U
    have h3 := energy_dil β γ k one_pos U
    have h4 : energy β γ k (dil one_pos U) = energy β γ k U := by
      have he : ∀ V : H2 2, energy β γ k V = T k V - β / 2 * Q V + γ / 3 * S V := fun _ => rfl
      rw [he, he, T_eq, T_eq, M_dil, K_dil, D_dil, Q_dil, S_dil]; ring
    have e2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    have e4 : Real.sqrt s ^ 4 = s ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, e2]
    rw [h4] at h3
    rw [h2, h3, e2, e4, ← hP, ← hB] at h1
    linarith
  have hkey : 2 * P - B = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · -- increase `s`
      have hP0 : 0 ≤ P := by rw [hP]; have := D_nonneg U; have := S_nonneg U; positivity
      obtain ⟨t, ht, h1⟩ : ∃ t : ℝ, 0 < t ∧ t * P < B - 2 * P := by
        refine ⟨(B - 2 * P) / (2 * (P + 1)), div_pos (by linarith) (by linarith), ?_⟩
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      have := hf (1 + t) (by linarith)
      nlinarith
    · have hP0 : 0 ≤ P := by rw [hP]; have := D_nonneg U; have := S_nonneg U; positivity
      obtain ⟨t, ht, ht1, h1⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 0 < t * (2 * P - B) - t ^ 2 * P := by
        refine ⟨min (1 / 2) ((2 * P - B) / (2 * (P + 1))), lt_min (by norm_num)
          (div_pos h (by linarith)), (min_le_left _ _).trans_lt (by norm_num), ?_⟩
        set t := min (1 / 2 : ℝ) ((2 * P - B) / (2 * (P + 1))) with ht
        have ht0 : 0 < t := lt_min (by norm_num) (div_pos h (by linarith))
        have h2 : t ≤ (2 * P - B) / (2 * (P + 1)) := min_le_right _ _
        rw [le_div_iff₀ (by linarith)] at h2
        nlinarith
      have := hf (1 - t) (by linarith)
      nlinarith
  unfold IsStationary
  rw [hP, hB] at hkey
  linarith

/-- **Every minimizer has a strictly negative frequency.** -/
theorem multiplier_neg_all (hβ : 0 < β) (hγ : 0 < γ) {U : H2 2} (hU : IsMinimizer β γ k U) :
    multiplier β γ k U < 0 := by
  by_cases hk : k = 0
  · subst hk
    have h1 := hU.stationary hγ
    have h2 := (NegativeEnergy.negative_constrained_energy (k := 0) hβ hγ hU.1).2
    rw [← hU.2] at h2
    have he : energy β γ 0 U = T 0 U - β / 2 * Q U + γ / 3 * S U := rfl
    rw [he, T_eq] at h2
    unfold IsStationary at h1
    unfold multiplier
    refine div_neg_of_neg_of_pos ?_ hU.1
    rw [T_eq]
    have := D_nonneg U
    nlinarith
  · exact multiplier_neg hβ hγ hk hU.1 hU.2

/-- **Standing waves.** A minimizer `U` generates the solution `e^{-iωt}U`, `ω = multiplier U`. -/
theorem standing_wave (hγ : 0 < γ) {U : H2 2} (hU : IsMinimizer β γ k U) :
    IsSolution β γ k fun t : ℝ =>
      smul (Complex.exp (-(Complex.I * (multiplier β γ k U * t : ℝ)))) U := by
  obtain ⟨ω, hω⟩ : ∃ ω, ω = multiplier β γ k U := ⟨_, rfl⟩
  rw [← hω]
  have hcont : Continuous fun t : ℝ => Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ))) := by
    fun_prop
  have hnorm : ∀ t : ℝ, ‖Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ)))‖ = 1 := by
    intro t
    rw [show -(Complex.I * ((ω * t : ℝ) : ℂ)) = ((-(ω * t) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  refine ⟨fun t => ?_, fun φ t => ?_⟩
  · have h1 : Tendsto (fun s : ℝ => 4 * (‖Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ))) -
        Complex.exp (-(Complex.I * ((ω * t : ℝ) : ℂ)))‖ * ‖toSp U‖)) (𝓝 t) (𝓝 0) := by
      have := ((tendsto_iff_norm_sub_tendsto_zero.1 (hcont.tendsto t)).mul_const ‖toSp U‖).const_mul 4
      simpa using this
    refine squeeze_zero (fun s => distH2_nonneg _ _) (fun s => ?_) h1
    refine (distH2_le_four _ _).trans ?_
    rw [toSp_smul, toSp_smul, ← sub_smul, norm_smul]
  · set c : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ))) with hc
    -- the spatial pairing
    have hEL := euler_lagrange hγ U hU.1 hU.2 (ιS φ)
    rw [← hω, vl_ιS] at hEL
    have hEL' : inner ℂ (toL2 φ) (vl (Fnl β γ (toSp U))) + inner ℂ (Asp k (ιS φ)) (Asp k (toSp U)) =
        (ω : ℂ) * inner ℂ (toL2 φ) (vl (toSp U)) := by
      have h := congrArg (starRingEnd ℂ) hEL
      rw [map_add, map_mul, Complex.conj_ofReal, inner_conj_symm, inner_conj_symm,
        inner_conj_symm] at h
      rw [add_comm]; exact h
    have hpair : ∀ s, ∫ x, (starRingEnd ℂ) (φ x) * (smul (c s) U).val x =
        c s * inner ℂ (toL2 φ) (vl (toSp U)) := by
      intro s
      rw [integral_conj_mul_eq_inner]
      change inner ℂ (toL2 φ) (c s • U.val) = _
      rw [inner_smul_right]; rfl
    have hpair' : (fun s : ℝ => ∫ x, (starRingEnd ℂ) (φ x) *
        (smul (Complex.exp (-(Complex.I * ((ω * s : ℝ) : ℂ)))) U).val x) =
        fun s => c s * inner ℂ (toL2 φ) (vl (toSp U)) := funext hpair
    rw [hpair']
    have hd : HasDerivAt c (c t * (-(Complex.I * ω))) t := by
      have h1 : HasDerivAt (fun s : ℝ => -(Complex.I * ((ω * s : ℝ) : ℂ))) (-(Complex.I * ω)) t := by
        have h2 : HasDerivAt (fun s : ℝ => ((ω * s : ℝ) : ℂ)) (ω : ℂ) t := by
          have := ((hasDerivAt_id t).const_mul ω).ofReal_comp
          simpa using this
        exact (h2.const_mul Complex.I).neg
      exact h1.cexp
    convert hd.mul_const (inner ℂ (toL2 φ) (vl (toSp U))) using 1
    have e1 : ∫ x, (starRingEnd ℂ) (AS k (AS k φ) x) * (smul (c t) U).val x =
        c t * inner ℂ (Asp k (ιS φ)) (Asp k (toSp U)) := by
      rw [integral_conj_mul_eq_inner]
      change inner ℂ (toL2 (AS k (AS k φ))) (c t • vl (toSp U)) = _
      rw [inner_smul_right, inner_AS_vl, Asp_ιS]
    have e2 : ∫ x, (starRingEnd ℂ) (φ x) * fnl β γ ((smul (c t) U).val x) =
        c t * inner ℂ (toL2 φ) (vl (Fnl β γ (toSp U))) := by
      rw [← integral_conj_fnl, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (c t) U.val] with x hx
      have hx' : (smul (c t) U).val x = c t * U.val x := hx
      have hv : (ofSp (toSp U)).val x = U.val x := rfl
      rw [hx', hv]
      have hn : ‖c t * U.val x‖ = ‖U.val x‖ := by rw [norm_mul, hnorm, one_mul]
      have hf : ∀ z : ℂ, fnl β γ z = -nl β γ z := fun z => by rw [nl_eq_neg_fnl, neg_neg]
      rw [hf, hf]
      simp only [nl, hn]
      ring
    rw [e1, e2]
    linear_combination (-Complex.I * c t) * hEL'

/-- **GC37, masses.** The set of masses of minimizers is the entire half-line: a continuum. -/
theorem minimizer_masses (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) :
    {m : ℝ | ∃ U : H2 2, IsMinimizer β γ k U ∧ M U = m} = Ioi 0 := by
  refine Set.ext fun m => ⟨?_, fun hm => ?_⟩
  · rintro ⟨U, hU, rfl⟩; exact hU.1
  · obtain ⟨U, hM, hE⟩ := minimizer_exists_all hβ hγ k hm
    exact ⟨U, ⟨by rwa [hM], by rw [hM]; exact hE⟩, hM⟩

/-- The frequencies of minimizers. -/
def frequencies (β γ k : ℝ) : Set ℝ := {ω | ∃ U : H2 2, IsMinimizer β γ k U ∧ multiplier β γ k U = ω}

/-- Small minimizers have small frequencies. -/
theorem multiplier_ge (hβ : 0 < β) (hγ : 0 < γ) {U : H2 2} (hU : IsMinimizer β γ k U) :
    -(β * ((9 * β ^ 2 / (16 * γ) + 2 + 3 * k ^ 4) / 4) * M U) ≤ multiplier β γ k U := by
  have hneg := (NegativeEnergy.negative_constrained_energy (k := k) hβ hγ hU.1).2
  rw [← hU.2] at hneg
  have h1 := norm_toSp_sq_le (β := β) (k := k) hγ U
  have h2 : D U + M U ≤ (9 * β ^ 2 / (16 * γ) + 2 + 3 * k ^ 4) * M U := by
    have h3 : D U + M U ≤ ‖toSp U‖ ^ 2 := by rw [norm_toSp_sq]; linarith [K_nonneg U]
    have h4 : Bd β γ k (M U) (energy β γ k U) ≤ (9 * β ^ 2 / (16 * γ) + 2 + 3 * k ^ 4) * M U := by
      unfold Bd
      have : 3 * (3 * β ^ 2 / (16 * γ) * M U) = 9 * β ^ 2 / (16 * γ) * M U := by ring
      nlinarith
    linarith
  have h5 := Q_le_of_bound h2
  have hT := T_nonneg k U
  have hS := S_nonneg U
  have hM := hU.1
  unfold multiplier
  rw [le_div_iff₀ hM]
  have h6 : β * Q U ≤ β * ((9 * β ^ 2 / (16 * γ) + 2 + 3 * k ^ 4) * M U / 4 * M U) := by gcongr
  have h7 : 0 ≤ γ * S U := by positivity
  nlinarith

/-- **GC37, frequencies.** Every neighbourhood of `0` contains (strictly negative) frequencies of
minimizers, and `0` itself is not one: the frequency set is not a closed discrete set. -/
theorem frequencies_accumulate (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) :
    (0 : ℝ) ∉ frequencies β γ k ∧ AccPt (0 : ℝ) (𝓟 (frequencies β γ k)) := by
  have h0 : (0 : ℝ) ∉ frequencies β γ k := by
    rintro ⟨U, hU, h⟩
    exact (multiplier_neg_all hβ hγ hU).ne h
  refine ⟨h0, accPt_iff_nhds.2 fun s hs => ?_⟩
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨C, hC⟩ : ∃ C, C = β * ((9 * β ^ 2 / (16 * γ) + 2 + 3 * k ^ 4) / 4) := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  obtain ⟨U, hM, hE⟩ := minimizer_exists_all hβ hγ k (m := ε / (2 * C)) (by positivity)
  have hU : IsMinimizer β γ k U := ⟨by rw [hM]; positivity, by rw [hM]; exact hE⟩
  have h1 := multiplier_neg_all hβ hγ hU
  have h2 := multiplier_ge hβ hγ hU
  rw [← hC, hM] at h2
  have h3 : C * (ε / (2 * C)) = ε / 2 := by field_simp
  rw [h3] at h2
  refine ⟨multiplier β γ k U, ⟨hs ?_, U, hU, rfl⟩, h1.ne⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h1]
  linarith

/-- **GC37.** The set of minimizer frequencies is infinite. -/
theorem frequencies_infinite (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) : (frequencies β γ k).Infinite := by
  intro hfin
  have h := (frequencies_accumulate hβ hγ k).2
  exact (hfin.isClosed.closure_eq ▸ (frequencies_accumulate hβ hγ k).1)
    (mem_closure_iff_clusterPt.2 h.clusterPt)

end ReyesMath.GC37
