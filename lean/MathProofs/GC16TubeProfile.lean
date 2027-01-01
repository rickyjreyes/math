import MathProofs.GC16TubeDecay

/-!
# GC16: exponential decay, bootstrap and super-exponential exclusion

For bounded continuous square-integrable solutions of
`((Δ + k²)² + ν²) v = β|v|²v - γ|v|⁴v` on `ℝ²`, written in integrated Fourier form:
* `exists_initial_decay`, `decay_below_kap`: every rate below `kap k ν`;
* `decay_all`: every rate, if the source transform vanishes at the characteristic points;
* `eq_zero_of_van`: such a solution is identically zero.
-/

open MeasureTheory Set Filter Topology Complex InnerProductSpace
open scoped FourierTransform
namespace ReyesMath.GC16Tube

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- The cubic-quintic source `β|z|²z - γ|z|⁴z`. -/
noncomputable def nl (β γ : ℝ) (z : ℂ) : ℂ := ((β * ‖z‖ ^ 2 - γ * ‖z‖ ^ 4 : ℝ) : ℂ) * z

theorem nl_continuous (β γ : ℝ) : Continuous (nl β γ) := by unfold nl; fun_prop

theorem norm_nl_le {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (z : ℂ) :
    ‖nl β γ z‖ ≤ (β * ‖z‖ ^ 2 + γ * ‖z‖ ^ 4) * ‖z‖ := by
  rw [nl, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (norm_nonneg _) <;>
  nlinarith [mul_nonneg hβ (sq_nonneg ‖z‖), mul_nonneg hγ (pow_nonneg (norm_nonneg z) 4)]

structure IsProfile (β γ k ν : ℝ) (v : R2 → ℂ) : Prop where
  cont : Continuous v
  bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖v x‖ ≤ B
  sq : Integrable fun x => ‖v x‖ ^ 2
  eq : v = syn k ν (𝓕 fun x => nl β γ (v x))

variable {β γ k ν : ℝ} {v : R2 → ℂ}

theorem IsProfile.source_measurable (hv : IsProfile β γ k ν v) :
    AEStronglyMeasurable (fun x => nl β γ (v x)) volume :=
  ((nl_continuous β γ).comp hv.cont).aestronglyMeasurable

theorem IsProfile.source_integrable (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hv : IsProfile β γ k ν v) :
    Integrable fun x => nl β γ (v x) := by
  obtain ⟨B, hB, hvB⟩ := hv.bdd
  refine (hv.sq.const_mul (β * B + γ * B ^ 3)).mono' hv.source_measurable
    (Eventually.of_forall fun x => (norm_nl_le hβ hγ _).trans ?_)
  have h0 := norm_nonneg (v x)
  have h1 := hvB x
  have h3 := pow_le_pow_left₀ h0 h1 3
  have e1 : β * ‖v x‖ ≤ β * B := mul_le_mul_of_nonneg_left h1 hβ
  have e2 : γ * ‖v x‖ ^ 3 ≤ γ * B ^ 3 := mul_le_mul_of_nonneg_left h3 hγ
  calc _ = (β * ‖v x‖ + γ * ‖v x‖ ^ 3) * ‖v x‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem IsProfile.quartic_integrable (hv : IsProfile β γ k ν v) :
    Integrable fun x => ‖v x‖ ^ 4 := by
  obtain ⟨B, hB, hvB⟩ := hv.bdd
  refine (hv.sq.const_mul (B ^ 2)).mono' (hv.cont.norm.pow 4).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have := pow_le_pow_left₀ (norm_nonneg _) (hvB x) 2
  calc ‖v x‖ ^ 4 = ‖v x‖ ^ 2 * ‖v x‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-! ### Convolution form -/

theorem norm_fourier_le {f : R2 → ℂ} (ξ : R2) : ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

theorem syn_fourier_eq_conv (k : ℝ) (hν : 0 < ν) {f : R2 → ℂ} (hf : Integrable f) (x : R2) :
    syn k ν (𝓕 f) x = ∫ y, syn k ν (fun _ => 1) (x - y) * f y := by
  set g : R2 → ℂ := fun ξ => cexp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * I) *
    (1 / (sym k ν ξ : ℂ)) with hg
  have hg0 : Integrable fun ξ : R2 => (1 : ℂ) / (sym k ν ξ : ℂ) :=
    integrable_div_sym k hν continuous_const (B := 1) (by simp)
  have hgi : Integrable g := by
    refine hg0.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      hg0.aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
    rw [hg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ R2)
    (𝕜 := ℝ) (e := Real.fourierChar) (μ := (volume : Measure R2)) (ν := (volume : Measure R2))
    Real.continuous_fourierChar continuous_inner hf hgi
  have e1 : syn k ν (𝓕 f) x = ∫ ξ, 𝓕 f ξ • g ξ := by
    rw [syn, Real.fourierIntegralInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [hg, smul_eq_mul]
    ring
  have e2 : ∀ y, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ R2).flip g y =
      syn k ν (fun _ => 1) (x - y) := by
    intro y
    rw [syn, Real.fourierIntegralInv_eq', VectorFourier.fourierIntegral]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [hg, smul_eq_mul, Circle.smul_def, Real.fourierChar_apply, LinearMap.flip_apply,
      innerₗ_apply, inner_sub_right]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [real_inner_comm y ξ]
    push_cast; ring
  rw [e1]
  refine Eq.trans h (integral_congr_ae (Eventually.of_forall fun y => ?_))
  simp only [e2, smul_eq_mul]
  ring

theorem syn_tendsto_zero (k : ℝ) (N : R2 → ℂ) :
    Tendsto (syn k ν N) (cocompact R2) (𝓝 0) := by
  have h := tendsto_integral_exp_inner_smul_cocompact (V := R2)
    (fun ξ => N ξ / (sym k ν ξ : ℂ))
  have h2 := h.comp (Homeomorph.neg R2).isClosedEmbedding.tendsto_cocompact
  refine h2.congr fun x => ?_
  rw [syn, Real.fourierIntegralInv_eq_fourierIntegral_neg, Real.fourierIntegral_eq]
  rfl

/-! ### Initial exponential decay -/

theorem IsProfile.exists_initial_decay (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hν : 0 < ν)
    (hv : IsProfile β γ k ν v) : ∃ ε : ℝ, 0 < ε ∧ Dec v ε := by
  obtain ⟨B, hB, hvB⟩ := hv.bdd
  have hkap := kap_pos k hν
  set ε := kap k ν / 4 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨CG, hCG, hG⟩ := green_decay (k := k) (κ := 2 * ε) hν (by positivity)
    (by rw [hε]; linarith)
  set J := ∫ z : R2, Real.exp (-(ε * ‖z‖)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun z => (Real.exp_pos _).le
  set δ := 1 / (2 * (CG * J + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδL : CG * J * δ ≤ 1 / 2 := by
    rw [hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set W : R2 → ℝ := fun y => β * ‖v y‖ ^ 2 + γ * ‖v y‖ ^ 4 with hW
  have hW0 : ∀ y, 0 ≤ W y := fun y => by rw [hW]; positivity
  -- smallness at infinity
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ y, ρ < ‖y‖ → W y ≤ δ := by
    have h0 : Tendsto v (cocompact R2) (𝓝 0) := by
      have := syn_tendsto_zero (ν := ν) k (𝓕 fun x => nl β γ (v x))
      rwa [← hv.eq] at this
    have h1 : Tendsto W (cocompact R2) (𝓝 0) := by
      have := ((h0.norm.pow 2).const_mul β).add ((h0.norm.pow 4).const_mul γ)
      simpa [hW] using this
    have h2 := h1.eventually (gt_mem_nhds hδ0)
    rw [← Metric.cobounded_eq_cocompact] at h2
    obtain ⟨r, -, hr⟩ := hasBasis_cobounded_norm.eventually_iff.1 h2
    exact ⟨max r 0, le_max_right _ _, fun y hy =>
      (hr (show r ≤ ‖y‖ from (le_max_left _ _).trans hy.le)).le⟩
  set W₀ := β * B ^ 2 + γ * B ^ 4 with hW₀
  have hW₀0 : 0 ≤ W₀ := by positivity
  have hWW : ∀ y, W y ≤ W₀ := fun y => by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hvB y) 2
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (hvB y) 4
    exact add_le_add (mul_le_mul_of_nonneg_left h2 hβ) (mul_le_mul_of_nonneg_left h4 hγ)
  set K := W₀ * (Real.exp (ε * ρ) * B) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨ε, hε0, 2 * (CG * J * K), by positivity, fun x₀ => ?_⟩
  set R := ‖x₀‖ with hR
  have hR0 : 0 ≤ R := norm_nonneg _
  set w : R2 → ℝ := fun x => Real.exp (ε * min ‖x‖ R) with hw
  have hwpos : ∀ x, 0 < w x := fun x => Real.exp_pos _
  have hwxy : ∀ x y, w x ≤ w y * Real.exp (ε * ‖x - y‖) := by
    intro x y
    rw [hw, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hε0.le
    have h1 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
      calc ‖x‖ = ‖y + (x - y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rcases le_total ‖y‖ R with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans h1
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith [norm_nonneg (x - y)])
  have hbdd : BddAbove (range fun x => w x * ‖v x‖) := by
    refine ⟨Real.exp (ε * R) * B, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hε0.le))
      (hvB x) (norm_nonneg _) (Real.exp_pos _).le
  set S := ⨆ x, w x * ‖v x‖ with hS
  have hSx : ∀ x, w x * ‖v x‖ ≤ S := fun x => le_ciSup hbdd x
  have hS0 : 0 ≤ S := (mul_nonneg (hwpos 0).le (norm_nonneg _)).trans (hSx 0)
  have hsrc : ∀ y, w y * ‖nl β γ (v y)‖ ≤ δ * S + K := by
    intro y
    have h1 : w y * ‖nl β γ (v y)‖ ≤ W y * (w y * ‖v y‖) := by
      have := mul_le_mul_of_nonneg_left (norm_nl_le hβ hγ (v y)) (hwpos y).le
      calc _ ≤ _ := this
        _ = _ := by rw [hW]; ring
    refine h1.trans ?_
    by_cases hy : ρ < ‖y‖
    · have h2 : W y * (w y * ‖v y‖) ≤ δ * S :=
        mul_le_mul (hρ y hy) (hSx y) (mul_nonneg (hwpos y).le (norm_nonneg _)) hδ0.le
      linarith
    · have hyρ := not_lt.1 hy
      have h2 : w y ≤ Real.exp (ε * ρ) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hyρ) hε0.le)
      have h3 : W y * (w y * ‖v y‖) ≤ K :=
        mul_le_mul (hWW y) (mul_le_mul h2 (hvB y) (norm_nonneg _) (Real.exp_pos _).le)
          (mul_nonneg (hwpos y).le (norm_nonneg _)) hW₀0
      have := mul_nonneg hδ0.le hS0
      linarith
  have hstep : ∀ x, w x * ‖v x‖ ≤ CG * J * (δ * S + K) := by
    intro x
    have hvx : v x = ∫ y, syn k ν (fun _ => 1) (x - y) * nl β γ (v y) := by
      conv_lhs => rw [hv.eq]
      exact syn_fourier_eq_conv k hν (hv.source_integrable hβ hγ) x
    have hE : Integrable fun y : R2 => Real.exp (-(ε * ‖x - y‖)) :=
      (integrable_exp_neg hε0).comp_sub_left x
    have h1 : ‖(w x : ℂ) * v x‖ ≤ ∫ y, CG * (δ * S + K) * Real.exp (-(ε * ‖x - y‖)) := by
      rw [hvx, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hE.const_mul _) (Eventually.of_forall fun y => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwpos x).le]
      have h2 := hG (x - y)
      have h3 := hwxy x y
      have h4 := hsrc y
      have h5 : 0 ≤ ‖nl β γ (v y)‖ := norm_nonneg _
      calc w x * (‖syn k ν (fun _ => 1) (x - y)‖ * ‖nl β γ (v y)‖)
          ≤ (w y * Real.exp (ε * ‖x - y‖)) *
            ((CG * Real.exp (-(2 * ε * ‖x - y‖))) * ‖nl β γ (v y)‖) :=
            mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 h5) (by positivity)
              (mul_nonneg (hwpos y).le (Real.exp_pos _).le)
        _ = CG * (w y * ‖nl β γ (v y)‖) *
            (Real.exp (ε * ‖x - y‖) * Real.exp (-(2 * ε * ‖x - y‖))) := by ring
        _ = CG * (w y * ‖nl β γ (v y)‖) * Real.exp (-(ε * ‖x - y‖)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hCG)
            (Real.exp_pos _).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwpos x).le, integral_const_mul,
      integral_sub_left_eq_self (fun z : R2 => Real.exp (-(ε * ‖z‖))) volume x] at h1
    calc _ ≤ _ := h1
      _ = _ := by rw [← hJ]; ring
  have hSle : S ≤ CG * J * (δ * S + K) := ciSup_le hstep
  have hSfin : S ≤ 2 * (CG * J * K) := by
    have : CG * J * δ * S ≤ 1 / 2 * S := mul_le_mul_of_nonneg_right hδL hS0
    nlinarith
  have hx := hSx x₀
  have hwx : w x₀ = Real.exp (ε * ‖x₀‖) := by rw [hw]; simp only [← hR, min_self]
  rw [hwx] at hx
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hx.trans hSfin

/-! ### Bootstrap -/

theorem IsProfile.source_dec (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hv : IsProfile β γ k ν v) {κ : ℝ}
    (h : Dec v κ) : Dec (fun x => nl β γ (v x)) (3 * κ) := by
  obtain ⟨B, hB, hvB⟩ := hv.bdd
  obtain ⟨C, hC, hvC⟩ := h
  refine ⟨(β + γ * B ^ 2) * C ^ 3, by positivity, fun x => (norm_nl_le hβ hγ _).trans ?_⟩
  have h0 := norm_nonneg (v x)
  have h2 := pow_le_pow_left₀ h0 (hvB x) 2
  have h3 := pow_le_pow_left₀ h0 (hvC x) 3
  have e : (C * Real.exp (-(κ * ‖x‖))) ^ 3 = C ^ 3 * Real.exp (-(3 * κ * ‖x‖)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [e] at h3
  calc _ = (β + γ * ‖v x‖ ^ 2) * ‖v x‖ ^ 3 := by ring
    _ ≤ (β + γ * B ^ 2) * (C ^ 3 * Real.exp (-(3 * κ * ‖x‖))) :=
      mul_le_mul (by linarith [mul_le_mul_of_nonneg_left h2 hγ]) h3 (by positivity) (by positivity)
    _ = _ := by ring

theorem IsProfile.decay_of_van (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hν : 0 < ν)
    (hv : IsProfile β γ k ν v) {κm : ℝ}
    (hV : ∀ κ, κ ≤ κm → Dec (fun x => nl β γ (v x)) κ → Van k ν κ fun x => nl β γ (v x)) :
    ∀ κ, κ < κm → Dec v κ := by
  obtain ⟨ε, hε, h0⟩ := hv.exists_initial_decay hβ hγ hν
  have hstep : ∀ n : ℕ, ∀ κ, κ < κm → κ ≤ 2 ^ n * ε → Dec v κ := by
    intro n
    induction n with
    | zero => intro κ _ h; exact h0.mono (by simpa using h)
    | succ n ih =>
      intro κ hκ h
      rcases le_or_gt κ 0 with hk | hk
      · exact h0.mono (by linarith)
      have h1 : Dec v (κ / 2) := ih _ (by linarith) (by rw [pow_succ] at h; linarith)
      have h2 := hv.source_dec hβ hγ h1
      set τ := min (3 * (κ / 2)) κm with hτ
      have h3 := h2.mono (min_le_left (3 * (κ / 2)) κm)
      have h4 := decay_gain hν h3 hv.source_measurable hk (lt_min (by linarith) hκ)
        (hV τ (min_le_right _ _) h3)
      rwa [← hv.eq] at h4
  intro κ hκ
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (κ / ε) (by norm_num : (1 : ℝ) < 2)
  exact hstep n κ hκ ((div_le_iff₀ hε).1 hn.le)

theorem IsProfile.decay_below_kap (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hν : 0 < ν)
    (hv : IsProfile β γ k ν v) {κ : ℝ} (hκ : κ < kap k ν) : Dec v κ :=
  hv.decay_of_van hβ hγ hν (fun _ h _ => van_of_le_kap hν h _) κ hκ

/-! ### Exclusion of super-exponential decay -/

theorem IsProfile.eq_zero_of_van (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hν : 0 < ν)
    (hv : IsProfile β γ k ν v)
    (hV : ∀ κ, Dec (fun x => nl β γ (v x)) κ → Van k ν κ fun x => nl β γ (v x)) :
    ∀ x, v x = 0 := by
  have h2π : 0 < 2 * Real.pi := by positivity
  have hall : ∀ κ, Dec v κ := fun κ =>
    hv.decay_of_van hβ hγ hν (κm := κ + 1) (fun κ' _ => hV κ') κ (by linarith)
  have hsall : ∀ κ, Dec (fun x => nl β γ (v x)) κ := fun κ => by
    have := hv.source_dec hβ hγ (hall (κ / 3)); rwa [mul_div_cancel₀ κ (by norm_num)] at this
  obtain ⟨C, hC, hCη⟩ := exists_integral_inv_PP_le (k ^ 2) hν
  have hpotI : Integrable fun x => β * ‖v x‖ ^ 2 + γ * ‖v x‖ ^ 4 :=
    (hv.sq.const_mul β).add (hv.quartic_integrable.const_mul γ)
  set Kc := ∫ x, (β * ‖v x‖ ^ 2 + γ * ‖v x‖ ^ 4) with hKc
  have hKc0 : 0 ≤ Kc := integral_nonneg fun x => by positivity
  set η := 2 * (Kc * C) + 1 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < η + 1 := by linarith
  set f : R2 → ℂ := fun x => nl β γ (v x) with hf
  have hfd : Dec f (2 * Real.pi * (η + 1)) := hsall _
  have hκpos : 0 < 2 * Real.pi * (η + 1) := by positivity
  have hm : AEStronglyMeasurable f volume := hv.source_measurable
  have hlt : 2 * Real.pi * η < 2 * Real.pi * (η + 1) := mul_lt_mul_of_pos_left (by linarith) h2π
  set E : R2 → ℝ := fun x => Real.exp (2 * Real.pi * η * l1 0 x) with hE
  have hbdd : BddAbove (range fun x => E x * ‖v x‖) := by
    obtain ⟨D, hD, hvD⟩ := hall (2 * Real.pi * η)
    refine ⟨D, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 : E x ≤ Real.exp (2 * Real.pi * η * ‖x‖) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_l1_le 0 x))
        (by positivity))
    calc E x * ‖v x‖ ≤ Real.exp (2 * Real.pi * η * ‖x‖) *
          (D * Real.exp (-(2 * Real.pi * η * ‖x‖))) :=
          mul_le_mul h1 (hvD x) (norm_nonneg _) (Real.exp_pos _).le
      _ = D * (Real.exp (2 * Real.pi * η * ‖x‖) * Real.exp (-(2 * Real.pi * η * ‖x‖))) := by ring
      _ = D := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  set S := ⨆ x, E x * ‖v x‖ with hS
  have hSx : ∀ x, E x * ‖v x‖ ≤ S := fun x => le_ciSup hbdd x
  have hS0 : 0 ≤ S := (mul_nonneg (Real.exp_pos _).le (norm_nonneg (v 0))).trans (hSx 0)
  have hB' : ∀ t s : ℝ, ‖Lap f 0 (t + η * I) s‖ ≤ Kc * S := by
    intro t s
    have hI := hpotI.mul_const S
    rw [hKc, ← integral_mul_const]
    refine norm_integral_le_of_norm_le hI (Eventually.of_forall fun x => ?_)
    have hk : ‖ker 0 ((t : ℂ) + η * I, (s : ℂ)) x‖ = E x := by
      rw [norm_ker]; simp [hE, mul_assoc]
    rw [norm_mul, hk]
    calc ‖f x‖ * E x ≤ (β * ‖v x‖ ^ 2 + γ * ‖v x‖ ^ 4) * ‖v x‖ * E x :=
          mul_le_mul_of_nonneg_right (norm_nl_le hβ hγ _) (Real.exp_pos _).le
      _ = (β * ‖v x‖ ^ 2 + γ * ‖v x‖ ^ 4) * (E x * ‖v x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hSx x) (by positivity)
  have hbound : ∀ x, E x * ‖v x‖ ≤ Kc * S * (C / η) := by
    intro x
    have hb := tube_bound (k := k) (a := 0) (σ := η + 1) hν hη0 hη1
      (fourier_continuous (hfd.integrable hm hκpos)) (A := fun z s => Lap f 0 z s)
      (fun t s => (Lap_ofReal f 0 t s).symm)
      (B := ∫ x, ‖f x‖ * Real.exp (2 * Real.pi * η * ‖x‖)) ?_ ?_ hB' ?_ x
    · rw [← hv.eq] at hb
      have hE' : E x * Real.exp (-(2 * Real.pi * η * l1 0 x)) = 1 := by
        rw [hE, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h1 := mul_le_mul_of_nonneg_left hb (Real.exp_pos (2 * Real.pi * η * l1 0 x)).le
      refine h1.trans ?_
      rw [← mul_assoc]
      change E x * Real.exp (-(2 * Real.pi * η * l1 0 x)) * _ ≤ _
      rw [hE', one_mul]
      exact mul_le_mul_of_nonneg_left (hCη η hη0) (mul_nonneg hKc0 hS0)
    · intro s z hz
      refine (differentiableAt_Lap_comp hfd hm hκpos (α := fun z => z) (β := fun _ => (s : ℂ))
        differentiableAt_id (differentiableAt_const _) ?_).differentiableWithinAt
      have h1 : 2 * Real.pi * |z.im| < 2 * Real.pi * (η + 1) :=
        mul_lt_mul_of_pos_left (show |z.im| < η + 1 from hz) h2π
      have h2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
      rw [mul_pow, sq_abs] at h2
      simpa using h2
    · intro s z h0 h1
      refine norm_Lap_le hfd hm hη0.le hlt ?_
      simpa using pow_le_pow_left₀ h0 h1 2
    · intro s z hz hP
      exact hV _ hfd 0 z s (mul_lt_mul_of_pos_left hz h2π) hP
  have hSle : S ≤ Kc * S * (C / η) := ciSup_le hbound
  have hq : Kc * C / η ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hη0 (by norm_num)]; rw [hη]; linarith
  have hS1 : S ≤ 1 / 2 * S := by
    calc S ≤ _ := hSle
      _ = Kc * C / η * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hq hS0
  have hSz : S = 0 := by linarith
  intro x
  have h1 := hSx x
  rw [hSz] at h1
  have h2 : ‖v x‖ ≤ 0 := by
    by_contra! h
    exact absurd h1 (not_le.2 (mul_pos (Real.exp_pos _) h))
  exact norm_le_zero_iff.1 h2

end ReyesMath.GC16Tube
