import MathProofs.GC03Stage

/-!
# The stage theorem: no bounded solution from the explicit profile
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 800000 in
/-- **The frame of the argument.**  A horizon `T` and a test function `W`, constant along the flow of the
ordinary differential equation, such that no function with homogeneous bound `M` can be reached from the
profile at a time in `[T/2,T]` with a small change of `∫ W`. -/
theorem stage_frame [NeZero d] {σ M : ℝ} (hM : 0 ≤ M) (h1σ : 1 ≤ σ) (hσ : 2 * σ < d) {γ s : ℝ}
    (hγ : γ ≠ 0) (hs : 1 < s) :
    ∃ (T e : ℝ) (W : ℝ × Rd × ℂ → ℝ), 0 < T ∧ 0 < e ∧ ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      (∀ t x z, 2 ≤ ‖x‖ → W (t, x, z) = 0) ∧
      (∀ r, ∀ t ∈ Icc 0 T, ∀ x z, fderiv ℝ W (t, x, z) (1, 0, -I * Fnl 0 γ r s z) = 0) ∧
      ∀ t ∈ Icc (T / 2) T, ∀ v₀ v : L2 d, Hom σ M v →
        ∫ x in Metric.ball (0 : Rd) 2, ‖v₀ x - (aff x : ℂ)‖ ^ 2 ≤ e →
        |(∫ x, W (t, x, v x)) - ∫ x, W (0, x, v₀ x)| ≤ e → False := by
  have hL := ℓs_ge s
  have hL0 : 0 < ℓs s := by linarith
  have hL2 : 1 ≤ ℓs s ^ 2 := one_le_pow₀ hL
  have hγ0 : 0 < |γ| := abs_pos.2 hγ
  have hs0 : 0 < s - 1 := by linarith
  obtain ⟨V, hV⟩ : ∃ V, V = volume.real (Metric.ball (0 : Rd) (1 / 2)) := ⟨_, rfl⟩
  have hV0 : 0 < V := by
    rw [hV]; exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 2 * V * ((lowc d 1 σ + M) / 2) ^ 2 + 2 * M := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (16 * ℓs s ^ 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨h, hh⟩ : ∃ h, h = min (1 / (4 * ℓs s ^ 2)) (Real.sqrt (c ^ 2 * V / (4 * (Λ + 1)))) := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; exact lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))
  have hh1 : h ≤ 1 / (4 * ℓs s ^ 2) := hh ▸ min_le_left _ _
  have hh2 : h ^ 2 * Λ ≤ c ^ 2 * V / 4 := by
    have h1 : h ^ 2 ≤ c ^ 2 * V / (4 * (Λ + 1)) := by
      rw [← Real.sq_sqrt (show 0 ≤ c ^ 2 * V / (4 * (Λ + 1)) by positivity)]
      exact pow_le_pow_left₀ hh0.le (hh ▸ min_le_right _ _) 2
    have h2 : h ^ 2 * Λ ≤ c ^ 2 * V / (4 * (Λ + 1)) * (Λ + 1) :=
      mul_le_mul h1 (by linarith) hΛ0 (by positivity)
    refine h2.trans (le_of_eq ?_)
    field_simp
  obtain ⟨T, hT⟩ : ∃ T, T = 8 / (|γ| * ((s - 1) * ℓs s) * h) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hhT : |γ| * T * ((s - 1) * ℓs s) * (h / 8) = 1 := by rw [hT]; field_simp
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 / (64 * ℓs s ^ 2) / (1 + 2 * (|γ| * T * ((s - 1) * ℓs s))) := ⟨_, rfl⟩
  have hden : 0 < 1 + 2 * (|γ| * T * ((s - 1) * ℓs s)) := by positivity
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ * (1 + 2 * (|γ| * T * ((s - 1) * ℓs s))) = 1 / (64 * ℓs s ^ 2) := by
    rw [hρ, div_mul_cancel₀ _ hden.ne']
  have hρ2 : ρ ≤ 1 / 16 := by
    have h1 : 1 / (64 * ℓs s ^ 2) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 0 ≤ ρ * (2 * (|γ| * T * ((s - 1) * ℓs s))) := by positivity
    rw [mul_add, mul_one] at hρ1
    linarith
  let κ : ContDiffBump (0 : ℝ) := ⟨T + 1, T + 2, by linarith, by linarith⟩
  let χ : ContDiffBump (0 : Rd) := ⟨1, 2, one_pos, one_lt_two⟩
  let θ : ContDiffBump (0 : ℂ) := ⟨ρ / 2, ρ, by linarith, by linarith⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + 1 / (ρ / 2) ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  refine ⟨T, V / (4 * N), WW γ s κ χ θ, hT0, by positivity, WW_smooth γ s κ χ θ, WW_cs γ s κ χ θ rfl hρ2,
    fun t x z hx => ?_, fun r t ht x z => WW_ode rfl hρ2 (by
      show |t| < T + 1
      rw [abs_of_nonneg ht.1]; linarith [ht.2]) x z, fun t ht v₀ v h4 hv₀ h3 => ?_⟩
  · have : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
    rw [WW]; simp only; rw [this]; ring
  obtain ⟨ε, hε⟩ : ∃ ε, ε = V / (4 * N) := ⟨_, rfl⟩
  rw [← hε] at hv₀ h3
  have hε2 : ε * N = V / 4 := by rw [hε]; field_simp
  have hsub : Icc (T / 2) T ⊆ Icc 0 T := Icc_subset_Icc_left (by linarith)
  have ht0 : |t| ≤ T + 1 := by rw [abs_of_nonneg (hsub ht).1]; linarith [ht.2]
  obtain ⟨i1, e1⟩ := QQ_int (γ := γ) (s := s) (κ := κ) (χ := χ) (θ := θ) ht0 v
  obtain ⟨i0, e0⟩ := QQ_int (γ := γ) (s := s) (κ := κ) (χ := χ) (θ := θ) (t := 0)
    (by rw [abs_zero]; show 0 ≤ T + 1; linarith) v₀
  have h5 := QQ_zero (γ := γ) (s := s) (χ := χ) (θ := θ) rfl v₀ i0
  have h6 := stage_gap h1σ hσ hs (χ := χ) (θ := θ) rfl hρ2 hT0 ht hh0 hh1 hhT hρ1.le h4 i1
  rw [← hV, ← hΛ, ← hc] at h6
  rw [e1, e0] at h3
  have h7 : 1 / θ.rIn ^ 2 * ∫ x in Metric.ball (0 : Rd) 2, ‖v₀ x - (aff x : ℂ)‖ ^ 2 ≤ 1 / (ρ / 2) ^ 2 * ε :=
    mul_le_mul_of_nonneg_left hv₀ (by positivity)
  have h8 : ∫ x, QQ γ s χ θ t v x ≤ V / 4 := by
    have a1 := (abs_le.1 h3).1
    have a3 : ε * N = ε + 1 / (ρ / 2) ^ 2 * ε := by rw [hN]; ring
    linarith
  have h9 : c ^ 2 * (V / 2) ≤ c ^ 2 * (V - 2 * ∫ x, QQ γ s χ θ t v x) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h10 : 0 < c ^ 2 * V := by positivity
  linarith

variable (d) in
/-- The stage property: no solution of the rescaled equation from the explicit profile keeps a
homogeneous `H^σ` bound on a long time interval. -/
def StageProp [NeZero d] (p : ℕ) (σ γ r s : ℝ) : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ∀ (δ β : ℝ) (v₀ : L2 d) (v : ℝ → L2 d), 0 ≤ δ → δ ≤ ε →
    |β| ≤ ε → ∫ x in Metric.ball (0 : Rd) 3, ‖v₀ x - (aff x : ℂ)‖ ^ 2 ≤ ε →
      DistSol p δ β γ r s T v₀ v → (∀ᵐ t ∂(volume.restrict (Icc 0 T)), Hom σ M (v t)) → False

/-- It is enough to control `∫ W` at almost every time. -/
theorem exists_late {T : ℝ} (hT : 0 < T) {P : ℝ → Prop} (h : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), P t) :
    ∃ t ∈ Icc (T / 2) T, P t := by
  have hsub : Icc (T / 2) T ⊆ Icc 0 T := Icc_subset_Icc_left (by linarith)
  have hne : (ae (volume.restrict (Icc (T / 2) T))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]
    linarith
  obtain ⟨t, h1, ht⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub h).and
    (ae_restrict_mem measurableSet_Icc)).exists
  exact ⟨t, ht, h1⟩

/-- **The stage theorem for `2p - 1 ≤ σ`.** -/
theorem stage [NeZero d] {p : ℕ} {σ : ℝ} (hp : 2 * (p : ℝ) - 1 ≤ σ) (h1σ : 1 ≤ σ)
    (hσ : 2 * σ < d) {γ r s : ℝ} (hγ : γ ≠ 0) (hr : 1 < r) (hrs : r < s) : StageProp d p σ γ r s := by
  intro M hM
  obtain ⟨T, e, W, hT, he, W1, W2, -, W4, W5⟩ := stage_frame hM h1σ hσ hγ (hr.trans hrs)
  obtain ⟨C, hC0, hC⟩ := renormalized W1 W2 hM hp h1σ hσ (γ := γ) hr hrs
  refine ⟨T, min (min 1 e) (e / (2 * C * T + 1)), hT, lt_min (lt_min one_pos he) (by positivity),
    fun δ β v₀ v hδ hδε hβε hv₀ hv hHom => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min 1 e) (e / (2 * C * T + 1)) := ⟨_, rfl⟩
  rw [← hε] at hδε hβε hv₀
  have hε1 : ε ≤ 1 := hε ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ e := hε ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε * (2 * C * T + 1) ≤ e := by
    rw [← le_div_iff₀ (by positivity)]; exact hε ▸ min_le_right _ _
  have hε0 : 0 ≤ ε := hδ.trans hδε
  have h1 := hC δ β T v₀ v hT.le hδ (hδε.trans hε1) (hβε.trans hε1) (W4 r) hv hHom
  obtain ⟨t, ht, h2, h3⟩ := exists_late hT (h1.and hHom)
  refine W5 t ht v₀ (v t) h3 ?_ (h2.trans ?_)
  · exact (setIntegral_mono_set (aff_intOn v₀ 3) (Eventually.of_forall fun x => sq_nonneg _)
      (Metric.ball_subset_ball (by norm_num)).eventuallyLE).trans (hv₀.trans hε2)
  · have a2 : C * (δ + |β|) * T ≤ C * (2 * ε) * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC0) hT.le
    nlinarith

end ReyesMath.GC03
