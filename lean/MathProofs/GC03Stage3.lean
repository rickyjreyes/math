import MathProofs.GC03Stage2

/-!
# The stage theorem for integer `k ≥ 1` with `(d - 2k) s < 2d`
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

theorem rpow_le_one_add {x a q : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (haq : a ≤ q) : x ^ a ≤ 1 + x ^ q := by
  have h0 : 0 ≤ x ^ q := by positivity
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h ha
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h haq
    linarith

/-- The contribution of the lower-order power. -/
theorem beta_term {β γ r s q : ℝ} (hr : 1 < r) (hrs : r < s) (hsq : s < q) {f : L2 d}
    (hf : ∀ R : ℝ, IntegrableOn (fun x => ‖f x‖ ^ q) (Metric.ball (0 : Rd) R)) {R K η : ℝ} (n : ℕ)
    (hK : ∫ x in Metric.ball (0 : Rd) (R + 1), ‖f x‖ ^ q ≤ K)
    (h1 : IntegrableOn (fun x => ‖mo n (fun y => Fnl 0 γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖)
      (Metric.ball (0 : Rd) R))
    (h2 : ∫ x in Metric.ball (0 : Rd) R, ‖mo n (fun y => Fnl 0 γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖ ≤ η) :
    IntegrableOn (fun x => ‖mo n (fun y => Fnl β γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖)
        (Metric.ball (0 : Rd) R) ∧
      ∫ x in Metric.ball (0 : Rd) R, ‖mo n (fun y => Fnl β γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖ ≤
        η + |β| * (volume.real (Metric.ball (0 : Rd) (R + 1)) + K) := by
  have hs : 1 < s := hr.trans hrs
  have hfin : ∀ R : ℝ, IsFiniteMeasure (volume.restrict (Metric.ball (0 : Rd) R)) := fun R =>
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hls : ∀ R : ℝ, IntegrableOn (fun x => ‖f x‖ ^ s) (Metric.ball (0 : Rd) R) := fun R => by
    have := hfin R
    refine ((integrable_const (1 : ℝ)).add (hf R)).mono' ((Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f).norm).restrict (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact rpow_le_one_add (norm_nonneg _) (by linarith) hsq.le
  have hl : ∀ β : ℝ, LocallyIntegrable (fun y => Fnl β γ r s (f y)) volume := fun β =>
    locInt_of_balls fun R => (Fnl_intOn hr hrs (hls R)).1
  obtain ⟨k, hk⟩ : ∃ k : Rd → ℝ, k = (Metric.ball (0 : Rd) (R + 1)).indicator fun x => 1 + ‖f x‖ ^ q := ⟨_, rfl⟩
  have hkO : IntegrableOn (fun x => 1 + ‖f x‖ ^ q) (Metric.ball (0 : Rd) (R + 1)) := by
    have := hfin (R + 1)
    exact (integrable_const (1 : ℝ)).add (hf (R + 1))
  have hki : Integrable k := hk ▸ locInt_indicator hkO
  have hk0 : ∀ x, 0 ≤ k x := fun x => hk ▸ indicator_nonneg (fun _ _ => by positivity) x
  obtain ⟨m1, m2⟩ := mo_integrable n hki
  have hb : ∀ x ∈ Metric.ball (0 : Rd) R, ‖mo n (fun y => Fnl β γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖ ≤
      ‖mo n (fun y => Fnl 0 γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖ + |β| * mo n k x := by
    intro x hx
    have a1 : mo n (fun y => Fnl β γ r s (f y)) x - mo n (fun y => Fnl 0 γ r s (f y)) x =
        ∫ y, rn n (y - x) • (Fnl β γ r s (f y) - Fnl 0 γ r s (f y)) := by
      simp only [smul_sub]
      rw [integral_sub (mo_slice n (hl β) x) (mo_slice n (hl 0) x)]; rfl
    have a2 : ‖mo n (fun y => Fnl β γ r s (f y)) x - mo n (fun y => Fnl 0 γ r s (f y)) x‖ ≤ |β| * mo n k x := by
      rw [a1, mo, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((mo_slice n hki.locallyIntegrable x).const_mul _)
        (Eventually.of_forall fun y => ?_)
      rw [norm_smul, Real.norm_of_nonneg (rn_nonneg n _), smul_eq_mul, mul_left_comm]
      by_cases hy : 1 ≤ ‖y - x‖
      · rw [rn_zero n hy]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (rn_nonneg n _)
        have hyB : y ∈ Metric.ball (0 : Rd) (R + 1) := by
          rw [mem_ball_zero_iff] at hx ⊢
          have := norm_add_le (y - x) x
          rw [sub_add_cancel] at this
          linarith [not_le.1 hy]
        rw [hk, indicator_of_mem hyB, Fnl_split, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (f y)) _), mul_assoc,
          pow_pred_mul hr (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left (rpow_le_one_add (norm_nonneg _) (by linarith) (by linarith)) (abs_nonneg β)
    have a3 : mo n (fun y => Fnl β γ r s (f y)) x - Fnl 0 γ r s (mo n f x) =
        (mo n (fun y => Fnl 0 γ r s (f y)) x - Fnl 0 γ r s (mo n f x)) +
          (mo n (fun y => Fnl β γ r s (f y)) x - mo n (fun y => Fnl 0 γ r s (f y)) x) := by ring
    rw [a3]
    exact (norm_add_le _ _).trans (by linarith)
  have i1 : IntegrableOn (fun x => ‖mo n (fun y => Fnl 0 γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖ +
      |β| * mo n k x) (Metric.ball (0 : Rd) R) := h1.add (m1.integrableOn.const_mul _)
  have i2 : IntegrableOn (fun x => ‖mo n (fun y => Fnl β γ r s (f y)) x - Fnl 0 γ r s (mo n f x)‖)
      (Metric.ball (0 : Rd) R) := by
    refine i1.mono' ((mo_smooth n (hl β)).continuous.sub ((continuous_Fnl hr hs).comp
      (mo_smooth n (locInt_L2 f)).continuous)).norm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => ?_))
    rw [norm_norm]; exact hb x hx
  refine ⟨i2, (setIntegral_mono_on i2 i1 measurableSet_ball hb).trans ?_⟩
  rw [integral_add h1 (m1.integrableOn.const_mul _), integral_const_mul]
  have b2 := setIntegral_le_integral (s := Metric.ball (0 : Rd) R) m1
    (Eventually.of_forall fun x => integral_nonneg fun y => mul_nonneg (rn_nonneg n _) (hk0 y))
  have b3 : ∫ x, k x ≤ volume.real (Metric.ball (0 : Rd) (R + 1)) + K := by
    have := hfin (R + 1)
    have k2 : IntegrableOn (fun _ => (1 : ℝ)) (Metric.ball (0 : Rd) (R + 1)) := integrable_const 1
    rw [hk, integral_indicator measurableSet_ball, integral_add k2 (hf (R + 1)), setIntegral_const,
      smul_eq_mul, mul_one]
    linarith
  rw [m2] at b2
  exact add_le_add h2 (mul_le_mul_of_nonneg_left (b2.trans b3) (abs_nonneg β))

/-- A uniform bound of the dispersive term at a fixed scale. -/
theorem form_rx_bound [NeZero d] {p : ℕ} {σ M : ℝ} (hσ0 : 0 ≤ σ) (hσ : 2 * σ < d) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : L2 d, Hom σ M f → ∀ x, ‖form p f (toL2 (rx n x))‖ ≤ A := by
  obtain ⟨A, hA⟩ : ∃ A, A = (∫ x : Rd, ‖r0 n x‖) * ((lowc d (2 * p) σ + M) / 2) +
    (M + ∫ ξ : Rd, (freq ξ ^ (2 * p)) ^ 2 * ‖fS (r0 n) ξ‖ ^ 2) / 2 := ⟨_, rfl⟩
  refine ⟨|A|, abs_nonneg _, fun f hf x => ?_⟩
  obtain ⟨i0, b0⟩ := form_hom0 (p := p) hσ0 hσ hf (r0 n)
  have := (norm_form_rx_le n f x i0).trans b0
  rw [← hA] at this
  exact this.trans (le_abs_self A)

/-- From a bound of the rate to a bound of the change. -/
theorem change_le {T S : ℝ} (hS0 : 0 ≤ S) {J X : ℝ → ℝ} {X₀ : ℝ}
    (hJb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), |J t| ≤ S)
    (hJ3 : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), X t - X₀ = ∫ s in Ioc 0 t, J s) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), |X t - X₀| ≤ S * T := by
  have hmem : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  filter_upwards [hJ3, hmem] with t a1 a2
  have hsub : Ioc 0 t ⊆ Icc 0 T := fun x hx => ⟨hx.1.le, hx.2.trans a2.2⟩
  rw [a1, ← Real.norm_eq_abs]
  have h1 := norm_setIntegral_le_of_norm_le_const_ae' (μ := volume) (s := Ioc 0 t) (f := J) (C := S)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    (by
      have := (ae_restrict_iff' measurableSet_Icc).1 hJb
      filter_upwards [this] with x hx hx'
      exact hx (hsub hx'))
  refine h1.trans ?_
  rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal a2.1]
  exact mul_le_mul_of_nonneg_left a2.2 hS0

/-- The arithmetic of the last step. -/
theorem final_arith {K₁ T K A VR Cβ η ε δ b V₃ x₂ e S X X' Y Y' Z₁ Z₂ : ℝ} (hK₁ : 0 ≤ K₁) (hT : 0 ≤ T)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hVR : 0 ≤ VR) (hCβ : 0 ≤ Cβ) (hS : S = K * (δ * A * VR + (η + b * Cβ)))
    (hδ : δ ≤ ε) (hb : b ≤ ε) (hηe : (K₁ + T * K) * η ≤ e / 4) (hnV : K₁ * x₂ ≤ e / 4)
    (hεa : T * K * (ε * (A * VR + Cβ)) ≤ e / 4) (hεb : K₁ * (√ε * (V₃ + 1)) ≤ e / 4)
    (e1 : |X' - X| ≤ K₁ * Z₁) (c2 : Z₁ ≤ η) (e2 : |Y' - Y| ≤ K₁ * Z₂) (d2 : Z₂ ≤ √ε * (V₃ + 1) + x₂)
    (h1 : |X' - Y'| ≤ S * T) : |X - Y| ≤ e := by
  have e3 := mul_le_mul_of_nonneg_left c2 hK₁
  have e4 := mul_le_mul_of_nonneg_left d2 hK₁
  have hKT : 0 ≤ K * T := mul_nonneg hK hT
  have h3 : K * T * (δ * (A * VR)) ≤ K * T * (ε * (A * VR)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ (mul_nonneg hA hVR)) hKT
  have h4 : K * T * (b * Cβ) ≤ K * T * (ε * Cβ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hCβ) hKT
  have e5 : S * T ≤ T * K * η + T * K * (ε * (A * VR + Cβ)) := by
    have e6 : S * T = K * T * (δ * (A * VR)) + T * K * η + K * T * (b * Cβ) := by rw [hS]; ring
    have e7 : T * K * (ε * (A * VR + Cβ)) = K * T * (ε * (A * VR)) + K * T * (ε * Cβ) := by ring
    linarith
  rw [mul_add] at e4
  rw [add_mul] at hηe
  have t1 := abs_sub_abs_le_abs_sub (X - Y) 0
  have t2 : X - Y = -(X' - X) + (X' - Y') + (Y' - Y) := by ring
  rw [t2]
  refine (abs_add_le _ _).trans ?_
  have t3 := abs_add_le (-(X' - X)) (X' - Y')
  rw [abs_neg] at t3
  linarith

set_option maxHeartbeats 1000000 in
/-- **The stage theorem at integer order `k` with `(d - 2k) s < 2d`.** -/
theorem stage_low [NeZero d] {p k : ℕ} (hk : 1 ≤ k) (hkd : 2 * (k : ℝ) < d) {γ r s : ℝ} (hγ : γ ≠ 0)
    (hr : 1 < r) (hrs : r < s) (hs2 : ((d : ℝ) - 2 * k) * s < 2 * d) : StageProp d p k γ r s := by
  intro M hM
  have hs : 1 < s := hr.trans hrs
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdk : 0 < (d : ℝ) - 2 * k := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * d / (d - 2 * k) := ⟨_, rfl⟩
  have hqe : ((d : ℝ) - 2 * k) * q = 2 * d := by rw [hq]; field_simp
  have hsq : s < q := by
    rw [hq, lt_div_iff₀ hdk]; linarith
  have hq2 : 2 < q := by
    rw [hq, lt_div_iff₀ hdk]; linarith
  have hqs : ((d : ℝ) - 2 * k) * (q - 2) ≤ 4 * k := by rw [mul_sub, hqe]; linarith
  obtain ⟨T, e, W, hT, he, W1, W2, W3, W4, W5⟩ := stage_frame hM hk1 hkd hγ hs
  obtain ⟨K₁, hK₁⟩ := ContDiff.lipschitzWith_of_hasCompactSupport W2 W1 (by simp)
  obtain ⟨K', hK'⟩ := W1.continuous.bounded_above_of_compact_support W2
  have hLip : ∀ P Q, |W P - W Q| ≤ (K₁ : ℝ) * ‖P - Q‖ := fun P Q => by
    have := hK₁.dist_le_mul P Q
    rwa [Real.dist_eq, dist_eq_norm] at this
  have hK₁0 : (0 : ℝ) ≤ K₁ := K₁.2
  obtain ⟨R, hR0, hR⟩ := W_radius W2
  obtain ⟨K, hK0, hKa, -, -, -⟩ := W_const W1 W2 r hr
  obtain ⟨K₀, hK₀0, hK₀⟩ := hom_local_power hk hkd hq2 hqs hM (R + 1)
  have hloc : ∀ f : L2 d, Hom (k : ℝ) M f → ∀ R : ℝ, IntegrableOn (fun x => ‖f x‖ ^ q) (Metric.ball (0 : Rd) R) :=
    fun f hf R => by
      obtain ⟨_, -, h⟩ := hom_local_power hk hkd hq2 hqs hM R
      exact (h f hf).1
  obtain ⟨V₂, hV₂⟩ : ∃ V, V = volume.real (Metric.ball (0 : Rd) 2) := ⟨_, rfl⟩
  obtain ⟨V₃, hV₃⟩ : ∃ V, V = volume.real (Metric.ball (0 : Rd) 3) := ⟨_, rfl⟩
  obtain ⟨VR, hVR⟩ : ∃ V, V = volume.real (Metric.ball (0 : Rd) R) := ⟨_, rfl⟩
  obtain ⟨Cβ, hCβ⟩ : ∃ C, C = volume.real (Metric.ball (0 : Rd) (R + 1)) + K₀ := ⟨_, rfl⟩
  have hV20 : 0 ≤ V₂ := hV₂ ▸ ENNReal.toReal_nonneg
  have hV30 : 0 ≤ V₃ := hV₃ ▸ ENNReal.toReal_nonneg
  have hVR0 : 0 ≤ VR := hVR ▸ ENNReal.toReal_nonneg
  have hCβ0 : 0 ≤ Cβ := by rw [hCβ]; exact add_nonneg ENNReal.toReal_nonneg hK₀0
  -- the mollification scale
  obtain ⟨η, hη⟩ : ∃ η, η = e / (4 * (K₁ + T * K + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηe : (K₁ + T * K) * η ≤ e / 4 := by
    have : (K₁ + T * K + 1) * η = e / 4 := by rw [hη]; field_simp
    linarith
  obtain ⟨N₁, hN₁⟩ := commutator_small hk hkd (γ := γ) hr hs hsq hq2 hqs hM R hη0
  obtain ⟨N₂, hN₂⟩ := commutator_small hk hkd (γ := γ) hr hs hsq hq2 hqs hM 2 hη0
  obtain ⟨N₃, hN₃⟩ := exists_nat_one_div_lt (show 0 < e / (4 * (K₁ * V₂ + 1)) by positivity)
  obtain ⟨n, hn⟩ : ∃ n, n = max N₁ (max N₂ N₃) := ⟨_, rfl⟩
  have hn1 : N₁ ≤ n := hn ▸ le_max_left _ _
  have hn2 : N₂ ≤ n := hn ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hn3 : N₃ ≤ n := hn ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hnV : K₁ * (V₂ * (1 / ((n : ℝ) + 1))) ≤ e / 4 := by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₃ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : (N₃ : ℝ) ≤ n := by exact_mod_cast hn3
        linarith)
    have h2 := h1.trans hN₃.le
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨A, hA0, hA⟩ := form_rx_bound (d := d) (p := p) (M := M) (by linarith : (0 : ℝ) ≤ k) hkd n
  -- the smallness parameter
  obtain ⟨ε₁, hε₁⟩ : ∃ x, x = e / (4 * (T * K * (A * VR + Cβ) + 1)) := ⟨_, rfl⟩
  obtain ⟨ε₂, hε₂⟩ : ∃ x, x = (e / (4 * (K₁ * (V₃ + 1) + 1))) ^ 2 := ⟨_, rfl⟩
  have hε10 : 0 < ε₁ := by rw [hε₁]; positivity
  have hε20 : 0 < ε₂ := by rw [hε₂]; positivity
  refine ⟨T, min (min 1 e) (min ε₁ ε₂), hT, lt_min (lt_min one_pos he) (lt_min hε10 hε20),
    fun δ β v₀ v hδ hδε hβε hv₀ hv hHom => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min 1 e) (min ε₁ ε₂) := ⟨_, rfl⟩
  rw [← hε] at hδε hβε hv₀
  have hε0 : 0 < ε := hε ▸ lt_min (lt_min one_pos he) (lt_min hε10 hε20)
  have hε1 : ε ≤ 1 := hε ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hεe : ε ≤ e := hε ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hεa : T * K * (ε * (A * VR + Cβ)) ≤ e / 4 := by
    have h1 : ε ≤ ε₁ := hε ▸ (min_le_right _ _).trans (min_le_left _ _)
    have h2 : (T * K * (A * VR + Cβ) + 1) * ε₁ = e / 4 := by rw [hε₁]; field_simp
    have h3 : 0 ≤ T * K * (A * VR + Cβ) := by positivity
    have h4 : ε * (T * K * (A * VR + Cβ)) ≤ ε₁ * (T * K * (A * VR + Cβ)) := mul_le_mul_of_nonneg_right h1 h3
    have h5 : T * K * (ε * (A * VR + Cβ)) = ε * (T * K * (A * VR + Cβ)) := by ring
    rw [h5]; linarith
  have hεb : K₁ * (√ε * (V₃ + 1)) ≤ e / 4 := by
    have h1 : ε ≤ ε₂ := hε ▸ (min_le_right _ _).trans (min_le_right _ _)
    have h2 : √ε ≤ e / (4 * (K₁ * (V₃ + 1) + 1)) := by
      refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
      rw [hε₂, Real.sqrt_sq (by positivity)]
    have h3 : (K₁ * (V₃ + 1) + 1) * (e / (4 * (K₁ * (V₃ + 1) + 1))) = e / 4 := by field_simp
    have h4 : 0 ≤ K₁ * (V₃ + 1) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h2 h4
    have h6 : K₁ * (√ε * (V₃ + 1)) = K₁ * (V₃ + 1) * √ε := by ring
    have h7 : 0 ≤ e / (4 * (K₁ * (V₃ + 1) + 1)) := by positivity
    rw [h6]; linarith
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := mollified_identity W1 W2 (by linarith : (0 : ℝ) ≤ k) hkd hr hrs hT.le hδ
    (hδε.trans hε1) (hβε.trans hε1) hv hHom n
  have hmem : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  obtain ⟨S, hS⟩ : ∃ S, S = K * (δ * A * VR + (η + |β| * Cβ)) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hJb : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), |J t| ≤ S := by
    filter_upwards [hJ2, hHom, hmem] with t a1 a2 a3
    obtain ⟨-, c1, c2⟩ := hN₁ n hn1 (v t) a2
    obtain ⟨d1, d2⟩ := beta_term (β := β) hr hrs hsq (hloc _ a2) n (hK₀ _ a2).2 c1 c2
    rw [a1, hS, hVR, hCβ]
    exact Jn_small hK0 hKa (fun P hP => (hR P hP).2) hδ (W4 r t a3) (hA _ a2) d1 d2
  have hW := change_le hS0 hJb hJ3
  obtain ⟨t, ht, h1, h2⟩ := exists_late hT (hW.and hHom)
  refine W5 t ht v₀ (v t) h2 ?_ ?_
  · refine (setIntegral_mono_set (aff_intOn v₀ 3) (Eventually.of_forall fun x => sq_nonneg _)
      (Metric.ball_subset_ball (by norm_num)).eventuallyLE).trans (hv₀.trans hεe)
  · obtain ⟨⟨c1, c2⟩, -⟩ := hN₂ n hn2 (v t) h2
    obtain ⟨d1, d2⟩ := datum_moll n hε0 hv₀
    rw [← hV₂, ← hV₃] at d2
    have hm : ∀ f : L2 d, AEStronglyMeasurable (mo n f) volume := fun f =>
      (mo_smooth n (locInt_L2 f)).continuous.aestronglyMeasurable
    have e1 := W_lip hLip W1.continuous hK' W3 t (hm (v t)) (Lp.aestronglyMeasurable (v t)) c1
    have e2 := W_lip hLip W1.continuous hK' W3 0 (hm v₀) (Lp.aestronglyMeasurable v₀) d1
    exact final_arith hK₁0 hT.le hK0 hA0 hVR0 hCβ0 hS hδε hβε hηe hnV hεa hεb e1 c2 e2 d2 h1

end ReyesMath.GC03
