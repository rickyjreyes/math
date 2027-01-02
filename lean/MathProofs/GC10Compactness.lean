import MathProofs.GC10Fourier

/-!
# Compactness for `∫ |Δu|² - |u|⁴ + γ |u|⁶` in every dimension

`compactness`: a bounded almost-minimizing sequence whose quartic term does not vanish converges, after
translations, to a minimizer, provided that the infimum at mass `m` is at most `0`.
Everything is done in `H²(ℝ^d) ∩ L⁶(ℝ^d)` for arbitrary `d ≥ 1`; there is no Sobolev embedding in the
proof.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC10
open Sobolev Sobolev.H2 SpectralConc FMult

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- `u ∈ L⁶`. -/
def Six (U : H2 d) : Prop := Integrable fun x => ‖U.val x‖ ^ 6

/-- `∫ |Δu|² - |u|⁴ + γ |u|⁶`. -/
def J (γ : ℝ) (U : H2 d) : ℝ := D U - Q U + γ * S U

theorem meas_pow (U : H2 d) (n : ℕ) :
    AEStronglyMeasurable (fun x => ‖U.val x‖ ^ n) (volume : Measure Rd) :=
  (Lp.aestronglyMeasurable U.val).norm.pow n

theorem Six.four {U : H2 d} (h : Six U) : Integrable fun x => ‖U.val x‖ ^ 4 := by
  refine ((integrable_sq_val U).add h).mono' (meas_pow U 4) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  nlinarith [sq_nonneg (‖U.val x‖ ^ 2 - 1), sq_nonneg ‖U.val x‖]

theorem Six.three {U : H2 d} (h : Six U) : Integrable fun x => ‖U.val x‖ ^ 3 := by
  refine ((integrable_sq_val U).add h.four).mono' (meas_pow U 3) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  nlinarith [sq_nonneg (‖U.val x‖ - 1), sq_nonneg ‖U.val x‖]

theorem M_int (U : H2 d) : M U = ∫ x, ‖U.val x‖ ^ 2 := by rw [M, SpectralConc.norm_sq_L2]

/-- `Q ≤ (M + S) / 2`. -/
theorem Q_le_half {U : H2 d} (h : Six U) : Q U ≤ (M U + S U) / 2 := by
  have h1 : Q U ≤ ∫ x, (1 / 2) * (‖U.val x‖ ^ 2 + ‖U.val x‖ ^ 6) := by
    refine integral_mono h.four (((integrable_sq_val U).add h).const_mul _) fun x => ?_
    simp only
    nlinarith [sq_nonneg (‖U.val x‖ ^ 3 - ‖U.val x‖)]
  rw [integral_const_mul, integral_add (integrable_sq_val U) h, ← M_int] at h1
  rw [S]; linarith

/-! ### Scaling -/

theorem scale_pow (a : ℝ) (ha : 0 < a) {lam : ℝ} (hl : 0 < lam) (U : H2 d) (q : ℕ) :
    ∫ x, ‖(H2.smul (a : ℂ) (dil hl U)).val x‖ ^ (2 * q) =
      a ^ (2 * q) * ((lam ^ d)⁻¹ * (lam ^ d) ^ q) * ∫ x, ‖U.val x‖ ^ (2 * q) := by
  rw [integral_pow_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have h := integral_dil hl U fun t => t ^ q
  simp only [mul_pow, ← pow_mul] at h
  rw [h, integral_const_mul]; ring

theorem six_scale {a : ℝ} {lam : ℝ} (hl : 0 < lam) {U : H2 d} (h : Six U) :
    Six (H2.smul (a : ℂ) (dil hl U)) := by
  have h1 : Integrable fun x : Rd => ‖U.val (lam • x)‖ ^ 6 :=
    (integrable_comp_smul_iff volume (fun x => ‖U.val x‖ ^ 6) hl.ne').2 h
  refine ((h1.const_mul ((lam ^ d) ^ 3)).const_mul (‖(a : ℂ)‖ ^ 6)).congr ?_
  filter_upwards [Lp.coeFn_smul (a : ℂ) (dilL2 hl U.val), coeFn_dilL2 hl U.val] with x e1 e2
  have e3 : ((H2.smul (a : ℂ) (dil hl U)).val : Rd → ℂ) x = (a : ℂ) * dilF lam U.val x := by
    show (((a : ℂ) • dilL2 hl U.val : L2 d) : Rd → ℂ) x = _
    rw [e1, Pi.smul_apply, e2, smul_eq_mul]
  have e4 : ‖dilF lam (U.val : Rd → ℂ) x‖ ^ 6 = (lam ^ d) ^ 3 * ‖U.val (lam • x)‖ ^ 6 := by
    calc _ = (‖dilF lam (U.val : Rd → ℂ) x‖ ^ 2) ^ 3 := by ring
      _ = _ := by rw [norm_dilF_sq hl]; ring
  rw [e3, norm_mul, mul_pow, e4]

/-- Amplitude and length scaling. -/
theorem exists_scale (U : H2 d) {a lam : ℝ} (ha : 0 < a) (hl : 0 < lam) : ∃ V : H2 d,
    M V = a ^ 2 * M U ∧ D V = a ^ 2 * lam ^ 4 * D U ∧ Q V = a ^ 4 * lam ^ d * Q U ∧
      S V = a ^ 6 * (lam ^ d) ^ 2 * S U ∧ (Six U → Six V) := by
  have hn : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hp : 0 < lam ^ d := by positivity
  refine ⟨H2.smul (a : ℂ) (dil hl U), ?_, ?_, ?_, ?_, six_scale hl⟩
  · rw [M_smul, hn, M_dil]
  · rw [D_smul, hn, D_dil, mul_assoc]
  · have h := scale_pow a ha hl U 2
    simp only [Nat.reduceMul] at h
    rw [Q, h, Q]; field_simp
  · have h := scale_pow a ha hl U 3
    simp only [Nat.reduceMul] at h
    rw [S, h, S]; field_simp

/-- Stretching `u(x / s)`: mass, quartic and sextic terms scale like `s ^ d`, `∫ |Δu|²` like `s ^ (d-4)`. -/
theorem exists_stretch (U : H2 d) {s : ℝ} (hs : 0 < s) : ∃ V : H2 d,
    M V = s ^ d * M U ∧ D V = s ^ d * ((s ^ 4)⁻¹ * D U) ∧ Q V = s ^ d * Q U ∧
      S V = s ^ d * S U ∧ (Six U → Six V) := by
  have hp : 0 < s ^ d := by positivity
  have hr : √(s ^ d) ^ 2 = s ^ d := Real.sq_sqrt hp.le
  obtain ⟨V, h1, h2, h3, h4, h5⟩ := exists_scale U (Real.sqrt_pos.2 hp) (inv_pos.2 hs)
  refine ⟨V, by rw [h1, hr], by rw [h2, hr, inv_pow]; ring, ?_, ?_, h5⟩
  · rw [h3, show √(s ^ d) ^ 4 = (√(s ^ d) ^ 2) ^ 2 by ring, hr, inv_pow]; field_simp
  · rw [h4, show √(s ^ d) ^ 6 = (√(s ^ d) ^ 2) ^ 3 by ring, hr, inv_pow]; field_simp

theorem val_zero_of_M {U : H2 d} (h : M U = 0) : U.val = 0 := by
  rw [M] at h; exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)

theorem QS_zero_of_M {U : H2 d} (h : M U = 0) : Q U = 0 ∧ S U = 0 := by
  have h1 : (U.val : Rd → ℂ) =ᵐ[volume] 0 := by rw [val_zero_of_M h]; exact Lp.coeFn_zero _ _ _
  constructor
  · rw [Q, integral_eq_zero_of_ae]; filter_upwards [h1] with x e; rw [e]; simp
  · rw [S, integral_eq_zero_of_ae]; filter_upwards [h1] with x e; rw [e]; simp

theorem D_pos [NeZero d] {U : H2 d} (h : 0 < M U) : 0 < D U := by
  refine lt_of_le_of_ne (sq_nonneg _) fun h0 => h.ne' ?_
  have h1 : U.lap = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0.symm)
  have h2 : fourierL2 U.val = 0 := by
    refine Lp.ext ?_
    have hne : ∀ᵐ ξ ∂(volume : Measure Rd), ξ ≠ 0 := by
      have : Nontrivial Rd := by
        have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
        infer_instance
      exact compl_mem_ae_iff.2 (measure_singleton 0)
    have hz := Lp.coeFn_zero ℂ 2 (volume : Measure Rd)
    filter_upwards [fourier_lap U, hne, hz] with ξ e1 e2 e3
    rw [h1, map_zero, e3, Pi.zero_apply] at e1
    have h3 : (qS ξ : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero, qS]
      have := norm_pos_iff.2 e2
      positivity
    rw [e3, Pi.zero_apply]
    rcases mul_eq_zero.1 e1.symm with h4 | h4
    · exact absurd (neg_eq_zero.1 h4) h3
    · exact h4
  have h3 : U.val = 0 := by
    have := congrArg fourierL2.symm h2
    rwa [LinearIsometryEquiv.symm_apply_apply, map_zero] at this
  rw [M, h3, norm_zero, sq, zero_mul]

theorem exists_root [NeZero d] {θ : ℝ} (hθ : 1 ≤ θ) : ∃ s : ℝ, 1 ≤ s ∧ s ^ d = θ := by
  refine ⟨θ ^ ((d : ℝ)⁻¹), Real.one_le_rpow hθ (by positivity), ?_⟩
  exact Real.rpow_inv_natCast_pow (by linarith) (NeZero.ne d)

/-- Lower bound at smaller mass. -/
theorem lower_of_le [NeZero d] {γ ℓ m : ℝ} (hm : 0 < m)
    (hℓ : ∀ V : H2 d, Six V → M V = m → ℓ ≤ J γ V) {V : H2 d} (hV : Six V) (hMV : M V ≤ m) :
    M V / m * ℓ ≤ J γ V := by
  rcases (M_nonneg V).eq_or_lt with h0 | h0
  · obtain ⟨h1, h2⟩ := QS_zero_of_M h0.symm
    rw [← h0, J, h1, h2, zero_div, zero_mul, mul_zero, sub_zero, add_zero]
    exact sq_nonneg _
  obtain ⟨s, hs1, hs⟩ := exists_root (d := d) (θ := m / M V) ((one_le_div h0).2 hMV)
  have hs0 : 0 < s := by linarith
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := exists_stretch V hs0
  have h1 := hℓ W (w5 hV) (by rw [w1, hs, div_mul_cancel₀ _ h0.ne'])
  have h2 : J γ W ≤ s ^ d * J γ V := by
    rw [J, J, w2, w3, w4]
    have h3 : (s ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs1)
    have h4 : 0 ≤ D V := sq_nonneg _
    have h5 : 0 < s ^ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 h4) h5.le]
  have h3 := h1.trans h2
  rw [hs, div_mul_eq_mul_div, le_div_iff₀ h0] at h3
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  linarith

/-! ### Nonvanishing -/

/-- If the quartic term does not vanish, neither does the low-frequency part. -/
theorem nonvanishing {B q₀ : ℝ} (hB : 0 < B) (hq : 0 < q₀) : ∃ ρ c : ℝ, 0 < c ∧ ∀ U : H2 d, Six U →
    M U ≤ B → D U ≤ B → S U ≤ B → q₀ ≤ Q U → ∃ y, c ≤ ‖low ρ U.val y‖ := by
  obtain ⟨ρ, hρ, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * B ^ 2 ≤ q₀ ^ 2 * ρ ^ 4 := by
    refine ⟨1 + 2 * B ^ 2 / q₀ ^ 2, by positivity, ?_⟩
    have h1 : 0 ≤ 2 * B ^ 2 / q₀ ^ 2 := by positivity
    have h2 : 1 + 2 * B ^ 2 / q₀ ^ 2 ≤ (1 + 2 * B ^ 2 / q₀ ^ 2) ^ 4 :=
      le_self_pow₀ (by linarith) (by norm_num)
    calc 2 * B ^ 2 = q₀ ^ 2 * (2 * B ^ 2 / q₀ ^ 2) := by field_simp
      _ ≤ _ := by gcongr; linarith
  refine ⟨ρ, q₀ / (8 * B), by positivity, fun U hU hM hD hS hQ => ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨c, hc⟩ : ∃ c, c = q₀ / (8 * B) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨v, hv⟩ : ∃ v : L2 d, v = cutF (measurableSet_ball (x := (0 : Rd)) (ε := ρ)) U.val := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : L2 d, w = U.val - v := ⟨_, rfl⟩
  have hw2 : ∫ x, ‖w x‖ ^ 2 ≤ B / ρ ^ 4 := by
    rw [← SpectralConc.norm_sq_L2, hw, hv]
    exact (norm_sub_low_sq hρ U).trans (by gcongr)
  obtain ⟨η, hη⟩ : ∃ η, η = q₀ / (2 * B) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hpt : ∀ᵐ x ∂(volume : Measure Rd), ‖U.val x‖ ^ 4 ≤
      c * ‖U.val x‖ ^ 3 + (η / 2 * ‖U.val x‖ ^ 6 + η⁻¹ / 2 * ‖w x‖ ^ 2) := by
    have h1 := Lp.coeFn_sub U.val v
    rw [← hw] at h1
    have h2 := low_ae ρ U.val
    rw [← hv] at h2
    filter_upwards [h1, h2] with x e1 e2
    have h3 : ‖U.val x‖ ≤ c + ‖w x‖ := by
      have h4 : U.val x = v x + w x := by rw [e1, Pi.sub_apply]; ring
      calc ‖U.val x‖ ≤ ‖v x‖ + ‖w x‖ := by rw [h4]; exact norm_add_le _ _
        _ ≤ _ := by rw [e2, hc]; gcongr; exact (hcon x).le
    have h5 : ‖U.val x‖ ^ 3 * ‖w x‖ ≤ η / 2 * ‖U.val x‖ ^ 6 + η⁻¹ / 2 * ‖w x‖ ^ 2 := by
      have h6 := mul_nonneg (inv_pos.2 hη0).le (sq_nonneg (η * ‖U.val x‖ ^ 3 - ‖w x‖))
      have h7 : η⁻¹ * (η * ‖U.val x‖ ^ 3 - ‖w x‖) ^ 2 =
          η * ‖U.val x‖ ^ 6 - 2 * (‖U.val x‖ ^ 3 * ‖w x‖) + η⁻¹ * ‖w x‖ ^ 2 := by field_simp; ring
      rw [h7] at h6; linarith
    calc ‖U.val x‖ ^ 4 = ‖U.val x‖ ^ 3 * ‖U.val x‖ := by ring
      _ ≤ ‖U.val x‖ ^ 3 * (c + ‖w x‖) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ _ := by rw [mul_add]; linarith
  have i3 := hU.three.const_mul c
  have i6 := hU.const_mul (η / 2)
  have iw := (integrable_norm_sq_L2 w).const_mul (η⁻¹ / 2)
  have h1 : Q U ≤ c * (∫ x, ‖U.val x‖ ^ 3) + (η / 2 * S U + η⁻¹ / 2 * ∫ x, ‖w x‖ ^ 2) := by
    have := integral_mono_ae hU.four (i3.add (i6.add iw)) hpt
    rw [integral_add' i3 (i6.add iw), integral_add' i6 iw, integral_const_mul, integral_const_mul,
      integral_const_mul] at this
    exact this
  have h3 : ∫ x, ‖U.val x‖ ^ 3 ≤ B := by
    have h4 : ∫ x, ‖U.val x‖ ^ 3 ≤ ∫ x, 1 / 2 * (‖U.val x‖ ^ 2 + ‖U.val x‖ ^ 4) := by
      refine integral_mono hU.three (((integrable_sq_val U).add hU.four).const_mul _) fun x => ?_
      simp only
      nlinarith [sq_nonneg (‖U.val x‖ ^ 2 - ‖U.val x‖)]
    rw [integral_const_mul, integral_add (integrable_sq_val U) hU.four, ← M_int] at h4
    have h5 := Q_le_half hU
    rw [Q] at h5
    linarith
  have h6 : c * ∫ x, ‖U.val x‖ ^ 3 ≤ q₀ / 8 := by
    calc _ ≤ c * B := by gcongr
      _ = _ := by rw [hc]; field_simp
  have h7 : η / 2 * S U ≤ q₀ / 4 := by
    calc _ ≤ η / 2 * B := by gcongr
      _ = _ := by rw [hη]; field_simp; ring
  have h8 : η⁻¹ / 2 * ∫ x, ‖w x‖ ^ 2 ≤ q₀ / 2 := by
    have hη1 : 0 < η⁻¹ := inv_pos.2 hη0
    calc _ ≤ η⁻¹ / 2 * (B / ρ ^ 4) := by gcongr
      _ = B ^ 2 / (q₀ * ρ ^ 4) := by rw [hη]; field_simp
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-! ### Local compactness -/

theorem weight_int : Integrable fun x : Rd => (1 + ‖x‖) ^ (-((d : ℝ) + 1)) := by
  refine integrable_one_add_norm ?_
  rw [finrank_euclideanSpace_fin]; linarith

theorem weight_pos (x : Rd) : 0 < (1 + ‖x‖) ^ (-((d : ℝ) + 1)) :=
  Real.rpow_pos_of_pos (by positivity) _

theorem weight_le (x : Rd) : (1 + ‖x‖) ^ (-((d : ℝ) + 1)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])

theorem low_tendsto {V : ℕ → L2 d} (hw : ∀ z, Tendsto (fun n => inner ℂ z (V n)) atTop (𝓝 0))
    (ρ : ℝ) (y : Rd) : Tendsto (fun n => low ρ (V n) y) atTop (𝓝 0) := by
  refine (hw (ContinuousLinearMap.adjoint (transL2 y).toContinuousLinearMap (ker d ρ))).congr fun n => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]; rfl

/-- Weak convergence to zero with bounded `∫ |Δu|²` gives convergence in a weighted `L²` space. -/
theorem weighted_tendsto {V : ℕ → H2 d} {B : ℝ} (hM : ∀ n, M (V n) ≤ B) (hD : ∀ n, D (V n) ≤ B)
    (hw : ∀ z, Tendsto (fun n => inner ℂ z (V n).val) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : Rd, (1 + ‖x‖) ^ (-((d : ℝ) + 1)) * ‖(V n).val x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨g, hg⟩ : ∃ g : Rd → ℝ, g = fun x => (1 + ‖x‖) ^ (-((d : ℝ) + 1)) := ⟨_, rfl⟩
  have hgi : Integrable g := by rw [hg]; exact weight_int
  have hg0 : ∀ x, 0 ≤ g x := fun x => by rw [hg]; exact (weight_pos x).le
  have hg1 : ∀ x, g x ≤ 1 := fun x => by rw [hg]; exact weight_le x
  have hgm : ∀ f : L2 d, Integrable fun x => g x * ‖f x‖ ^ 2 := fun f => by
    refine (integrable_norm_sq_L2 f).mono' (hgi.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).norm.pow 2)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg0 x) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (hg1 x)
  show Tendsto (fun n => ∫ x : Rd, (fun x => (1 + ‖x‖) ^ (-((d : ℝ) + 1))) x * ‖(V n).val x‖ ^ 2) _ _
  rw [← hg]
  have hB : 0 ≤ B := (M_nonneg (V 0)).trans (hM 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ρ, hρ, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * (B / ρ ^ 4) < ε / 2 := by
    refine ⟨1 + 4 * B / ε, by positivity, ?_⟩
    have h1 : 0 ≤ 4 * B / ε := by positivity
    have h2 : 1 + 4 * B / ε ≤ (1 + 4 * B / ε) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : B / (1 + 4 * B / ε) ^ 4 ≤ B / (1 + 4 * B / ε) := by gcongr
    have h4 : B / (1 + 4 * B / ε) < ε / 4 := by
      rw [div_lt_iff₀ (by positivity)]
      have : ε / 4 * (1 + 4 * B / ε) = ε / 4 + B := by field_simp
      linarith
    linarith
  have hlow : Tendsto (fun n => ∫ x, g x * ‖low ρ (V n).val x‖ ^ 2) atTop (𝓝 0) := by
    have h0 : ∫ _x : Rd, (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun x => g x * (‖ker d ρ‖ ^ 2 * B))
      (fun n => hgi.aestronglyMeasurable.mul ((((Lp.aestronglyMeasurable _).congr
        (low_ae ρ (V n).val)).norm).pow 2)) (hgi.mul_const _) (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (hg0 x) (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (hg0 x)
      calc _ ≤ (‖ker d ρ‖ * ‖(V n).val‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_low_le _ _ _) 2
        _ = ‖ker d ρ‖ ^ 2 * M (V n) := by rw [mul_pow, M]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hM n) (sq_nonneg _)
    · have h1 := ((low_tendsto hw ρ x).norm.pow 2).const_mul (g x)
      simpa using h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hlow.const_mul 2) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [mul_zero, dist_zero_right, Real.norm_eq_abs] at h1
  have h2 := (le_abs_self _).trans_lt h1
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun x => mul_nonneg (hg0 x) (sq_nonneg _))]
  obtain ⟨v, hv⟩ : ∃ v : L2 d, v = cutF (measurableSet_ball (x := (0 : Rd)) (ε := ρ)) (V n).val := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w : L2 d, w = (V n).val - v := ⟨_, rfl⟩
  have h3 : ∫ x, g x * ‖(V n).val x‖ ^ 2 ≤ ∫ x, (2 * (g x * ‖v x‖ ^ 2) + 2 * ‖w x‖ ^ 2) := by
    refine integral_mono_ae (hgm _) (((hgm v).const_mul 2).add ((integrable_norm_sq_L2 w).const_mul 2)) ?_
    have e := Lp.coeFn_sub (V n).val v
    rw [← hw'] at e
    filter_upwards [e] with x e1
    have h4 : (V n).val x = v x + w x := by rw [e1, Pi.sub_apply]; ring
    have h5 : ‖(V n).val x‖ ^ 2 ≤ 2 * ‖v x‖ ^ 2 + 2 * ‖w x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v x) (w x)) 2
      rw [← h4] at this
      nlinarith [sq_nonneg (‖v x‖ - ‖w x‖)]
    have h6 := mul_le_mul_of_nonneg_left h5 (hg0 x)
    have h7 : g x * ‖w x‖ ^ 2 ≤ ‖w x‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (hg1 x)
    nlinarith
  rw [integral_add ((hgm v).const_mul 2) ((integrable_norm_sq_L2 w).const_mul 2), integral_const_mul,
    integral_const_mul, ← SpectralConc.norm_sq_L2] at h3
  have h8 : ‖w‖ ^ 2 ≤ B / ρ ^ 4 := by
    rw [hw', hv]; exact (norm_sub_low_sq hρ (V n)).trans (by gcongr; exact hD n)
  have h9 : ∫ x, g x * ‖v x‖ ^ 2 = ∫ x, g x * ‖low ρ (V n).val x‖ ^ 2 := by
    refine integral_congr_ae ?_
    have e := low_ae ρ (V n).val
    rw [← hv] at e
    filter_upwards [e] with x e1
    rw [e1]
  rw [h9] at h3
  linarith

/-- **Local compactness.** -/
theorem ae_subseq {V : ℕ → H2 d} {B : ℝ} (hM : ∀ n, M (V n) ≤ B) (hD : ∀ n, D (V n) ≤ B)
    (hw : ∀ z, Tendsto (fun n => inner ℂ z (V n).val) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂(volume : Measure Rd), Tendsto (fun n => (V (φ n)).val x) atTop (𝓝 0) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Rd → ℝ,
      f = fun n x => (1 + ‖x‖) ^ (-((d : ℝ) + 1)) * ‖(V n).val x‖ ^ 2 := ⟨_, rfl⟩
  have hf0 : ∀ n x, 0 ≤ f n x := fun n x => by rw [hf]; exact mul_nonneg (weight_pos x).le (sq_nonneg _)
  have hfi : ∀ n, Integrable (f n) := fun n => by
    rw [hf]
    refine (integrable_norm_sq_L2 (V n).val).mono' (weight_int.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (V n).val).norm.pow 2)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (weight_pos x).le (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (weight_le x)
  have h1 : Tendsto (fun n => ∫ x, f n x) atTop (𝓝 0) := by
    rw [hf]; exact weighted_tendsto hM hD hw
  have h2 : Tendsto (fun n => eLpNorm (f n - 0) 1 volume) atTop (𝓝 0) := by
    have h3 : ∀ n, eLpNorm (f n - 0) 1 volume = ENNReal.ofReal (∫ x, f n x) := fun n => by
      rw [sub_zero, eLpNorm_one_eq_lintegral_enorm, ofReal_integral_eq_lintegral_ofReal (hfi n)
        (Eventually.of_forall (hf0 n))]
      refine lintegral_congr fun x => ?_
      rw [Real.enorm_eq_ofReal (hf0 n x)]
    simp_rw [h3]
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rwa [ENNReal.ofReal_zero] at this
  obtain ⟨φ, hφ, h4⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (fun n => (hfi n).aestronglyMeasurable) aestronglyMeasurable_zero h2).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [h4] with x hx
  have h5 := hx.const_mul ((1 + ‖x‖) ^ (-((d : ℝ) + 1)))⁻¹
  rw [Pi.zero_apply, mul_zero] at h5
  have h6 : Tendsto (fun n => ‖(V (φ n)).val x‖ ^ 2) atTop (𝓝 0) := by
    refine h5.congr fun n => ?_
    rw [hf]; simp only
    rw [inv_mul_cancel_left₀ (weight_pos x).ne']
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h7 := (Real.continuous_sqrt.tendsto 0).comp h6
  rw [Real.sqrt_zero] at h7
  refine h7.congr fun n => ?_
  rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]

/-! ### Profiles -/

theorem comp_bounds {U : H2 d} {B : ℝ} (hM : M U ≤ B) (hD : D U ≤ B) :
    ‖U.val‖ ≤ √B ∧ ‖U.lap‖ ≤ √B ∧ ∀ i, ‖U.grad i‖ ≤ √B := by
  rw [M] at hM; rw [D] at hD
  refine ⟨Real.le_sqrt_of_sq_le hM, Real.le_sqrt_of_sq_le hD, fun i => Real.le_sqrt_of_sq_le ?_⟩
  have h3 : ‖U.grad i‖ ^ 2 ≤ K U :=
    Finset.single_le_sum (f := fun j => ‖U.grad j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h4 := K_le U
  nlinarith [sq_nonneg (‖U.val‖ - ‖U.lap‖)]

theorem weak_profile {w : ℕ → H2 d} {B : ℝ} (hM : ∀ n, M (w n) ≤ B) (hD : ∀ n, D (w n) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : H2 d,
      (∀ z, Tendsto (fun n => inner ℂ z (w (φ n)).val) atTop (𝓝 (inner ℂ z U.val))) ∧
      (∀ z, Tendsto (fun n => inner ℂ z (w (φ n)).lap) atTop (𝓝 (inner ℂ z U.lap))) := by
  have hbd : ∀ n o, ‖comp3 (w n).val (w n).lap (w n).grad o‖ ≤ √B := by
    intro n o
    obtain ⟨h1, h2, h3⟩ := comp_bounds (hM n) (hD n)
    rcases o with _ | _ | i
    · exact h1
    · exact h2
    · exact h3 i
  obtain ⟨φ, hφ, Y, hY⟩ := WeakCompact.exists_weak_subseq
    (fun n => comp3 (w n).val (w n).lap (w n).grad) hbd
  obtain ⟨U, hU0, hU1, hU2⟩ := exists_weak_limit (fun n => w (φ n)) (u := Y none)
    (l := Y (some none)) (g := fun i => Y (some (some i))) (fun z => hY none z)
    (fun i z => hY (some (some i)) z) (fun z => hY (some none) z)
  exact ⟨φ, hφ, U, fun z => by rw [hU0]; exact hY none z, fun z => by rw [hU2]; exact hY (some none) z⟩

theorem sub_val_ae (W U : H2 d) : ∀ᵐ x ∂(volume : Measure Rd),
    (H2.sub W U).val x + U.val x = W.val x := by
  filter_upwards [Lp.coeFn_sub W.val U.val] with x hx
  simp only [H2.sub]
  rw [hx, Pi.sub_apply, sub_add_cancel]

/-- Fatou. -/
theorem six_of_ae {W : ℕ → H2 d} {U : H2 d} {B : ℝ} (hS : ∀ n, S (W n) ≤ B) (h6 : ∀ n, Six (W n))
    (h : ∀ᵐ x ∂(volume : Measure Rd), Tendsto (fun n => (W n).val x) atTop (𝓝 (U.val x))) : Six U := by
  refine ⟨meas_pow U 6, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)]
  have h1 : ∫⁻ x, ENNReal.ofReal (‖U.val x‖ ^ 6) ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖(W n).val x‖ ^ 6)) atTop := by
    have h2 : ∫⁻ x, ENNReal.ofReal (‖U.val x‖ ^ 6) =
        ∫⁻ x, liminf (fun n => ENNReal.ofReal (‖(W n).val x‖ ^ 6)) atTop := by
      refine lintegral_congr_ae ?_
      filter_upwards [h] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (hx.norm.pow 6)).liminf_eq.symm
    rw [h2]
    exact lintegral_liminf_le' fun n => (meas_pow (W n) 6).aemeasurable.ennreal_ofReal
  have h3 : ∀ n, ∫⁻ x, ENNReal.ofReal (‖(W n).val x‖ ^ 6) ≤ ENNReal.ofReal B := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (h6 n) (Eventually.of_forall fun x => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hS n)
  refine lt_of_le_of_lt (h1.trans (?_ : _ ≤ ENNReal.ofReal B)) ENNReal.ofReal_lt_top
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (h3 n)

theorem six_sub {W U : H2 d} (hW : Six W) (hU : Six U) : Six (H2.sub W U) ∧
    S (H2.sub W U) ≤ 32 * (S W + S U) := by
  have hpt : ∀ᵐ x ∂(volume : Measure Rd), ‖(H2.sub W U).val x‖ ^ 6 ≤
      32 * (‖W.val x‖ ^ 6 + ‖U.val x‖ ^ 6) := by
    filter_upwards [Lp.coeFn_sub W.val U.val] with x hx
    simp only [H2.sub]
    rw [hx, Pi.sub_apply]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (W.val x) (U.val x)) 6
    have h2 := add_pow_le (norm_nonneg (W.val x)) (norm_nonneg (U.val x)) 6
    norm_num at h2
    exact h1.trans h2
  have hi : Integrable fun x => 32 * (‖W.val x‖ ^ 6 + ‖U.val x‖ ^ 6) := (Integrable.add hW hU).const_mul _
  have h6 : Six (H2.sub W U) := by
    refine hi.mono' (meas_pow _ 6) ?_
    filter_upwards [hpt] with x hx
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨h6, ?_⟩
  have := integral_mono_ae h6 hi hpt
  rw [integral_const_mul, integral_add hW hU] at this
  exact this

theorem weak_sub {W : ℕ → L2 d} {U : L2 d}
    (h : ∀ z, Tendsto (fun n => inner ℂ z (W n)) atTop (𝓝 (inner ℂ z U))) (z : L2 d) :
    Tendsto (fun n => inner ℂ z (W n - U)) atTop (𝓝 0) := by
  have := (h z).sub_const (inner ℂ z U)
  rw [sub_self] at this
  exact this.congr fun n => by rw [inner_sub_right]

/-- **Extraction of a nonzero profile and splitting of all four terms.** -/
theorem extract {B q₀ : ℝ} (hB : 0 < B) (hq : 0 < q₀) {u : ℕ → H2 d} (h6 : ∀ n, Six (u n))
    (hM : ∀ n, M (u n) ≤ B) (hD : ∀ n, D (u n) ≤ B) (hS : ∀ n, S (u n) ≤ B) (hQ : ∀ n, q₀ ≤ Q (u n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : H2 d, ∃ w : ℕ → H2 d, Six U ∧ (∀ n, Six (w n)) ∧ 0 < M U ∧
      Tendsto (fun n => M (u (φ n)) - M U - M (w n)) atTop (𝓝 0) ∧
      Tendsto (fun n => D (u (φ n)) - D U - D (w n)) atTop (𝓝 0) ∧
      Tendsto (fun n => Q (u (φ n)) - Q (w n) - Q U) atTop (𝓝 0) ∧
      Tendsto (fun n => S (u (φ n)) - S (w n) - S U) atTop (𝓝 0) := by
  obtain ⟨ρ, c, hc, hnv⟩ := nonvanishing (d := d) hB hq
  choose y hy using fun n => hnv (u n) (h6 n) (hM n) (hD n) (hS n) (hQ n)
  obtain ⟨v, hv⟩ : ∃ v : ℕ → H2 d, v = fun n => translate (y n) (u n) := ⟨_, rfl⟩
  have vM : ∀ n, M (v n) = M (u n) := fun n => by rw [hv]; exact M_translate _ _
  have vD : ∀ n, D (v n) = D (u n) := fun n => by rw [hv]; exact D_translate _ _
  have vQ : ∀ n, Q (v n) = Q (u n) := fun n => by rw [hv]; exact Q_translate _ _
  have vS : ∀ n, S (v n) = S (u n) := fun n => by rw [hv]; exact S_translate _ _
  have v6 : ∀ n, Six (v n) := fun n => by
    rw [hv]
    refine ((mp_add_right (y n)).integrable_comp_of_integrable (h6 n)).congr ?_
    filter_upwards [coeFn_transL2 (y n) (u n).val] with x e
    show _ = ‖(transL2 (y n) (u n).val : Rd → ℂ) x‖ ^ 6
    rw [e]; rfl
  obtain ⟨φ₁, hφ₁, U, hw0, hw2⟩ := weak_profile (fun n => (vM n).le.trans (hM n))
    (fun n => (vD n).le.trans (hD n))
  have hUpos : 0 < M U := by
    refine lt_of_le_of_ne (sq_nonneg _) fun h0 => ?_
    have h1 := (hw0 (ker d ρ)).norm
    rw [val_zero_of_M h0.symm, inner_zero_right, norm_zero] at h1
    have h2 : c ≤ 0 := ge_of_tendsto' h1 fun n => by
      have := hy (φ₁ n); rw [low] at this; rw [hv]; exact this
    linarith
  have hsub : ∀ n, M (H2.sub (v (φ₁ n)) U) ≤ 2 * B + 2 * M U ∧
      D (H2.sub (v (φ₁ n)) U) ≤ 2 * B + 2 * D U := fun n => by
    have h1 := norm_sub_sq_le_two (v (φ₁ n)).val U.val
    have h2 := norm_sub_sq_le_two (v (φ₁ n)).lap U.lap
    have h3 := (vM (φ₁ n)).le.trans (hM _)
    have h4 := (vD (φ₁ n)).le.trans (hD _)
    rw [M] at h3; rw [D] at h4
    constructor
    · show ‖(v (φ₁ n)).val - U.val‖ ^ 2 ≤ _; rw [M]; linarith
    · show ‖(v (φ₁ n)).lap - U.lap‖ ^ 2 ≤ _; rw [D]; linarith
  have hUM := M_nonneg U
  have hUD := D_nonneg U
  obtain ⟨φ₂, hφ₂, hae⟩ := ae_subseq (V := fun n => H2.sub (v (φ₁ n)) U) (B := 2 * B + 2 * M U + 2 * D U)
    (fun n => (hsub n).1.trans (by linarith)) (fun n => (hsub n).2.trans (by linarith)) (weak_sub hw0)
  obtain ⟨W, hW⟩ : ∃ W : ℕ → H2 d, W = fun n => v (φ₁ (φ₂ n)) := ⟨_, rfl⟩
  have W6 : ∀ n, Six (W n) := fun n => by rw [hW]; exact v6 _
  have WS : ∀ n, S (W n) ≤ B := fun n => by rw [hW]; exact (vS _).le.trans (hS _)
  have hae' : ∀ᵐ x ∂(volume : Measure Rd), Tendsto (fun n => (H2.sub (W n) U).val x) atTop (𝓝 0) := by
    rw [hW]; exact hae
  have hadd : ∀ᵐ x ∂(volume : Measure Rd), ∀ n, (H2.sub (W n) U).val x + U.val x = (W n).val x :=
    ae_all_iff.2 fun n => sub_val_ae _ _
  have hlim : ∀ᵐ x ∂(volume : Measure Rd), Tendsto (fun n => (W n).val x) atTop (𝓝 (U.val x)) := by
    filter_upwards [hae', hadd] with x e1 e2
    have := e1.add_const (U.val x)
    rw [zero_add] at this
    exact this.congr e2
  have U6 : Six U := six_of_ae WS W6 hlim
  have w6 := fun n => six_sub (W6 n) U6
  have wM : ∀ n, M (H2.sub (W n) U) ≤ 2 * B + 2 * M U := fun n => by rw [hW]; exact (hsub _).1
  have wS : ∀ n, S (H2.sub (W n) U) ≤ 32 * (B + S U) := fun n =>
    (w6 n).2.trans (by linarith [WS n])
  have wQ : ∀ n, Q (H2.sub (W n) U) ≤ (2 * B + 2 * M U + 32 * (B + S U)) / 2 := fun n =>
    (Q_le_half (w6 n).1).trans (by linarith [wM n, wS n])
  have hBL : ∀ p : ℕ, 1 ≤ p → (∀ V : H2 d, Six V → Integrable fun x => ‖V.val x‖ ^ p) →
      ∀ C : ℝ, (∀ n, ∫ x, ‖(H2.sub (W n) U).val x‖ ^ p ≤ C) →
      Tendsto (fun n => (∫ x, ‖(W n).val x‖ ^ p) - (∫ x, ‖(H2.sub (W n) U).val x‖ ^ p) -
        ∫ x, ‖U.val x‖ ^ p) atTop (𝓝 0) := fun p hp hi C hC => by
    have h1 := BrezisLieb.brezis_lieb hp (v := fun n => (H2.sub (W n) U).val) (u := U.val)
      (fun n => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      (fun n => hi _ (w6 n).1) (hi U U6) (fun n => (hi _ (W6 n)).congr (by
        filter_upwards [hadd] with x hx
        rw [hx n])) hC hae'
    refine h1.congr fun n => ?_
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [hadd] with x hx
    rw [hx n]
  have hw0' : ∀ z, Tendsto (fun n => inner ℂ z (W n).val) atTop (𝓝 (inner ℂ z U.val)) := fun z => by
    rw [hW]; exact (hw0 z).comp hφ₂.tendsto_atTop
  have hw2' : ∀ z, Tendsto (fun n => inner ℂ z (W n).lap) atTop (𝓝 (inner ℂ z U.lap)) := fun z => by
    rw [hW]; exact (hw2 z).comp hφ₂.tendsto_atTop
  refine ⟨fun n => φ₁ (φ₂ n), hφ₁.comp hφ₂, U, fun n => H2.sub (W n) U, U6, fun n => (w6 n).1, hUpos,
    ?_, ?_, ?_, ?_⟩
  · refine (tendsto_norm_sq_split hw0').congr fun n => ?_
    show M (W n) - M U - M (H2.sub (W n) U) = _
    rw [hW]; simp only [vM]
  · refine (tendsto_norm_sq_split hw2').congr fun n => ?_
    show D (W n) - D U - D (H2.sub (W n) U) = _
    rw [hW]; simp only [vD]
  · refine (hBL 4 (by norm_num) (fun V hV => hV.four) _ wQ).congr fun n => ?_
    show Q (W n) - Q (H2.sub (W n) U) - Q U = _
    rw [hW]; simp only [vQ]
  · refine (hBL 6 (by norm_num) (fun V hV => hV) _ wS).congr fun n => ?_
    show S (W n) - S (H2.sub (W n) U) - S U = _
    rw [hW]; simp only [vS]

/-- **Compactness.**  If `J ≥ ℓ` at mass `m`, a bounded sequence of masses tending to `m` with
`J ≤ ℓ + o(1)` and nonvanishing quartic term produces a minimizer at mass `m`. -/
theorem compactness [NeZero d] {γ ℓ m B q₀ : ℝ} (hm : 0 < m)
    (hℓ : ∀ V : H2 d, Six V → M V = m → ℓ ≤ J γ V) (hB : 0 < B) (hq : 0 < q₀) {u : ℕ → H2 d}
    (h6 : ∀ n, Six (u n)) (hM : ∀ n, M (u n) ≤ B) (hD : ∀ n, D (u n) ≤ B) (hS : ∀ n, S (u n) ≤ B)
    (hQ : ∀ n, q₀ ≤ Q (u n)) (hMl : Tendsto (fun n => M (u n)) atTop (𝓝 m)) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hJ : ∀ n, J γ (u n) ≤ ℓ + e n) :
    ∃ U : H2 d, Six U ∧ M U = m ∧ J γ U = ℓ := by
  obtain ⟨φ, hφ, U, w, U6, w6, hU, tM, tD, tQ, tS⟩ := extract hB hq h6 hM hD hS hQ
  have hMφ := hMl.comp hφ.tendsto_atTop
  have hwM : Tendsto (fun n => M (w n)) atTop (𝓝 (m - M U)) := by
    have := (hMφ.sub_const (M U)).sub tM
    rw [sub_zero] at this
    exact this.congr fun n => by simp only [Function.comp_apply]; ring
  have hwJ : Tendsto (fun n => J γ (u (φ n)) - J γ U - J γ (w n)) atTop (𝓝 0) := by
    have := (tD.sub tQ).add (tS.const_mul γ)
    simp only [sub_zero, mul_zero, add_zero] at this
    exact this.congr fun n => by rw [J, J, J]; ring
  have hev : ∀ᶠ n in atTop, M (w n) ≤ m := by
    filter_upwards [hwM.eventually_lt_const (by linarith : m - M U < m)] with n hn using hn.le
  have hlow : J γ U ≤ M U / m * ℓ := by
    have h1 : Tendsto (fun n => ℓ + e (φ n) - J γ U - M (w n) / m * ℓ -
        (J γ (u (φ n)) - J γ U - J γ (w n))) atTop
        (𝓝 (ℓ + 0 - J γ U - (m - M U) / m * ℓ - 0)) :=
      ((((he.comp hφ.tendsto_atTop).const_add ℓ).sub_const _).sub
        ((hwM.div_const m).mul_const ℓ)).sub hwJ
    have h2 : 0 ≤ ℓ + 0 - J γ U - (m - M U) / m * ℓ - 0 := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [hev] with n hn
      have h3 := lower_of_le hm hℓ (w6 n) hn
      have h4 := hJ (φ n)
      linarith
    have h5 : (m - M U) / m * ℓ = ℓ - M U / m * ℓ := by field_simp
    rw [h5] at h2; linarith
  have hUm : M U ≤ m := by
    have h1 : 0 ≤ m - M U := ge_of_tendsto' hwM fun n => M_nonneg _
    linarith
  obtain ⟨s, hs1, hs⟩ := exists_root (d := d) (θ := m / M U) ((one_le_div hU).2 hUm)
  have hs0 : 0 < s := by linarith
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := exists_stretch U hs0
  have h1 := hℓ W (w5 U6) (by rw [w1, hs, div_mul_cancel₀ _ hU.ne'])
  have hDp := D_pos hU
  have hsp : 0 < s ^ d := by positivity
  have h2 : J γ W = s ^ d * (J γ U - (1 - (s ^ 4)⁻¹) * D U) := by rw [J, J, w2, w3, w4]; ring
  have h3 : s ^ d * J γ U ≤ ℓ := by
    calc _ ≤ s ^ d * (M U / m * ℓ) := by gcongr
      _ = ℓ := by rw [hs]; field_simp
  have h4 : (1 - (s ^ 4)⁻¹) * D U ≤ 0 := by
    have : s ^ d * ((1 - (s ^ 4)⁻¹) * D U) ≤ 0 := by rw [h2] at h1; linarith
    exact nonpos_of_mul_nonpos_right this hsp
  have h5 : s = 1 := by
    have h6 : 1 - (s ^ 4)⁻¹ ≤ 0 := nonpos_of_mul_nonpos_left h4 hDp
    have h7 : s ^ 4 ≤ 1 := by
      have h8 : 1 ≤ (s ^ 4)⁻¹ := by linarith
      exact (one_le_inv₀ (by positivity)).1 h8
    refine le_antisymm ?_ hs1
    by_contra hcon
    push_neg at hcon
    linarith [one_lt_pow₀ hcon (n := 4) (by norm_num)]
  have h6 : M U = m := by
    rw [h5, one_pow, eq_div_iff hU.ne'] at hs; linarith
  refine ⟨U, U6, h6, le_antisymm ?_ (hℓ U U6 h6)⟩
  rw [h6, div_self hm.ne', one_mul] at hlow
  exact hlow

end ReyesMath.GC10
