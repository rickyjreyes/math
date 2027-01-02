import MathProofs.GC16TubeTransform

/-!
# GC16: weighted bounds for `((Δ + k²)² + ν²)⁻¹`

`syn k ν N` is the inverse Fourier transform of `N(ξ) / ((|2πξ|² - k²)² + ν²)`.
* `tube_bound`: one-directional exponential bound by contour shift;
* `root_im`: characteristic points have imaginary part at least `kap k ν / 2π`;
* `green_decay`: the Green function decays at every rate below `kap`;
* `decay_gain`: a source with rate `κ` produces a solution with every rate below `κ`,
  provided the source transform vanishes at the characteristic points in the tube.
-/

open MeasureTheory Set Filter Topology Complex InnerProductSpace
open scoped FourierTransform
namespace ReyesMath.GC16Tube

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- The real symbol `(|2πξ|² - k²)² + ν²`. -/
noncomputable def sym (k ν : ℝ) (ξ : R2) : ℝ :=
  ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) ^ 2 + ν ^ 2

theorem sym_pos {ν : ℝ} (k : ℝ) (hν : 0 < ν) (ξ : R2) : 0 < sym k ν ξ := by
  unfold sym; positivity

theorem sym_continuous (k ν : ℝ) : Continuous (sym k ν) := by unfold sym; fun_prop

theorem PP_real (k ν a t s : ℝ) : PP (k ^ 2) ν t s = (sym k ν (frame a (t, s)) : ℂ) := by
  rw [sym, norm_frame_sq, PP]
  push_cast; ring

theorem integrable_inv_sym (k : ℝ) {ν : ℝ} (hν : 0 < ν) :
    Integrable fun ξ : R2 => (sym k ν ξ)⁻¹ := by
  have h := (integrable_one_add_norm (E := R2) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace_fin]; norm_num))
  refine (h.const_mul (8 * (1 + ((1 + k ^ 2) ^ 2) / ν ^ 2))).mono'
    (((sym_continuous k ν).inv₀ fun ξ => (sym_pos k hν ξ).ne').aestronglyMeasurable)
    (Eventually.of_forall fun ξ => ?_)
  have hr := norm_nonneg ξ
  have hs := sym_pos k hν ξ
  have h4 : ((1 + ‖ξ‖) ^ (4 : ℝ)) = (1 + ‖ξ‖) ^ 4 := by exact_mod_cast Real.rpow_natCast _ 4
  rw [Real.norm_of_nonneg (inv_nonneg.2 hs.le), Real.rpow_neg (by positivity), h4,
    ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hs (by positivity), one_mul]
  set X := (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 with hX
  have hsym : sym k ν ξ = X ^ 2 + ν ^ 2 := rfl
  have h1 : (1 + ‖ξ‖) ^ 2 ≤ 2 * (X + (1 + k ^ 2)) := by
    have : 36 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    have h2 := mul_le_mul_of_nonneg_right this (sq_nonneg ‖ξ‖)
    nlinarith [sq_nonneg (1 - ‖ξ‖)]
  have h2 : (1 + ‖ξ‖) ^ 4 ≤ 8 * (X ^ 2 + (1 + k ^ 2) ^ 2) := by
    have h3 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [sq_nonneg (X - (1 + k ^ 2))]
  refine h2.trans ?_
  rw [hsym, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h5 : (1 + (1 + k ^ 2) ^ 2 / ν ^ 2) * (X ^ 2 + ν ^ 2) =
      X ^ 2 + (1 + k ^ 2) ^ 2 + (ν ^ 2 + (1 + k ^ 2) ^ 2 / ν ^ 2 * X ^ 2) := by
    field_simp; ring
  rw [h5]
  have : 0 ≤ ν ^ 2 + (1 + k ^ 2) ^ 2 / ν ^ 2 * X ^ 2 := by positivity
  linarith

noncomputable def syn (k ν : ℝ) (N : R2 → ℂ) : R2 → ℂ := 𝓕⁻ fun ξ => N ξ / (sym k ν ξ : ℂ)

theorem integrable_div_sym (k : ℝ) {ν B : ℝ} (hν : 0 < ν) {N : R2 → ℂ}
    (hN : Continuous N) (hB : ∀ ξ, ‖N ξ‖ ≤ B) : Integrable fun ξ => N ξ / (sym k ν ξ : ℂ) := by
  refine ((integrable_inv_sym k hν).const_mul B).mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact (hN.div (by exact Complex.continuous_ofReal.comp (sym_continuous k ν))
      fun ξ => by exact_mod_cast (sym_pos k hν ξ).ne').aestronglyMeasurable
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sym_pos k hν ξ).le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hB ξ) (inv_nonneg.2 (sym_pos k hν ξ).le)

theorem norm_wave (x : R2) (a : ℝ) (z : ℂ) (s : ℝ) :
    ‖cexp (2 * Real.pi * I * (z * l1 a x + s * l2 a x))‖ =
      Real.exp (-(2 * Real.pi * z.im * l1 a x)) := by
  rw [Complex.norm_exp]
  congr 1
  simp
  ring

/-- **One-directional weighted bound.** -/
theorem tube_bound {k ν σ η a B B' : ℝ} (hν : 0 < ν) (hη : 0 < η) (hησ : η < σ)
    {N : R2 → ℂ} (hN : Continuous N) {A : ℂ → ℝ → ℂ}
    (hNA : ∀ t s : ℝ, N (frame a (t, s)) = A t s)
    (hA : ∀ s, DifferentiableOn ℂ (fun z => A z s) {z | |z.im| < σ})
    (hB : ∀ (s : ℝ) (z : ℂ), 0 ≤ z.im → z.im ≤ η → ‖A z s‖ ≤ B)
    (hB' : ∀ t s : ℝ, ‖A (t + η * I) s‖ ≤ B')
    (hroot : ∀ (s : ℝ) (z : ℂ), |z.im| < σ → PP (k ^ 2) ν z s = 0 → A z s = 0) (x : R2) :
    ‖syn k ν N x‖ ≤ Real.exp (-(2 * Real.pi * η * l1 a x)) *
      (B' * ∫ z : ℝ × ℝ, ‖PP (k ^ 2) ν (z.1 + η * I) z.2‖⁻¹) := by
  have hNB : ∀ ξ, ‖N ξ‖ ≤ B := by
    intro ξ
    obtain ⟨⟨t, s⟩, rfl⟩ := (frame a).surjective ξ
    rw [hNA]; exact hB s t (by simp) (by simpa using hη.le)
  set W : ℝ → ℂ → ℂ := fun s z => cexp (2 * Real.pi * I * (z * l1 a x + s * l2 a x)) * A z s with hW
  have hF0 : Integrable fun ξ : R2 =>
      cexp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * I) • (N ξ / (sym k ν ξ : ℂ)) := by
    refine (integrable_div_sym k hν hN hNB).norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).smul
        (integrable_div_sym k hν hN hNB).aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hpull : ∀ t s : ℝ, cexp (((2 * Real.pi * inner ℝ (frame a (t, s)) x : ℝ) : ℂ) * I) •
      (N (frame a (t, s)) / (sym k ν (frame a (t, s)) : ℂ)) = W s t / PP (k ^ 2) ν t s := by
    intro t s
    rw [real_inner_comm, inner_frame, hNA, ← PP_real, smul_eq_mul, mul_div_assoc']
    congr 3
    push_cast; ring
  have hmp := frame_measurePreserving a
  have hF1 : Integrable fun z : ℝ × ℝ => W z.2 z.1 / PP (k ^ 2) ν z.1 z.2 := by
    have := (hmp.integrable_comp_emb (frame a).measurableEmbedding).2 hF0
    refine this.congr (Eventually.of_forall fun z => ?_)
    exact hpull z.1 z.2
  have e1 : syn k ν N x = ∫ z : ℝ × ℝ, W z.2 z.1 / PP (k ^ 2) ν z.1 z.2 := by
    rw [syn, Real.fourierIntegralInv_eq', ← hmp.integral_comp (frame a).measurableEmbedding]
    exact integral_congr_ae (Eventually.of_forall fun z => hpull z.1 z.2)
  have hshift : ∀ s : ℝ, ∫ t : ℝ, W s t / PP (k ^ 2) ν t s =
      ∫ t : ℝ, W s (t + η * I) / PP (k ^ 2) ν (t + η * I) s := by
    intro s
    refine line_shift (C := Real.exp (2 * Real.pi * η * |l1 a x|) * B) hν hη hησ ?_ ?_ ?_
    · refine DifferentiableOn.mul (Differentiable.differentiableOn ?_) (hA s)
      fun_prop
    · intro z hz0 hz1
      rw [hW, norm_mul, norm_wave]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) (hB s z hz0 hz1) (norm_nonneg _) (Real.exp_pos _).le
      have h1 : z.im * (-(l1 a x)) ≤ η * |l1 a x| :=
        (mul_le_mul_of_nonneg_left (neg_le_abs _) hz0).trans
          (mul_le_mul_of_nonneg_right hz1 (abs_nonneg _))
      nlinarith [Real.pi_pos]
    · intro z hz hP
      rw [hW]; simp only
      rw [hroot s z hz hP, mul_zero]
  set E := Real.exp (-(2 * Real.pi * η * l1 a x)) with hE
  have hI := integrable_inv_PP (K := k ^ 2) hν hη
  have hpt : ∀ t s : ℝ, ‖W s (t + η * I) / PP (k ^ 2) ν (t + η * I) s‖ ≤
      E * B' * ‖PP (k ^ 2) ν (t + η * I) s‖⁻¹ := by
    intro t s
    rw [norm_div, hW, norm_mul, norm_wave, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have him : ((t : ℂ) + η * I).im = η := by simp
    rw [him]
    exact mul_le_mul_of_nonneg_left (hB' t s) (Real.exp_pos _).le
  rw [e1, Measure.volume_eq_prod, integral_prod_symm _ hF1]
  simp only
  simp_rw [hshift]
  have hI' := hI.const_mul (E * B')
  rw [Measure.volume_eq_prod] at hI'
  calc ‖∫ s : ℝ, ∫ t : ℝ, W s (t + η * I) / PP (k ^ 2) ν (t + η * I) s‖
      ≤ ∫ s : ℝ, ∫ t : ℝ, E * B' * ‖PP (k ^ 2) ν (t + η * I) s‖⁻¹ := by
        refine norm_integral_le_of_norm_le hI'.integral_prod_right ?_
        filter_upwards [hI'.prod_left_ae] with s hs
        exact norm_integral_le_of_norm_le hs (Eventually.of_forall fun t => hpt t s)
    _ = ∫ z : ℝ × ℝ, E * B' * ‖PP (k ^ 2) ν (z.1 + η * I) z.2‖⁻¹ :=
        (integral_prod_symm _ hI').symm
    _ = _ := by rw [integral_const_mul, mul_assoc, Measure.volume_eq_prod]

/-! ### Location of the characteristic points -/

/-- The optimal free decay rate. -/
noncomputable def kap (k ν : ℝ) : ℝ := Real.sqrt ((Real.sqrt (k ^ 4 + ν ^ 2) - k ^ 2) / 2)

theorem kap_arg_pos (k : ℝ) {ν : ℝ} (hν : 0 < ν) : 0 < (Real.sqrt (k ^ 4 + ν ^ 2) - k ^ 2) / 2 := by
  have : k ^ 2 < Real.sqrt (k ^ 4 + ν ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith [pow_pos hν 2])
  linarith

theorem kap_pos (k : ℝ) {ν : ℝ} (hν : 0 < ν) : 0 < kap k ν := Real.sqrt_pos.2 (kap_arg_pos k hν)

theorem kap_eq (k : ℝ) {ν : ℝ} (hν : 0 < ν) :
    kap k ν ^ 2 * (kap k ν ^ 2 + k ^ 2) = ν ^ 2 / 4 := by
  rw [kap, Real.sq_sqrt (kap_arg_pos k hν).le]
  have := Real.sq_sqrt (show 0 ≤ k ^ 4 + ν ^ 2 by positivity)
  linear_combination this / 4

/-- Zeros of the symbol with one real coordinate lie outside the free tube. -/
theorem root_im {k ν s : ℝ} (hν : 0 < ν) {ζ : ℂ} (h : PP (k ^ 2) ν ζ s = 0) :
    kap k ν ≤ 2 * Real.pi * |ζ.im| := by
  set X := 2 * Real.pi * ζ.re with hX
  set Y := 2 * Real.pi * ζ.im with hY
  set R := k ^ 2 - (X ^ 2 - Y ^ 2 + (2 * Real.pi * s) ^ 2) with hR
  have hsq : ‖PP (k ^ 2) ν (ζ.re + ζ.im * I) s‖ ^ 2 = 0 := by
    rw [Complex.re_add_im, h]; simp
  rw [norm_PP_sq] at hsq
  have e1 : k ^ 2 + (2 * Real.pi) ^ 2 * (ζ.im ^ 2 - ζ.re ^ 2) - (2 * Real.pi * s) ^ 2 = R := by
    rw [hR, hX, hY]; ring
  have e2 : 2 * (2 * Real.pi) ^ 2 * ζ.im * ζ.re = 2 * (X * Y) := by rw [hX, hY]; ring
  rw [e1, e2] at hsq
  have hRXY : R = 0 ∧ (2 * (X * Y)) ^ 2 = ν ^ 2 := by
    rcases mul_eq_zero.1 hsq with h0 | h0
    · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1,
        by rw [sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)]⟩
    · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1,
        by rw [eq_neg_of_add_eq_zero_left (pow_eq_zero_iff two_ne_zero |>.1 h2)]; ring⟩
  obtain ⟨hR0, hXY⟩ := hRXY
  have hk := kap_eq k hν
  have hkp := kap_pos k hν
  have key : kap k ν ^ 2 ≤ Y ^ 2 := by
    by_contra! hlt
    have h3 : Y ^ 2 * (Y ^ 2 + k ^ 2 - (2 * Real.pi * s) ^ 2) = ν ^ 2 / 4 := by
      have : X ^ 2 = Y ^ 2 + k ^ 2 - (2 * Real.pi * s) ^ 2 := by rw [hR] at hR0; linarith
      rw [← this]; linear_combination hXY / 4
    have h4 : Y ^ 2 * (Y ^ 2 + k ^ 2) ≤ kap k ν ^ 2 * (Y ^ 2 + k ^ 2) :=
      mul_le_mul_of_nonneg_right hlt.le (by positivity)
    have h5 : kap k ν ^ 2 * (Y ^ 2 + k ^ 2) < kap k ν ^ 2 * (kap k ν ^ 2 + k ^ 2) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h6 := mul_nonneg (sq_nonneg Y) (sq_nonneg (2 * Real.pi * s))
    linarith only [h3, h4, h5, h6, hk, mul_sub (Y ^ 2) (Y ^ 2 + k ^ 2) ((2 * Real.pi * s) ^ 2)]
  have hab : 2 * Real.pi * |ζ.im| = |Y| := by
    rw [hY, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [hab]
  rw [← sq_abs Y] at key
  exact (pow_le_pow_iff_left₀ hkp.le (abs_nonneg _) two_ne_zero).1 key

/-! ### Decay of solutions -/

theorem isotropic_bound {k ν κ B : ℝ} (hν : 0 < ν) (hκ : 0 < κ) {f : R2 → ℂ}
    (h : ∀ a x, ‖f x‖ ≤ Real.exp (-(κ * l1 a x)) * B) : Dec f κ := by
  refine ⟨|B|, abs_nonneg _, fun x => ?_⟩
  obtain ⟨a, ha⟩ := exists_angle x
  have := h a x
  rw [ha] at this
  rw [mul_comm]
  exact this.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le)

/-- The vanishing condition: the transform of `f` vanishes at every characteristic point in the
open tube of radius `κ`. -/
def Van (k ν κ : ℝ) (f : R2 → ℂ) : Prop :=
  ∀ (a : ℝ) (ζ : ℂ) (s : ℝ), 2 * Real.pi * |ζ.im| < κ → PP (k ^ 2) ν ζ s = 0 → Lap f a ζ s = 0

theorem van_of_le_kap {k ν κ : ℝ} (hν : 0 < ν) (hκ : κ ≤ kap k ν) (f : R2 → ℂ) : Van k ν κ f :=
  fun _ _ _ h hP => absurd (root_im hν hP) (not_le.2 (h.trans_le hκ))

theorem fourier_continuous {f : R2 → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

/-- **Decay gain.** -/
theorem decay_gain {k ν κ κ' : ℝ} (hν : 0 < ν) {f : R2 → ℂ} (hf : Dec f κ)
    (hm : AEStronglyMeasurable f volume) (hκ' : 0 < κ') (hlt : κ' < κ) (hV : Van k ν κ f) :
    Dec (syn k ν (𝓕 f)) κ' := by
  have h2π : 0 < 2 * Real.pi := by positivity
  have hκ : 0 < κ := hκ'.trans hlt
  set η := κ' / (2 * Real.pi) with hη
  have hη0 : 0 < η := by positivity
  have hηκ : 2 * Real.pi * η = κ' := by rw [hη]; field_simp
  have hησ : η < κ / (2 * Real.pi) := div_lt_div_of_pos_right hlt h2π
  have hlt' : 2 * Real.pi * η < κ := by rw [hηκ]; exact hlt
  have hb : ∀ (a s : ℝ) (z : ℂ), 0 ≤ z.im → z.im ≤ η → ‖Lap f a z s‖ ≤
      ∫ x, ‖f x‖ * Real.exp (2 * Real.pi * η * ‖x‖) := by
    intro a s z h0 h1
    refine norm_Lap_le hf hm hη0.le hlt' ?_
    simpa using pow_le_pow_left₀ h0 h1 2
  refine isotropic_bound (k := k) hν hκ' (B := (∫ x, ‖f x‖ * Real.exp (2 * Real.pi * η * ‖x‖)) *
    ∫ z : ℝ × ℝ, ‖PP (k ^ 2) ν (z.1 + η * I) z.2‖⁻¹) fun a x => ?_
  rw [← hηκ]
  refine tube_bound hν hη0 hησ (fourier_continuous (hf.integrable hm hκ))
    (A := fun z s => Lap f a z s) (fun t s => (Lap_ofReal f a t s).symm) ?_ (hb a) ?_ ?_ x
  · intro s z hz
    refine (differentiableAt_Lap_comp hf hm hκ (α := fun z => z) (β := fun _ => (s : ℂ))
      differentiableAt_id (differentiableAt_const _) ?_).differentiableWithinAt
    have h1 : 2 * Real.pi * |z.im| < κ := by
      have hz' := (lt_div_iff₀ h2π).1 (show |z.im| < κ / (2 * Real.pi) from hz)
      linarith
    have h2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    rw [mul_pow, sq_abs] at h2
    simpa using h2
  · intro t s
    exact hb a s _ (by simpa using hη0.le) (by simp)
  · intro s z hz hP
    refine hV a z s ?_ hP
    rw [lt_div_iff₀ h2π] at hz; linarith

/-- The Green function decays at every rate below `kap`. -/
theorem green_decay {k ν κ : ℝ} (hν : 0 < ν) (hκ : 0 < κ) (hlt : κ < kap k ν) :
    Dec (syn k ν fun _ => 1) κ := by
  have h2π : 0 < 2 * Real.pi := by positivity
  set η := κ / (2 * Real.pi) with hη
  have hη0 : 0 < η := by positivity
  have hηκ : 2 * Real.pi * η = κ := by rw [hη]; field_simp
  refine isotropic_bound (k := k) hν hκ (B := 1 *
    ∫ z : ℝ × ℝ, ‖PP (k ^ 2) ν (z.1 + η * I) z.2‖⁻¹) fun a x => ?_
  rw [← hηκ]
  refine tube_bound hν hη0 (div_lt_div_of_pos_right hlt h2π) continuous_const
    (A := fun _ _ => 1) (fun _ _ => rfl) (fun _ => differentiableOn_const _)
    (B := 1) (by simp) (by simp) ?_ x
  intro s z hz hP
  exfalso
  have := root_im hν hP
  rw [lt_div_iff₀ h2π] at hz; linarith

end ReyesMath.GC16Tube
