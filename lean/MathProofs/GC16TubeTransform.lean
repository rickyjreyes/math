import MathProofs.GC16ContourShift

/-!
# GC16: the Fourier-Laplace transform on ℝ² and weighted decay

`Lap f a ζ₁ ζ₂ = ∫ f(x) exp(-2πi(ζ₁ x·e_a + ζ₂ x·e_a^⊥)) dx` where `e_a = (cos a, sin a)`.
It is holomorphic in the tube allowed by the exponential decay of `f`.
`tube_decay`: solutions of `((Δ + k²)² + ν²) v = f` decay at any rate allowed by `f` provided the
transform of `f` vanishes at the characteristic points met by the contour.
-/

open MeasureTheory Set Filter Topology Complex InnerProductSpace
open scoped FourierTransform
namespace ReyesMath.GC16Tube

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-! ### Rotated coordinates -/

noncomputable def l1 (a : ℝ) (x : R2) : ℝ := x 0 * Real.cos a + x 1 * Real.sin a
noncomputable def l2 (a : ℝ) (x : R2) : ℝ := -(x 0 * Real.sin a) + x 1 * Real.cos a

theorem l1_continuous (a : ℝ) : Continuous (l1 a) := by unfold l1; fun_prop
theorem l2_continuous (a : ℝ) : Continuous (l2 a) := by unfold l2; fun_prop

theorem normSq_R2 (x : R2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

theorem l_sq (a : ℝ) (x : R2) : l1 a x ^ 2 + l2 a x ^ 2 = ‖x‖ ^ 2 := by
  rw [normSq_R2, l1, l2]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq a

/-- `|p ℓ₁ + q ℓ₂| ≤ √(p² + q²) ‖x‖`. -/
theorem lin_le {p q τ : ℝ} (hτ : 0 ≤ τ) (h : p ^ 2 + q ^ 2 ≤ τ ^ 2) (a : ℝ) (x : R2) :
    p * l1 a x + q * l2 a x ≤ τ * ‖x‖ := by
  have h1 := l_sq a x
  have h2 : (p * l1 a x + q * l2 a x) ^ 2 ≤ (τ * ‖x‖) ^ 2 := by
    rw [mul_pow, ← h1]
    have h3 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ l1 a x ^ 2 + l2 a x ^ 2)
    nlinarith [sq_nonneg (p * l2 a x - q * l1 a x)]
  exact (abs_le_of_sq_le_sq h2 (by positivity)).trans' (le_abs_self _)

theorem abs_l1_le (a : ℝ) (x : R2) : |l1 a x| ≤ ‖x‖ :=
  abs_le_of_sq_le_sq (by nlinarith [l_sq a x, sq_nonneg (l2 a x)]) (norm_nonneg _)

theorem abs_l2_le (a : ℝ) (x : R2) : |l2 a x| ≤ ‖x‖ :=
  abs_le_of_sq_le_sq (by nlinarith [l_sq a x, sq_nonneg (l1 a x)]) (norm_nonneg _)

/-- Every point lies on some positive ray. -/
theorem exists_angle (x : R2) : ∃ a : ℝ, l1 a x = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp [l1]⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine ⟨Complex.arg (⟨x 0, x 1⟩ : ℂ), ?_⟩
  have hz : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp at h0 h1
    exact hx (by ext i; fin_cases i <;> simp [h0, h1])
  have hn : ‖(⟨x 0, x 1⟩ : ℂ)‖ = ‖x‖ := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, normSq_R2,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    ring
  rw [l1, Complex.cos_arg hz, Complex.sin_arg, hn]
  field_simp
  rw [normSq_R2]

/-- The rotated coordinate frame as a linear map on `ℝ²`. -/
noncomputable def rotL (a : ℝ) : R2 →ₗᵢ[ℝ] R2 where
  toFun x := !₂[x 0 * Real.cos a - x 1 * Real.sin a, x 0 * Real.sin a + x 1 * Real.cos a]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  norm_map' x := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, normSq_R2, normSq_R2]
    simp
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq a

noncomputable def rotE (a : ℝ) : R2 ≃ₗᵢ[ℝ] R2 := (rotL a).toLinearIsometryEquiv rfl

/-- The frame map `(t, s) ↦ t e_a + s e_a^⊥` as a measurable equivalence. -/
noncomputable def frame (a : ℝ) : ℝ × ℝ ≃ᵐ R2 :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
    ((EuclideanSpace.measurableEquiv (Fin 2)).symm.trans (rotE a).toMeasurableEquiv)

theorem frame_apply (a t s : ℝ) : frame a (t, s) =
    !₂[t * Real.cos a - s * Real.sin a, t * Real.sin a + s * Real.cos a] := rfl

theorem frame_measurePreserving (a : ℝ) : MeasurePreserving (frame a) volume volume :=
  ((rotE a).measurePreserving.comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).symm).comp
      (volume_preserving_finTwoArrow ℝ).symm

theorem norm_frame_sq (a t s : ℝ) : ‖frame a (t, s)‖ ^ 2 = t ^ 2 + s ^ 2 := by
  rw [frame_apply, normSq_R2]; simp
  linear_combination (t ^ 2 + s ^ 2) * Real.sin_sq_add_cos_sq a

theorem inner_frame (a t s : ℝ) (x : R2) :
    inner ℝ x (frame a (t, s)) = t * l1 a x + s * l2 a x := by
  rw [frame_apply, l1, l2, PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

/-! ### Exponential decay classes -/

theorem integrable_poly_exp {δ : ℝ} (hδ : 0 < δ) :
    Integrable fun x : R2 => (1 + ‖x‖) * Real.exp (-(δ * ‖x‖)) := by
  have h := (integrable_one_add_norm (E := R2) (μ := volume) (r := 3)
    (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul (24 * Real.exp δ / δ ^ 4)
  refine h.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  have hr : 0 ≤ ‖x‖ := norm_nonneg x
  have h1 := Real.pow_div_factorial_le_exp (δ * (1 + ‖x‖)) (by positivity) 4
  rw [Real.norm_of_nonneg (by positivity), Real.exp_neg, Real.rpow_neg (by positivity)]
  have h3 : ((1 + ‖x‖) ^ (3 : ℝ)) = (1 + ‖x‖) ^ 3 := by exact_mod_cast Real.rpow_natCast _ 3
  rw [h3]
  have h4 : Real.exp (δ * (1 + ‖x‖)) = Real.exp δ * Real.exp (δ * ‖x‖) := by
    rw [← Real.exp_add]; ring_nf
  rw [h4] at h1
  have h5 : ((4).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h5, div_le_iff₀ (by norm_num)] at h1
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  calc (1 + ‖x‖) * (δ ^ 4 * (1 + ‖x‖) ^ 3) = (δ * (1 + ‖x‖)) ^ 4 := by ring
    _ ≤ _ := h1
    _ = _ := by ring

theorem integrable_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    Integrable fun x : R2 => Real.exp (-(δ * ‖x‖)) := by
  refine (integrable_poly_exp hδ).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [norm_nonneg x])

/-- `‖f(x)‖ ≤ C e^{-κ‖x‖}` for some `C`. -/
def Dec (f : R2 → ℂ) (κ : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * Real.exp (-(κ * ‖x‖))

theorem Dec.mono {f : R2 → ℂ} {κ κ' : ℝ} (h : Dec f κ) (hk : κ' ≤ κ) : Dec f κ' := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨C, hC, fun x => (hf x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)⟩
  nlinarith [norm_nonneg x]

theorem Dec.integrable_weight {f : R2 → ℂ} {κ τ : ℝ} (h : Dec f κ)
    (hm : AEStronglyMeasurable f volume) (hτ : τ < κ) :
    Integrable fun x => ‖f x‖ * Real.exp (τ * ‖x‖) := by
  obtain ⟨C, hC, hf⟩ := h
  refine ((integrable_exp_neg (sub_pos.2 hτ)).const_mul C).mono'
    (hm.norm.mul (by fun_prop)) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ C * Real.exp (-(κ * ‖x‖)) * Real.exp (τ * ‖x‖) :=
        mul_le_mul_of_nonneg_right (hf x) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem Dec.integrable {f : R2 → ℂ} {κ : ℝ} (h : Dec f κ)
    (hm : AEStronglyMeasurable f volume) (hκ : 0 < κ) : Integrable f := by
  have := h.integrable_weight hm hκ
  simp only [zero_mul, Real.exp_zero, mul_one] at this
  exact (integrable_norm_iff hm).1 this

/-! ### The Fourier-Laplace transform -/

noncomputable def ker (a : ℝ) (ζ : ℂ × ℂ) (x : R2) : ℂ :=
  cexp (-(2 * Real.pi * I) * (ζ.1 * l1 a x + ζ.2 * l2 a x))

noncomputable def Lap (f : R2 → ℂ) (a : ℝ) (ζ₁ ζ₂ : ℂ) : ℂ := ∫ x, f x * ker a (ζ₁, ζ₂) x

theorem ker_continuous (a : ℝ) (ζ : ℂ × ℂ) : Continuous (ker a ζ) := by
  have := l1_continuous a; have := l2_continuous a
  unfold ker; fun_prop

theorem norm_ker (a : ℝ) (ζ : ℂ × ℂ) (x : R2) :
    ‖ker a ζ x‖ = Real.exp (2 * Real.pi * (ζ.1.im * l1 a x + ζ.2.im * l2 a x)) := by
  rw [ker, Complex.norm_exp]
  congr 1
  simp

theorem norm_ker_le {a τ : ℝ} {ζ : ℂ × ℂ} (hτ : 0 ≤ τ)
    (h : ζ.1.im ^ 2 + ζ.2.im ^ 2 ≤ τ ^ 2) (x : R2) :
    ‖ker a ζ x‖ ≤ Real.exp (2 * Real.pi * τ * ‖x‖) := by
  rw [norm_ker, mul_assoc (2 * Real.pi) τ]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (lin_le hτ h a x) (by positivity))

theorem Lap_ofReal (f : R2 → ℂ) (a t s : ℝ) : Lap f a t s = 𝓕 f (frame a (t, s)) := by
  rw [Lap, Real.fourierIntegral_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [inner_frame, smul_eq_mul, ker]
  rw [mul_comm]
  congr 2
  push_cast; ring

theorem norm_Lap_le {f : R2 → ℂ} {κ τ a : ℝ} (hf : Dec f κ) (hm : AEStronglyMeasurable f volume)
    (hτ : 0 ≤ τ) (hτκ : 2 * Real.pi * τ < κ) {ζ₁ ζ₂ : ℂ} (h : ζ₁.im ^ 2 + ζ₂.im ^ 2 ≤ τ ^ 2) :
    ‖Lap f a ζ₁ ζ₂‖ ≤ ∫ x, ‖f x‖ * Real.exp (2 * Real.pi * τ * ‖x‖) := by
  refine norm_integral_le_of_norm_le (hf.integrable_weight hm hτκ)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_ker_le hτ h x) (norm_nonneg _)

theorem hasFDerivAt_ker (a : ℝ) (ζ : ℂ × ℂ) (x : R2) :
    HasFDerivAt (fun ζ => ker a ζ x)
      (ker a ζ x • ((-(2 * Real.pi * I) * l1 a x) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (-(2 * Real.pi * I) * l2 a x) • ContinuousLinearMap.snd ℂ ℂ ℂ)) ζ := by
  have h : HasFDerivAt (fun ζ : ℂ × ℂ => -(2 * Real.pi * I) * (ζ.1 * l1 a x + ζ.2 * l2 a x))
      ((-(2 * Real.pi * I) * l1 a x) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (-(2 * Real.pi * I) * l2 a x) • ContinuousLinearMap.snd ℂ ℂ ℂ) ζ := by
    have h0 := ((-(2 * Real.pi * I) * l1 a x) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (-(2 * Real.pi * I) * l2 a x) • ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := ζ)
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp
    ring
  exact h.cexp

/-- Holomorphy of the two-variable transform in the open tube. -/
theorem differentiableAt_Lap {f : R2 → ℂ} {κ a : ℝ} (hf : Dec f κ)
    (hm : AEStronglyMeasurable f volume) (hκ : 0 < κ) {ζ₀ : ℂ × ℂ}
    (h : (2 * Real.pi) ^ 2 * (ζ₀.1.im ^ 2 + ζ₀.2.im ^ 2) < κ ^ 2) :
    DifferentiableAt ℂ (fun ζ : ℂ × ℂ => Lap f a ζ.1 ζ.2) ζ₀ := by
  have hπ : 0 < 2 * Real.pi := by positivity
  -- choose an intermediate radius
  obtain ⟨τ, hτ0, hτ1, hτκ⟩ : ∃ τ : ℝ, 0 ≤ τ ∧ ζ₀.1.im ^ 2 + ζ₀.2.im ^ 2 < τ ^ 2 ∧
      2 * Real.pi * τ < κ := by
    have h1 : Real.sqrt (ζ₀.1.im ^ 2 + ζ₀.2.im ^ 2) < κ / (2 * Real.pi) := by
      rw [Real.sqrt_lt' (by positivity), div_pow, lt_div_iff₀ (by positivity)]
      linarith
    obtain ⟨τ, h2, h3⟩ := exists_between h1
    refine ⟨τ, (Real.sqrt_nonneg _).trans h2.le, ?_, ?_⟩
    · exact (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt h2)).1 h2
    · rw [lt_div_iff₀ hπ] at h3; linarith
  have hopen : IsOpen {ζ : ℂ × ℂ | ζ.1.im ^ 2 + ζ.2.im ^ 2 < τ ^ 2} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen ζ₀ hτ1
  obtain ⟨C, hC, hfC⟩ := hf
  have hmk : ∀ ζ : ℂ × ℂ, AEStronglyMeasurable (fun x => f x * ker a ζ x) volume := fun ζ =>
    hm.mul (ker_continuous a ζ).aestronglyMeasurable
  have hInt : Integrable fun x => f x * ker a ζ₀ x := by
    refine (Dec.integrable_weight ⟨C, hC, hfC⟩ hm hτκ).mono' (hmk ζ₀)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_ker_le hτ0 hτ1.le x) (norm_nonneg _)
  have hδ : 0 < κ - 2 * Real.pi * τ := sub_pos.2 hτκ
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (μ := volume)
    (F := fun (ζ : ℂ × ℂ) (x : R2) => f x * ker a ζ x)
    (F' := fun ζ x => f x • (ker a ζ x • ((-(2 * Real.pi * I) * l1 a x) •
      ContinuousLinearMap.fst ℂ ℂ ℂ + (-(2 * Real.pi * I) * l2 a x) •
      ContinuousLinearMap.snd ℂ ℂ ℂ)))
    (bound := fun x => C * (4 * Real.pi) *
      ((1 + ‖x‖) * Real.exp (-((κ - 2 * Real.pi * τ) * ‖x‖)))) (x₀ := ζ₀) hε
    (Eventually.of_forall hmk) hInt ?_ ?_ ((integrable_poly_exp hδ).const_mul _) ?_
  · exact key.differentiableAt
  · have h1 := l1_continuous a; have h2 := l2_continuous a; have h3 := ker_continuous a ζ₀
    refine hm.smul (Continuous.aestronglyMeasurable ?_)
    fun_prop
  · refine Eventually.of_forall fun x ζ hζ => ?_
    have hζ' := hball hζ
    have hk := norm_ker_le (a := a) hτ0 (le_of_lt hζ') x
    have hL : ‖(-(2 * Real.pi * I) * (l1 a x : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (-(2 * Real.pi * I) * (l2 a x : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤
        4 * Real.pi * (1 + ‖x‖) := by
      have e1 : ∀ r : ℝ, ‖(-(2 * Real.pi * I) * (r : ℂ))‖ = 2 * Real.pi * |r| := by
        intro r
        simp [abs_of_pos Real.pi_pos]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, e1, e1]
      have n1 := ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ
      have n2 := ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ
      have b1 := abs_l1_le a x; have b2 := abs_l2_le a x
      have p1 : 2 * Real.pi * |l1 a x| * ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 2 * Real.pi * ‖x‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left b1 hπ.le) n1 (norm_nonneg _) (by positivity)
      have p2 : 2 * Real.pi * |l2 a x| * ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 2 * Real.pi * ‖x‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left b2 hπ.le) n2 (norm_nonneg _) (by positivity)
      nlinarith [Real.pi_pos]
    rw [norm_smul, norm_smul]
    calc ‖f x‖ * (‖ker a ζ x‖ * _) ≤ (C * Real.exp (-(κ * ‖x‖))) *
          (Real.exp (2 * Real.pi * τ * ‖x‖) * (4 * Real.pi * (1 + ‖x‖))) :=
          mul_le_mul (hfC x) (mul_le_mul hk hL (norm_nonneg _) (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = C * (4 * Real.pi) * ((1 + ‖x‖) * (Real.exp (-(κ * ‖x‖)) *
            Real.exp (2 * Real.pi * τ * ‖x‖))) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  · refine Eventually.of_forall fun x ζ _ => ?_
    exact (hasFDerivAt_ker a ζ x).const_smul (f x)

theorem differentiableAt_Lap_comp {f : R2 → ℂ} {κ a : ℝ} (hf : Dec f κ)
    (hm : AEStronglyMeasurable f volume) (hκ : 0 < κ) {α β : ℂ → ℂ} {z : ℂ}
    (hα : DifferentiableAt ℂ α z) (hβ : DifferentiableAt ℂ β z)
    (h : (2 * Real.pi) ^ 2 * ((α z).im ^ 2 + (β z).im ^ 2) < κ ^ 2) :
    DifferentiableAt ℂ (fun z => Lap f a (α z) (β z)) z :=
  DifferentiableAt.comp (g := fun ζ : ℂ × ℂ => Lap f a ζ.1 ζ.2) (f := fun z => (α z, β z)) z
    (differentiableAt_Lap hf hm hκ h) (hα.prodMk hβ)

end ReyesMath.GC16Tube
