import MathProofs.GC03Scalar

/-!
# The energy space of the polyharmonic operator and a frequency commutator

`Kin p u = ∫ (2π|ξ|)^{2p} |û|²` is the square of `‖(-Δ)^{p/2} u‖₂`.  For a real compactly
supported smooth `ψ` the imaginary part of `⟨(-Δ)^p f, ψ f⟩` gains one derivative
(`im_form_le`).
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The modulus of the angular frequency. -/
def freq (ξ : Rd) : ℝ := 2 * Real.pi * ‖ξ‖

theorem freq_nonneg (ξ : Rd) : 0 ≤ freq ξ := by unfold freq; positivity

theorem continuous_freq : Continuous (freq (d := d)) := continuous_const.mul continuous_norm

theorem freq_sub (ξ η : Rd) : |freq ξ - freq η| ≤ freq (ξ - η) := by
  unfold freq
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ξ η) (by positivity)

/-- `‖(-Δ)^{p/2} u‖₂²`. -/
def Kin (p : ℕ) (u : L2 d) : ℝ := ∫ ξ, freq ξ ^ (2 * p) * ‖fourierL2 u ξ‖ ^ 2

/-- `‖u‖_q^q`. -/
def Pw (q : ℝ) (u : L2 d) : ℝ := ∫ x, ‖u x‖ ^ q

/-- The energy space `H^p ∩ L^{s+1}`. -/
structure InX (p : ℕ) (s : ℝ) (u : L2 d) : Prop where
  kin : Integrable fun ξ => freq ξ ^ (2 * p) * ‖fourierL2 u ξ‖ ^ 2
  pow : Integrable fun x => ‖u x‖ ^ (s + 1)

/-- The sesquilinear form of `(-Δ)^p`, linear in `u`. -/
def form (p : ℕ) (u η : L2 d) : ℂ :=
  ∫ ξ, ((freq ξ ^ (2 * p) : ℝ) : ℂ) * (fourierL2 u ξ * conj (fourierL2 η ξ))

theorem Kin_nonneg (p : ℕ) (u : L2 d) : 0 ≤ Kin p u :=
  integral_nonneg fun ξ => mul_nonneg (pow_nonneg (freq_nonneg ξ) _) (sq_nonneg _)

theorem Pw_nonneg (q : ℝ) (u : L2 d) : 0 ≤ Pw q u :=
  integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

/-! ### Convolution estimates -/

theorem prod_right {k G : Rd → ℝ} (hk : Integrable k) (hG : Integrable G) :
    Integrable (fun z : Rd × Rd => G z.2 * k (z.1 - z.2)) (volume.prod volume) ∧
      ∫ z : Rd × Rd, G z.2 * k (z.1 - z.2) ∂(volume.prod volume) = (∫ x, G x) * ∫ x, k x := by
  have hmp := measurePreserving_prod_sub_swap (volume : Measure Rd) (volume : Measure Rd)
  have h1 := hG.mul_prod hk
  have h2 := hmp.integrable_comp h1.aestronglyMeasurable
  refine ⟨h2.2 h1, ?_⟩
  have h3 := integral_map hmp.aemeasurable (f := fun w : Rd × Rd => G w.1 * k w.2)
    (by rw [hmp.map_eq]; exact h1.aestronglyMeasurable)
  rw [hmp.map_eq, integral_prod_mul] at h3
  exact h3.symm

theorem prod_left {k G : Rd → ℝ} (hk : Integrable k) (hG : Integrable G) :
    Integrable (fun z : Rd × Rd => G z.1 * k (z.1 - z.2)) (volume.prod volume) ∧
      ∫ z : Rd × Rd, G z.1 * k (z.1 - z.2) ∂(volume.prod volume) = (∫ x, G x) * ∫ x, k x := by
  have h := prod_right (k := fun x => k (-x)) hk.comp_neg hG
  have e : (fun z : Rd × Rd => G z.1 * k (z.1 - z.2)) =
      (fun z : Rd × Rd => G z.2 * k (-(z.1 - z.2))) ∘ Prod.swap := by
    funext z; simp
  rw [e]
  refine ⟨h.1.swap, ?_⟩
  have := integral_prod_swap (μ := (volume : Measure Rd)) (ν := (volume : Measure Rd))
    (fun z : Rd × Rd => G z.2 * k (-(z.1 - z.2)))
  simp only [Function.comp_def]
  rw [this, h.2, integral_neg_eq_self]

/-- Cauchy–Schwarz with a weight. -/
theorem weight_cs {w g : Rd → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw : Integrable w)
    (h1 : Integrable fun x => w x * g x) (h2 : Integrable fun x => w x * g x ^ 2) :
    (∫ x, w x * g x) ^ 2 ≤ (∫ x, w x) * ∫ x, w x * g x ^ 2 := by
  obtain ⟨W, hW⟩ : ∃ W, W = ∫ x, w x := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ x, w x * g x := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ x, w x * g x ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := hW ▸ integral_nonneg hw0
  have key : ∀ t : ℝ, 0 ≤ B - 2 * t * A + t ^ 2 * W := by
    intro t
    have h3 : ∫ x, w x * (g x - t) ^ 2 = B - 2 * t * A + t ^ 2 * W := by
      have e : (fun x => w x * (g x - t) ^ 2) =
          fun x => w x * g x ^ 2 - 2 * t * (w x * g x) + t ^ 2 * w x := by funext x; ring
      rw [e, integral_add (f := fun x => w x * g x ^ 2 - 2 * t * (w x * g x))
        (h2.sub (h1.const_mul _)) (hw.const_mul _),
        integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const_mul, hA, hB, hW]
    rw [← h3]
    exact integral_nonneg fun x => mul_nonneg (hw0 x) (sq_nonneg _)
  rw [← hW, ← hA, ← hB]
  rcases hW0.eq_or_lt with h0 | h0
  · have hA0 : A = 0 := by
      by_contra hne
      have := key ((B + 1) / (2 * A))
      rw [← h0] at this
      have e : 2 * ((B + 1) / (2 * A)) * A = B + 1 := by field_simp
      rw [e] at this; linarith
    rw [hA0, ← h0]; simp
  · have := key (A / W)
    have e : B - 2 * (A / W) * A + (A / W) ^ 2 * W = B - A ^ 2 / W := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ h0] at this
    linarith

theorem integrable_freq_pow (χ : SchwartzMap Rd ℂ) (n : ℕ) :
    Integrable fun ξ => (1 + freq ξ) ^ n * ‖χ ξ‖ := by
  have h1 := (χ.integrable (μ := volume)).norm.const_mul ((2 : ℝ) ^ n)
  have h2 := (χ.integrable_pow_mul volume n).const_mul ((2 : ℝ) ^ n * (2 * Real.pi) ^ n)
  refine (h1.add h2).mono' (((continuous_const.add continuous_freq).pow n).mul
    χ.continuous.norm).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  have h0 := freq_nonneg ξ
  rw [Real.norm_of_nonneg (by positivity)]
  calc (1 + freq ξ) ^ n * ‖χ ξ‖ ≤ 2 ^ n * (1 + freq ξ ^ n) * ‖χ ξ‖ :=
        mul_le_mul_of_nonneg_right (one_add_pow_le h0 n) (norm_nonneg _)
    _ = _ := by simp only [freq, mul_pow, Pi.add_apply]; ring

/-! ### Multiplication by a test function on the Fourier side -/

/-- Multiplication by a Schwartz function on `L²`. -/
def mulS (ψ : SchwartzMap Rd ℂ) : L2 d →L[ℂ] L2 d :=
  mulL2 ψ ψ.continuous.aestronglyMeasurable (C := SchwartzMap.seminorm ℂ 0 0 ψ)
    fun x => ψ.norm_le_seminorm ℂ x

theorem coeFn_mulS (ψ : SchwartzMap Rd ℂ) (f : L2 d) :
    (mulS ψ f : Rd → ℂ) =ᵐ[volume] fun x => ψ x * f x := coeFn_mulL2 _ _ f

/-- The convolution `ψ̂ * g`. -/
def cv (ψ : SchwartzMap Rd ℂ) (g : L2 d) (ξ : Rd) : ℂ := ∫ η, fS ψ (ξ - η) * g η

theorem slice_int (χ : SchwartzMap Rd ℂ) (g : L2 d) (ξ : Rd) :
    Integrable (fun η => χ (ξ - η) * g η) := by
  have h1 : MemLp (fun η => χ (ξ - η)) 2 volume := by
    have h := (χ.memLp 2 volume).comp_measurePreserving
      (Measure.measurePreserving_sub_left (volume : Measure Rd) ξ)
    exact h
  have := h1.integrable_mul (Lp.memLp g)
  exact this

theorem slice_sq_int (χ : SchwartzMap Rd ℂ) (g : L2 d) (ξ : Rd) :
    Integrable (fun η => ‖χ (ξ - η)‖ * ‖g η‖ ^ 2) := by
  have h := (integrable_norm_sq_L2 g).bdd_mul' (f := fun η => ‖χ (ξ - η)‖)
    (c := SchwartzMap.seminorm ℂ 0 0 χ)
    (χ.continuous.norm.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun η => by rw [norm_norm]; exact χ.norm_le_seminorm ℂ _)
  exact h

theorem norm_cv_sq_le (ψ : SchwartzMap Rd ℂ) (g : L2 d) (ξ : Rd) :
    ‖cv ψ g ξ‖ ^ 2 ≤ (∫ η, ‖fS ψ η‖) * ∫ η, ‖fS ψ (ξ - η)‖ * ‖g η‖ ^ 2 := by
  have h1 : ‖cv ψ g ξ‖ ≤ ∫ η, ‖fS ψ (ξ - η)‖ * ‖g η‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_mul]
  have hI : Integrable fun η => ‖fS ψ (ξ - η)‖ :=
    ((fS ψ).integrable (μ := volume)).norm.comp_sub_left ξ
  have hi : Integrable fun η => ‖fS ψ (ξ - η)‖ * ‖g η‖ := by
    have := (slice_int (fS ψ) g ξ).norm
    simpa only [norm_mul] using this
  have h2 := weight_cs (fun η => norm_nonneg (fS ψ (ξ - η))) hI hi (slice_sq_int (fS ψ) g ξ)
  rw [integral_sub_left_eq_self (fun η => ‖fS ψ η‖)] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

theorem aesm_cv (ψ : SchwartzMap Rd ℂ) (g : L2 d) : AEStronglyMeasurable (cv ψ g) volume := by
  have h : AEStronglyMeasurable (fun z : Rd × Rd => fS ψ (z.1 - z.2) * g z.2)
      (volume.prod volume) :=
    ((fS ψ).continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g).comp_snd
  exact h.integral_prod_right'

/-- Weighted `L²` bound for the convolution. -/
theorem cv_weight (ψ : SchwartzMap Rd ℂ) (g : L2 d) (p : ℕ)
    (hg : Integrable fun ξ => freq ξ ^ (2 * p) * ‖g ξ‖ ^ 2) :
    Integrable (fun ξ => freq ξ ^ (2 * p) * ‖cv ψ g ξ‖ ^ 2) ∧
      ∫ ξ, freq ξ ^ (2 * p) * ‖cv ψ g ξ‖ ^ 2 ≤
        4 ^ p * (∫ η, ‖fS ψ η‖) * (∫ η, (1 + freq η) ^ (2 * p) * ‖fS ψ η‖) *
          (‖g‖ ^ 2 + ∫ ξ, freq ξ ^ (2 * p) * ‖g ξ‖ ^ 2) := by
  obtain ⟨I0, hI0⟩ : ∃ I, I = ∫ η, ‖fS ψ η‖ := ⟨_, rfl⟩
  have hI00 : 0 ≤ I0 := hI0 ▸ integral_nonneg fun _ => norm_nonneg _
  have hk := integrable_freq_pow (fS ψ) (2 * p)
  have hG : Integrable fun ξ => ‖g ξ‖ ^ 2 + freq ξ ^ (2 * p) * ‖g ξ‖ ^ 2 :=
    (integrable_norm_sq_L2 g).add hg
  obtain ⟨h1, h2⟩ := prod_right hk hG
  have h3 := h1.integral_prod_left
  have hbd : ∀ᵐ ξ : Rd, freq ξ ^ (2 * p) * ‖cv ψ g ξ‖ ^ 2 ≤ 4 ^ p * I0 *
      ∫ η, (‖g η‖ ^ 2 + freq η ^ (2 * p) * ‖g η‖ ^ 2) *
        ((1 + freq (ξ - η)) ^ (2 * p) * ‖fS ψ (ξ - η)‖) := by
    filter_upwards [h1.prod_right_ae] with ξ hξ
    have h4 := norm_cv_sq_le ψ g ξ
    rw [← hI0] at h4
    calc freq ξ ^ (2 * p) * ‖cv ψ g ξ‖ ^ 2
        ≤ freq ξ ^ (2 * p) * (I0 * ∫ η, ‖fS ψ (ξ - η)‖ * ‖g η‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (pow_nonneg (freq_nonneg ξ) _)
      _ = I0 * ∫ η, freq ξ ^ (2 * p) * (‖fS ψ (ξ - η)‖ * ‖g η‖ ^ 2) := by
          rw [integral_const_mul]; ring
      _ ≤ I0 * ∫ η, 4 ^ p * ((‖g η‖ ^ 2 + freq η ^ (2 * p) * ‖g η‖ ^ 2) *
            ((1 + freq (ξ - η)) ^ (2 * p) * ‖fS ψ (ξ - η)‖)) := by
          refine mul_le_mul_of_nonneg_left (integral_mono ((slice_sq_int (fS ψ) g ξ).const_mul _)
            (hξ.const_mul _) fun η => ?_) hI00
          have h5 := symbol_split (p := p) (freq_nonneg ξ) (freq_nonneg η) (freq_sub ξ η)
          calc freq ξ ^ (2 * p) * (‖fS ψ (ξ - η)‖ * ‖g η‖ ^ 2)
              ≤ 4 ^ p * (1 + freq (ξ - η)) ^ (2 * p) * (1 + freq η ^ (2 * p)) *
                  (‖fS ψ (ξ - η)‖ * ‖g η‖ ^ 2) := mul_le_mul_of_nonneg_right h5 (by positivity)
            _ = _ := by ring
      _ = _ := by rw [integral_const_mul]; ring
  have hint := h3.const_mul (4 ^ p * I0)
  have hm : AEStronglyMeasurable (fun ξ => freq ξ ^ (2 * p) * ‖cv ψ g ξ‖ ^ 2) volume :=
    (continuous_freq.pow _).aestronglyMeasurable.mul ((aesm_cv ψ g).norm.pow 2)
  have hi : Integrable (fun ξ => freq ξ ^ (2 * p) * ‖cv ψ g ξ‖ ^ 2) := by
    refine hint.mono' hm ?_
    filter_upwards [hbd] with ξ hξ
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (freq_nonneg ξ) _) (sq_nonneg _))]
    exact hξ
  refine ⟨hi, (integral_mono_ae hi hint hbd).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, ← integral_prod _ h1, h2, integral_add (integrable_norm_sq_L2 g) hg,
    ← SpectralConc.norm_sq_L2, ← hI0]
  ring

theorem memLp_cv (ψ : SchwartzMap Rd ℂ) (g : L2 d) : MemLp (cv ψ g) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (aesm_cv ψ g)).2 ?_
  have := (cv_weight ψ g 0 (by simpa using integrable_norm_sq_L2 g)).1
  simpa using this

theorem fourier_shift (ψ : SchwartzMap Rd ℂ) (ξ η : Rd) :
    fS ψ (ξ - η) = 𝓕 (fun x => (Real.fourierChar (inner ℝ x η) : ℂ) * ψ x) ξ := by
  rw [coe_fS, Real.fourierIntegral_eq, Real.fourierIntegral_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_sub_right]
  congr 3; ring

/-- **Convolution theorem** for a compactly supported test function and an `L²` function. -/
theorem fourier_mulS {ψ : SchwartzMap Rd ℂ} (hψ : HasCompactSupport ψ) (f : L2 d) :
    (fourierL2 (mulS ψ f) : Rd → ℂ) =ᵐ[volume] cv ψ (fourierL2 f) := by
  have hcv := memLp_cv ψ (fourierL2 f)
  have hχ : ∀ χ : SchwartzMap Rd ℂ, Integrable fun x => χ x * cv ψ (fourierL2 f) x := fun χ =>
    (χ.memLp 2 volume).integrable_mul hcv
  refine ae_eq_of_pairing ((Lp.memLp _).locallyIntegrable (by norm_num))
    (hcv.locallyIntegrable (by norm_num)) (fun χ => integrable_schwartz_mul χ _) hχ fun χ => ?_
  obtain ⟨g, hg⟩ : ∃ g : SchwartzMap Rd ℂ, ⇑g = fun x => fS χ x * ψ x :=
    ⟨schwartzOfCompact (fun x => fS χ x * ψ x) ((fS χ).smooth'.mul ψ.smooth') hψ.mul_left, rfl⟩
  have h1 : ∫ x, χ x * fourierL2 (mulS ψ f) x = ∫ η, fSi g η * fourierL2 f η := by
    rw [integral_mul_fourierL2, integral_mul_fourierL2, fS_fSi]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulS ψ f] with x hx
    rw [hx, hg]; ring
  have h2 : ∀ η, fSi g η = ∫ ξ, χ ξ * fS ψ (ξ - η) := by
    intro η
    have hi : Integrable fun x => (Real.fourierChar (inner ℝ x η) : ℂ) * ψ x := by
      refine ((ψ.integrable (μ := volume)).bdd_mul' (c := 1) ?_ (Eventually.of_forall fun x => ?_))
      · exact (Continuous.comp (by fun_prop : Continuous fun z : Circle => (z : ℂ))
          (Real.continuous_fourierChar.comp (by fun_prop))).aestronglyMeasurable
      · rw [Circle.norm_coe]
    simp only [fourier_shift]
    rw [← integral_fourier_mul_eq χ.integrable hi, coe_fSi, Real.fourierIntegralInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    rw [hg, coe_fS]; ring
  have hprod : Integrable (fun z : Rd × Rd => χ z.1 * (fS ψ (z.1 - z.2) * fourierL2 f z.2))
      (volume.prod volume) := by
    have hk := (fS ψ).integrable (μ := volume) |>.norm
    have a1 := (prod_left hk ((χ.memLp 2 volume).integrable_norm_pow (by norm_num))).1
    have a2 := (prod_right hk (integrable_norm_sq_L2 (fourierL2 f))).1
    refine (a1.add a2).mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact χ.continuous.aestronglyMeasurable.comp_fst.mul
        (((fS ψ).continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _).comp_snd)
    · simp only [norm_mul, Pi.add_apply]
      have h0 := norm_nonneg (fS ψ (z.1 - z.2))
      norm_num
      nlinarith [sq_nonneg (‖χ z.1‖ - ‖fourierL2 f z.2‖), sq_nonneg ‖χ z.1‖,
        sq_nonneg ‖fourierL2 f z.2‖, mul_nonneg h0 (sq_nonneg (‖χ z.1‖ - ‖fourierL2 f z.2‖)),
        mul_nonneg h0 (sq_nonneg ‖χ z.1‖), mul_nonneg h0 (sq_nonneg ‖fourierL2 f z.2‖)]
  rw [h1]
  calc ∫ η, fSi g η * fourierL2 f η
      = ∫ η, ∫ ξ, χ ξ * (fS ψ (ξ - η) * fourierL2 f η) := by
        refine integral_congr_ae (Eventually.of_forall fun η => ?_)
        simp only
        rw [h2, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only; ring
    _ = ∫ ξ, ∫ η, χ ξ * (fS ψ (ξ - η) * fourierL2 f η) :=
        (integral_integral_swap (f := fun ξ η => χ ξ * (fS ψ (ξ - η) * fourierL2 f η)) hprod).symm
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only
        rw [integral_const_mul]; rfl

/-- The `H^p` bound for multiplication by a test function. -/
theorem kin_mulS {ψ : SchwartzMap Rd ℂ} (hψ : HasCompactSupport ψ) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : L2 d, Integrable (fun ξ => freq ξ ^ (2 * p) * ‖fourierL2 f ξ‖ ^ 2) →
      Integrable (fun ξ => freq ξ ^ (2 * p) * ‖fourierL2 (mulS ψ f) ξ‖ ^ 2) ∧
        Kin p (mulS ψ f) ≤ C * (‖f‖ ^ 2 + Kin p f) := by
  refine ⟨4 ^ p * (∫ η, ‖fS ψ η‖) * (∫ η, (1 + freq η) ^ (2 * p) * ‖fS ψ η‖),
    mul_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))
      (integral_nonneg fun η => mul_nonneg (pow_nonneg (by linarith [freq_nonneg η]) _)
        (norm_nonneg _)), fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := cv_weight ψ (fourierL2 f) p hf
  have e : (fun ξ => freq ξ ^ (2 * p) * ‖fourierL2 (mulS ψ f) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ => freq ξ ^ (2 * p) * ‖cv ψ (fourierL2 f) ξ‖ ^ 2 := by
    filter_upwards [fourier_mulS hψ f] with ξ hξ; rw [hξ]
  refine ⟨h1.congr e.symm, ?_⟩
  rw [Kin, integral_congr_ae e]
  rw [fourierL2.norm_map] at h2
  exact h2

end ReyesMath.GC03
