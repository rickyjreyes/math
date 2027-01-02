import MathProofs.GC03Space

/-!
# The commutator estimate and continuity of the energy pairing

`im_form_le`: for real `ψ ∈ C_c^∞` and `0 < ε ≤ 1`,
`|Im ⟨(-Δ)^p f, ψ f⟩| ≤ C (ε ‖(-Δ)^{p/2}f‖² + ε^{-(2p-1)} ‖f‖²)`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

theorem fS_neg {ψ : SchwartzMap Rd ℂ} (hr : ∀ x, conj (ψ x) = ψ x) (ζ : Rd) :
    conj (fS ψ ζ) = fS ψ (-ζ) := by
  rw [coe_fS, Real.fourierIntegral_eq, Real.fourierIntegral_eq, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul]
  rw [hr, inner_neg_right, neg_neg, ← conj_fourierChar' , Complex.conj_conj]

/-- The double integrand of `⟨(-Δ)^p f, ψ f⟩`. -/
def Φ (p : ℕ) (ψ : SchwartzMap Rd ℂ) (g : L2 d) (z : Rd × Rd) : ℂ :=
  ((freq z.1 ^ (2 * p) : ℝ) : ℂ) * (g z.1 * conj (fS ψ (z.1 - z.2) * g z.2))

theorem aesm_Φ (p : ℕ) (ψ : SchwartzMap Rd ℂ) (g : L2 d) :
    AEStronglyMeasurable (Φ p ψ g) (volume.prod volume) := by
  have h1 : Continuous fun z : Rd × Rd => ((freq z.1 ^ (2 * p) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_freq.comp continuous_fst).pow _)
  have h2 : Continuous fun z : Rd × Rd => fS ψ (z.1 - z.2) :=
    (fS ψ).continuous.comp (continuous_fst.sub continuous_snd)
  exact h1.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable g).comp_fst.mul
    (Complex.continuous_conj.comp_aestronglyMeasurable
      (h2.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g).comp_snd)))

theorem norm_Φ (p : ℕ) (ψ : SchwartzMap Rd ℂ) (g : L2 d) (z : Rd × Rd) :
    ‖Φ p ψ g z‖ = freq z.1 ^ (2 * p) * (‖g z.1‖ * ‖g z.2‖) * ‖fS ψ (z.1 - z.2)‖ := by
  rw [Φ, norm_mul, norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (freq_nonneg _) _)]
  ring

theorem integrable_Φ (p : ℕ) (ψ : SchwartzMap Rd ℂ) (g : L2 d)
    (hg : Integrable fun ξ => freq ξ ^ (2 * p) * ‖g ξ‖ ^ 2) :
    Integrable (Φ p ψ g) (volume.prod volume) := by
  have hk := integrable_freq_pow (fS ψ) (2 * p)
  have hk1 := ((fS ψ).integrable (μ := volume)).norm
  have a1 := (prod_left hk1 hg).1
  have a2 := (prod_right hk ((integrable_norm_sq_L2 g).add hg)).1
  refine (a1.add (a2.const_mul (4 ^ p))).mono' (aesm_Φ p ψ g) (Eventually.of_forall fun z => ?_)
  rw [norm_Φ]
  simp only [Pi.add_apply]
  obtain ⟨a, ha⟩ : ∃ a, a = freq z.1 := ⟨_, rfl⟩
  have h5 := symbol_split (p := p) (freq_nonneg z.1) (freq_nonneg z.2) (freq_sub z.1 z.2)
  have h6 := freq_nonneg (z.1 - z.2)
  have h7 : 0 ≤ freq z.1 ^ (2 * p) := pow_nonneg (freq_nonneg _) _
  have h8 : freq z.1 ^ (2 * p) * (‖g z.1‖ * ‖g z.2‖) ≤
      freq z.1 ^ (2 * p) * ‖g z.1‖ ^ 2 + freq z.1 ^ (2 * p) * ‖g z.2‖ ^ 2 := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ h7
    nlinarith [sq_nonneg (‖g z.1‖ - ‖g z.2‖), sq_nonneg ‖g z.1‖, sq_nonneg ‖g z.2‖]
  calc _ ≤ (freq z.1 ^ (2 * p) * ‖g z.1‖ ^ 2 + freq z.1 ^ (2 * p) * ‖g z.2‖ ^ 2) *
        ‖fS ψ (z.1 - z.2)‖ := mul_le_mul_of_nonneg_right h8 (norm_nonneg _)
    _ ≤ (freq z.1 ^ (2 * p) * ‖g z.1‖ ^ 2 + 4 ^ p * (1 + freq (z.1 - z.2)) ^ (2 * p) *
        (1 + freq z.2 ^ (2 * p)) * ‖g z.2‖ ^ 2) * ‖fS ψ (z.1 - z.2)‖ := by gcongr
    _ = _ := by ring

theorem form_eq (p : ℕ) {ψ : SchwartzMap Rd ℂ} (hψ : HasCompactSupport ψ) (f : L2 d)
    (hf : Integrable fun ξ => freq ξ ^ (2 * p) * ‖fourierL2 f ξ‖ ^ 2) :
    form p f (mulS ψ f) = ∫ z, Φ p ψ (fourierL2 f) z ∂(volume.prod volume) := by
  rw [integral_prod _ (integrable_Φ p ψ _ hf), form]
  refine integral_congr_ae ?_
  filter_upwards [fourier_mulS hψ f] with ξ hξ
  rw [hξ, cv, ← integral_conj, ← integral_const_mul, ← integral_const_mul]
  rfl

/-- **Commutator estimate.** -/
theorem im_form_le {p : ℕ} (hp : 1 ≤ p) {ψ : SchwartzMap Rd ℂ} (hψ : HasCompactSupport ψ)
    (hr : ∀ x, conj (ψ x) = ψ x) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : L2 d) (ε : ℝ), 0 < ε → ε ≤ 1 →
      Integrable (fun ξ => freq ξ ^ (2 * p) * ‖fourierL2 f ξ‖ ^ 2) →
        |(form p f (mulS ψ f)).im| ≤ C * (ε * Kin p f + (ε⁻¹) ^ (2 * p - 1) * ‖f‖ ^ 2) := by
  have hk := integrable_freq_pow (fS ψ) p
  have hk0 : 0 ≤ ∫ ξ, (1 + freq ξ) ^ p * ‖fS ψ ξ‖ := integral_nonneg fun η =>
    mul_nonneg (pow_nonneg (by linarith [freq_nonneg η]) _) (norm_nonneg _)
  refine ⟨p * 4 ^ p * ∫ ξ, (1 + freq ξ) ^ p * ‖fS ψ ξ‖, by positivity, fun f ε hε hε1 hf => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g = fourierL2 f := ⟨_, rfl⟩
  rw [form_eq p hψ f hf, ← hg]
  rw [← hg] at hf
  have hΦ := integrable_Φ p ψ g hf
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ z, Φ p ψ g z ∂(volume.prod volume) := ⟨_, rfl⟩
  have h1 : conj A = ∫ z : Rd × Rd, conj (Φ p ψ g z.swap) ∂(volume.prod volume) := by
    rw [hA, ← integral_conj]
    exact (integral_prod_swap (μ := (volume : Measure Rd)) (ν := (volume : Measure Rd))
      (fun z => conj (Φ p ψ g z))).symm
  have hΦ' : Integrable (fun z : Rd × Rd => conj (Φ p ψ g z.swap)) (volume.prod volume) := by
    have := hΦ.swap
    exact (integrable_norm_iff (Complex.continuous_conj.comp_aestronglyMeasurable
      this.aestronglyMeasurable)).1 (by simpa [RCLike.norm_conj] using this.norm)
  have h2 : A - conj A = ∫ z : Rd × Rd, (Φ p ψ g z - conj (Φ p ψ g z.swap))
      ∂(volume.prod volume) := by rw [integral_sub hΦ hΦ', ← h1, hA]
  have h3 : ∀ z : Rd × Rd, ‖Φ p ψ g z - conj (Φ p ψ g z.swap)‖ =
      |freq z.1 ^ (2 * p) - freq z.2 ^ (2 * p)| * (‖g z.1‖ * ‖g z.2‖) * ‖fS ψ (z.1 - z.2)‖ := by
    intro z
    have e : Φ p ψ g z - conj (Φ p ψ g z.swap) =
        ((freq z.1 ^ (2 * p) - freq z.2 ^ (2 * p) : ℝ) : ℂ) *
          (g z.1 * conj (fS ψ (z.1 - z.2) * g z.2)) := by
      simp only [Φ, Prod.fst_swap, Prod.snd_swap, map_mul, Complex.conj_conj, Complex.conj_ofReal]
      rw [show z.2 - z.1 = -(z.1 - z.2) by abel, ← fS_neg hr]
      push_cast; ring
    rw [e, norm_mul, norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    ring
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (ε⁻¹) ^ (2 * p - 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hG : Integrable fun ξ => ε * (freq ξ ^ (2 * p) * ‖g ξ‖ ^ 2) + δ * ‖g ξ‖ ^ 2 :=
    (hf.const_mul _).add ((integrable_norm_sq_L2 g).const_mul _)
  have hGi : ∫ ξ, (ε * (freq ξ ^ (2 * p) * ‖g ξ‖ ^ 2) + δ * ‖g ξ‖ ^ 2) =
      ε * Kin p f + δ * ‖f‖ ^ 2 := by
    rw [integral_add (hf.const_mul _) ((integrable_norm_sq_L2 g).const_mul _), integral_const_mul,
      integral_const_mul, ← SpectralConc.norm_sq_L2, Kin, hg, fourierL2.norm_map]
  obtain ⟨b1, b2⟩ := prod_left hk hG
  obtain ⟨b3, b4⟩ := prod_right hk hG
  have h4 : ‖A - conj A‖ ≤ p * 4 ^ p * (2 * ((ε * Kin p f + δ * ‖f‖ ^ 2) *
      ∫ ξ, (1 + freq ξ) ^ p * ‖fS ψ ξ‖)) := by
    rw [h2]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc _ ≤ ∫ z : Rd × Rd, p * 4 ^ p *
          ((ε * (freq z.1 ^ (2 * p) * ‖g z.1‖ ^ 2) + δ * ‖g z.1‖ ^ 2) *
              ((1 + freq (z.1 - z.2)) ^ p * ‖fS ψ (z.1 - z.2)‖) +
            (ε * (freq z.2 ^ (2 * p) * ‖g z.2‖ ^ 2) + δ * ‖g z.2‖ ^ 2) *
              ((1 + freq (z.1 - z.2)) ^ p * ‖fS ψ (z.1 - z.2)‖)) ∂(volume.prod volume) := by
          refine integral_mono (hΦ.sub hΦ').norm ((b1.add b3).const_mul _) fun z => ?_
          simp only
          rw [h3]
          have h5 := symbol_diff hp (freq_nonneg z.1) (freq_nonneg z.2) (freq_sub z.1 z.2)
            (norm_nonneg (g z.1)) (norm_nonneg (g z.2)) hε hε1
          rw [← hδ] at h5
          calc _ ≤ _ := mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
            _ = _ := by ring
      _ = _ := by rw [integral_const_mul, integral_add b1 b3, b2, b4, hGi]; ring
  have h6 : A - conj A = ((2 * A.im : ℝ) : ℂ) * I := by
    rw [Complex.sub_conj]
  rw [← hA]
  rw [h6, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_two] at h4
  rw [← hδ]
  linarith [h4]

end ReyesMath.GC03
