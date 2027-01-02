import MathProofs.GC03Product

/-!
# The relative energy estimate

Let `v` be a weak energy solution of `i v_t = δ (-Δ)^p v - β|v|^{r-1}v + γ|v|^{s-1}v` with
initial value a real profile `a ≥ 0`.  For `T ≥ 1`, `δ ≤ 1` and small `β`,
`δ ‖(-Δ)^{p/2} v(t)‖² + ∫ rel s |v(t)| a ≤ C (δ T^{2p} + |β|)` on `[0,T]` (`relative_bound`).
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-! ### Test functions belong to the energy space -/

theorem inX_toL2 (p : ℕ) {s : ℝ} (hs : 1 < s) (χ : SchwartzMap Rd ℂ) : InX p s (toL2 χ) where
  kin := by
    have h2 := integrable_freq_pow (fS χ) (2 * p)
    have h3 := h2.const_mul (SchwartzMap.seminorm ℂ 0 0 (fS χ))
    refine h3.mono' ((continuous_freq.pow _).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)) ?_
    rw [fourierL2_toL2]
    filter_upwards [coeFn_toL2 (fS χ)] with ξ hξ
    have h4 := freq_nonneg ξ
    have h5 := (fS χ).norm_le_seminorm ℂ ξ
    rw [hξ, Real.norm_of_nonneg (by positivity)]
    calc freq ξ ^ (2 * p) * ‖fS χ ξ‖ ^ 2 = ‖fS χ ξ‖ * (freq ξ ^ (2 * p) * ‖fS χ ξ‖) := by ring
      _ ≤ SchwartzMap.seminorm ℂ 0 0 (fS χ) * ((1 + freq ξ) ^ (2 * p) * ‖fS χ ξ‖) := by
          gcongr
          linarith
  pow := by
    have h1 := (χ.memLp (ENNReal.ofReal (s + 1)) volume).integrable_norm_rpow
      (by simp; linarith) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by linarith)] at h1
    refine h1.congr ?_
    filter_upwards [coeFn_toL2 χ] with x hx
    rw [hx]

/-! ### Weak continuity -/

theorem WeakSol.weakly_continuous {p : ℕ} {δ β γ r s T : ℝ} {u : ℝ → L2 d}
    (h : WeakSol p δ β γ r s T u) (hs : 1 < s) (hT : 0 ≤ T) (ζ : L2 d) {τ : ℝ}
    (hτ : τ ∈ Icc 0 T) :
    Tendsto (fun t => inner ℂ (u t) ζ) (𝓝[Icc 0 T] τ) (𝓝 (inner ℂ (u τ) ζ)) := by
  have key : ∀ χ : SchwartzMap Rd ℂ,
      Tendsto (fun t => inner ℂ (u t) (toL2 χ)) (𝓝[Icc 0 T] τ) (𝓝 (inner ℂ (u τ) (toL2 χ))) := by
    intro χ
    have h1 := inX_toL2 p hs χ
    have h2 : ContinuousOn (fun t => ∫ x in (0 : ℝ)..t, rhs p δ β γ r s (u x) (toL2 χ)) (Icc 0 T) := by
      have := intervalIntegral.continuousOn_primitive_interval' (h.int _ h1) left_mem_uIcc
      rwa [uIcc_of_le hT] at this
    have h3 : ∀ t ∈ Icc 0 T, inner ℂ (u t) (toL2 χ) =
        conj (inner ℂ (toL2 χ) (u 0) + ∫ x in (0 : ℝ)..t, rhs p δ β γ r s (u x) (toL2 χ)) := by
      intro t ht
      rw [← h.weak _ h1 t ht, add_sub_cancel, inner_conj_symm]
    rw [h3 τ hτ]
    refine Tendsto.congr' (f₁ := fun t => conj (inner ℂ (toL2 χ) (u 0) +
      ∫ x in (0 : ℝ)..t, rhs p δ β γ r s (u x) (toL2 χ))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using (h3 t ht).symm
    · exact (Complex.continuous_conj.tendsto _).comp (tendsto_const_nhds.add (h2 τ hτ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA⟩ : ∃ A, A = ‖u 0‖ + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨χ, hχ⟩ := denseRange_toL2.exists_dist_lt ζ (show 0 < ε / (4 * A) by positivity)
  rw [dist_eq_norm] at hχ
  have h4 : ∀ t ∈ Icc 0 T, ‖inner ℂ (u t) ζ - inner ℂ (u t) (toL2 χ)‖ ≤ ε / 4 := by
    intro t ht
    rw [← inner_sub_right]
    calc _ ≤ ‖u t‖ * ‖ζ - toL2 χ‖ := norm_inner_le_norm _ _
      _ ≤ A * (ε / (4 * A)) := by
          gcongr
          rw [hA]; linarith [h.mass t ht]
      _ = ε / 4 := by field_simp
  filter_upwards [Metric.tendsto_nhds.1 (key χ) (ε / 4) (by positivity), self_mem_nhdsWithin]
    with t h5 ht
  rw [dist_eq_norm] at h5 ⊢
  have h6 := h4 t ht
  have h7 := h4 τ hτ
  rw [norm_sub_rev] at h7
  calc ‖inner ℂ (u t) ζ - inner ℂ (u τ) ζ‖ = ‖(inner ℂ (u t) ζ - inner ℂ (u t) (toL2 χ)) +
        (inner ℂ (u t) (toL2 χ) - inner ℂ (u τ) (toL2 χ)) +
        (inner ℂ (u τ) (toL2 χ) - inner ℂ (u τ) ζ)‖ := by congr 1; ring
    _ ≤ _ := norm_add₃_le
    _ < ε := by linarith

/-! ### Multiplication by a real test function -/

theorem inner_mulS {ψ : SchwartzMap Rd ℂ} (hr : ∀ x, conj (ψ x) = ψ x) (f g : L2 d) :
    inner ℂ f (mulS ψ g) = inner ℂ (mulS ψ f) g := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulS ψ f, coeFn_mulS ψ g] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, hr]; ring

theorem bd_mulS {ψ : SchwartzMap Rd ℂ} (hψ : HasCompactSupport ψ) (p : ℕ) {s : ℝ} (hs : 1 < s)
    (B : ℝ) : ∃ B' : ℝ, B ≤ B' ∧ ∀ f ∈ Bd (d := d) p s B, mulS ψ f ∈ Bd (d := d) p s B' := by
  obtain ⟨C, hC0, hC⟩ := kin_mulS hψ p
  obtain ⟨A, hA⟩ : ∃ A, A = SchwartzMap.seminorm ℂ 0 0 ψ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ apply_nonneg _ _
  have hn : ∀ x, ‖ψ x‖ ≤ A := fun x => hA ▸ ψ.norm_le_seminorm ℂ x
  refine ⟨|B| + A * |B| + C * (B ^ 2 + |B|) + A ^ (s + 1) * |B|, ?_, fun f hf => ?_⟩
  · have : 0 ≤ A * |B| + C * (B ^ 2 + |B|) + A ^ (s + 1) * |B| := by positivity
    linarith [le_abs_self B]
  have hB : 0 ≤ B := (norm_nonneg _).trans hf.2.1
  have hpt : ∀ᵐ x ∂(volume : Measure Rd), ‖mulS ψ f x‖ ^ (s + 1) ≤ A ^ (s + 1) * ‖f x‖ ^ (s + 1) := by
    filter_upwards [coeFn_mulS ψ f] with x hx
    rw [hx, norm_mul, ← Real.mul_rpow hA0 (norm_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right (hn x) (norm_nonneg _))
      (by linarith)
  have hi : Integrable fun x => ‖mulS ψ f x‖ ^ (s + 1) := by
    refine (hf.1.pow.const_mul (A ^ (s + 1))).mono' ?_ ?_
    · exact ((Lp.aestronglyMeasurable (mulS ψ f)).norm.aemeasurable.pow_const _).aestronglyMeasurable
    · filter_upwards [hpt] with x hx
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  obtain ⟨k1, k2⟩ := hC f hf.1.kin
  rw [abs_of_nonneg hB]
  have e1 : 0 ≤ A * B := by positivity
  have e2 : 0 ≤ C * (B ^ 2 + B) := by positivity
  have e3 : 0 ≤ A ^ (s + 1) * B := by positivity
  refine ⟨⟨k1, hi⟩, ?_, ?_, ?_⟩
  · have h1 : ‖mulS ψ f‖ ≤ A * ‖f‖ := by
      rw [hA]; exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (FMult.opNorm_mulL2_le _ _ _) (norm_nonneg _))
    have := mul_le_mul_of_nonneg_left hf.2.1 hA0
    linarith
  · have h2 := pow_le_pow_left₀ (norm_nonneg _) hf.2.1 2
    have := mul_le_mul_of_nonneg_left (add_le_add h2 hf.2.2.1) hC0
    linarith
  · have h3 : Pw (s + 1) (mulS ψ f) ≤ A ^ (s + 1) * Pw (s + 1) f := by
      rw [Pw, Pw, ← integral_const_mul]
      exact integral_mono_ae hi (hf.1.pow.const_mul _) hpt
    have := mul_le_mul_of_nonneg_left hf.2.2.2 (Real.rpow_nonneg hA0 (s + 1))
    linarith

theorem pr_mulS_im {ψ : SchwartzMap Rd ℂ} (hr : ∀ x, conj (ψ x) = ψ x) (β γ r s : ℝ) (f : L2 d) :
    (pr β γ r s f (mulS ψ f)).im = 0 := by
  have h1 : conj (pr β γ r s f (mulS ψ f)) = pr β γ r s f (mulS ψ f) := by
    rw [pr, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulS ψ f] with x hx
    rw [hx, Fnl]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, hr]
    ring
  exact Complex.conj_eq_iff_im.1 h1

/-- The weighted mass `∫ ψ|f|²`. -/
def Nw (ψ : SchwartzMap Rd ℂ) (f : L2 d) : ℝ := (inner ℂ (mulS ψ f) f).re

/-- The evolution of `∫ ψ|v|²` along a weak energy solution. -/
theorem weighted_mass {p : ℕ} {δ β γ r s T : ℝ} {v : ℝ → L2 d} (hr : 1 < r) (hrs : r < s)
    (h : WeakSol p δ β γ r s T v) (hT : 0 < T) {B : ℝ} (hB : ∀ t ∈ Icc 0 T, v t ∈ Bd (d := d) p s B)
    {ψ : SchwartzMap Rd ℂ} (hψ : HasCompactSupport ψ) (hψr : ∀ x, conj (ψ x) = ψ x) {J : ℝ}
    (hJ : ∀ t ∈ Icc 0 T, |(form p (v t) (mulS ψ (v t))).im| ≤ J) :
    |Nw ψ (v T) - Nw ψ (v 0)| ≤ 2 * |δ| * J * T := by
  have hs := hr.trans hrs
  obtain ⟨B₁, hB₁, hm₁⟩ := bd_mulS hψ p hs B
  obtain ⟨B₂, hB₂, hm₂⟩ := bd_mulS hψ p hs B₁
  have hmono : ∀ {b b' : ℝ}, b ≤ b' → ∀ f ∈ Bd (d := d) p s b, f ∈ Bd (d := d) p s b' :=
    fun hbb f hf => ⟨hf.1, hf.2.1.trans hbb, hf.2.2.1.trans hbb, hf.2.2.2.trans hbb⟩
  obtain ⟨C, hC⟩ := rhs_bound (d := d) (p := p) (δ := δ) (β := β) (γ := γ) hr hrs B₂
  have hv₁ : ∀ t ∈ Icc 0 T, v t ∈ Bd (d := d) p s B₁ := fun t ht => hmono hB₁ _ (hB t ht)
  have hv₂ : ∀ t ∈ Icc 0 T, v t ∈ Bd (d := d) p s B₂ := fun t ht => hmono hB₂ _ (hv₁ t ht)
  have hw : ∀ τ ∈ Icc 0 T, Tendsto (fun t => rhs p δ β γ r s (v τ) (mulS ψ (v t)))
      (𝓝[Icc 0 T] τ) (𝓝 (rhs p δ β γ r s (v τ) (mulS ψ (v τ)))) := by
    intro τ hτ
    refine tendsto_rhs hr hrs (hB τ hτ).1 (B := B₁) ?_ (hm₁ _ (hB τ hτ)) fun ζ => ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using hm₁ _ (hB t ht)
    · have := h.weakly_continuous hs hT.le (mulS ψ ζ) hτ
      simpa only [inner_mulS hψr] using this
  have key := product_rule (𝒦 := Bd (d := d) p s B₁) (y := v) (z := fun t => mulS ψ (v t))
    (R := fun τ η => rhs p δ β γ r s (v τ) η) (Q := fun τ η => rhs p δ β γ r s (v τ) (mulS ψ η))
    (B := C) hT hv₁ (fun t ht => hm₁ _ (hB t ht)) (fun η hη => h.int η hη.1)
    (fun η hη => h.weak η hη.1) (fun η hη => h.int _ (hm₂ η hη).1)
    (fun η hη t ht => by
      rw [inner_mulS hψr, inner_mulS hψr]; exact h.weak _ (hm₂ η hη).1 t ht)
    (fun τ hτ η hη => hC _ (hv₂ τ hτ) _ (hmono hB₂ _ hη))
    (fun τ hτ η hη => hC _ (hv₂ τ hτ) _ (hm₂ η hη)) hw hw
  have h1 : ∀ τ, rhs p δ β γ r s (v τ) (mulS ψ (v τ)) +
      conj (rhs p δ β γ r s (v τ) (mulS ψ (v τ))) =
        ((2 * δ * (form p (v τ) (mulS ψ (v τ))).im : ℝ) : ℂ) := by
    intro τ
    rw [Complex.add_conj]
    congr 1
    have h2 : (rhs p δ β γ r s (v τ) (mulS ψ (v τ))).re =
        δ * (form p (v τ) (mulS ψ (v τ))).im := by
      rw [rhs, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, Complex.add_im,
        pr_mulS_im hψr, add_zero, Complex.im_ofReal_mul]
    rw [h2]; ring
  simp only [h1] at key
  have h3 : Nw ψ (v T) - Nw ψ (v 0) =
      (∫ τ in (0 : ℝ)..T, ((2 * δ * (form p (v τ) (mulS ψ (v τ))).im : ℝ) : ℂ)).re := by
    rw [← key, Complex.sub_re]; rfl
  rw [h3]
  refine (Complex.abs_re_le_norm _).trans ?_
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
    (f := fun τ => ((2 * δ * (form p (v τ) (mulS ψ (v τ))).im : ℝ) : ℂ)) (C := 2 * |δ| * J)
    fun τ hτ => by
      rw [uIoc_of_le hT.le] at hτ
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (hJ τ ⟨hτ.1.le, hτ.2⟩) (by positivity)
  rwa [sub_zero, abs_of_pos hT] at h4

end ReyesMath.GC03
