import MathProofs.GC22Ode
import MathProofs.FourierMultiplierL2
import MathProofs.FreeEvolution

/-!
# GC22, part 2: constant-coefficient operators, their symbols and weak solutions

* `pd P φ = P(∇)φ` and its formal adjoint `adj P φ` on Schwartz functions, with the symbol
  `sym P ξ = P(iξ)` (`FU_pd`, `FU_adj`).
* `ae_sym_ne_zero`: the symbol of a nonzero polynomial vanishes only on a null set.
* `IsSol P T g U`: `U j = ∂ₜ^j u`, `j ≤ n`, solves `∑_{j ≤ n+1} P_j(∇) ∂ₜ^j u = 0` on `[0,T]` in the
  sense of distributions, with data `g`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC22
open Sobolev SpectralConc FMult

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-! ### Symbols -/

/-- The symbol `P(iξ)` of `P(∇)`. -/
def sym (P : MvPolynomial (Fin d) ℂ) (ξ : Rd) : ℂ := MvPolynomial.eval (fun i => I * (ξ i : ℂ)) P

theorem continuous_sym (P : MvPolynomial (Fin d) ℂ) : Continuous (sym P) := by
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
  fun_prop

theorem sym_eq (P : MvPolynomial (Fin d) ℂ) (ξ : Rd) :
    sym P ξ = ∑ α ∈ P.support, P.coeff α * ∏ i, (I * (ξ i : ℂ)) ^ α i := MvPolynomial.eval_eq' _ _

theorem sym_growth (P : MvPolynomial (Fin d) ℂ) :
    ∃ C, 0 ≤ C ∧ ∃ k : ℕ, ∀ ξ : Rd, ‖sym P ξ‖ ≤ C * bw ξ ^ k := by
  refine ⟨∑ α ∈ P.support, ‖P.coeff α‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    P.support.sup fun α => ∑ i, α i, fun ξ => ?_⟩
  rw [sym_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]
  have h1 : ∀ i, ‖(I * (ξ i : ℂ)) ^ α i‖ ≤ bw ξ ^ α i := fun i => by
    rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have h2 := EuclideanSpace.norm_sq_eq ξ
    have h3 : ‖ξ i‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [h2]; exact Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h4 : ‖ξ i‖ ≤ ‖ξ‖ := abs_le_of_sq_le_sq' h3 (norm_nonneg _) |>.2
    rw [bw]; nlinarith [norm_nonneg ξ, sq_nonneg (‖ξ‖ - 1)]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => h1 i).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ (one_le_bw ξ) (Finset.le_sup (f := fun α : Fin d →₀ ℕ => ∑ i, α i) hα)

/-- The zero set of a nonzero polynomial is a null set. -/
theorem volume_zeros_pi : ∀ {d : ℕ} {P : MvPolynomial (Fin d) ℂ}, P ≠ 0 →
    volume {x : Fin d → ℝ | MvPolynomial.eval (fun i => I * (x i : ℂ)) P = 0} = 0 := by
  intro d
  induction d with
  | zero =>
    intro P hP
    have h : {x : Fin 0 → ℝ | MvPolynomial.eval (fun i => I * (x i : ℂ)) P = 0} = ∅ := by
      ext x
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro hx
      apply hP
      rw [MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.eval_C] at hx
      rw [MvPolynomial.eq_C_of_isEmpty P, hx, MvPolynomial.C_0]
    rw [h, measure_empty]
  | succ d ih =>
    intro P hP
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = MvPolynomial.finSuccEquiv ℂ d P := ⟨_, rfl⟩
    have hQ0 : Q ≠ 0 := by
      rw [hQ]; exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℂ d).injective).2 hP
    have hc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQ0
    have hcl : IsClosed {x : Fin (d + 1) → ℝ | MvPolynomial.eval (fun i => I * (x i : ℂ)) P = 0} :=
      isClosed_eq ((MvPolynomial.continuous_eval P).comp (by fun_prop)) continuous_const
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
    rw [← hmp.measure_preimage hcl.measurableSet.nullMeasurableSet]
    have hms := hmp.measurable hcl.measurableSet
    rw [Measure.volume_eq_prod, ← Measure.prod_swap,
      Measure.map_apply measurable_swap hms, Measure.measure_prod_null (measurable_swap hms)]
    have h1 := ih hc
    have h2 : ∀ᵐ y : Fin d → ℝ, MvPolynomial.eval (fun i => I * (y i : ℂ)) Q.leadingCoeff ≠ 0 := by
      rw [ae_iff]; simpa using h1
    filter_upwards [h2] with y hy
    have h3 : Polynomial.map (MvPolynomial.eval fun i => I * (y i : ℂ)) Q ≠ 0 := fun h => by
      have h0 : (Polynomial.map (MvPolynomial.eval fun i => I * (y i : ℂ)) Q).coeff Q.natDegree = 0 := by
        rw [h, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map] at h0
      exact hy h0
    refine measure_mono_null (t := (fun z : ℝ => I * (z : ℂ)) ⁻¹'
      ((Polynomial.map (MvPolynomial.eval fun i => I * (y i : ℂ)) Q).roots.toFinset : Set ℂ)) ?_ ?_
    · intro z hz
      have h4 : MvPolynomial.eval (fun i => I * ((Fin.cons z y : Fin (d + 1) → ℝ) i : ℂ)) P = 0 := by
        have h6 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm (z, y) =
            (Fin.cons z y : Fin (d + 1) → ℝ) := by
          rw [← Fin.insertNth_zero']; rfl
        have h7 : MvPolynomial.eval (fun i => I *
          (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm (z, y)) i : ℂ)) P = 0 := hz
        rwa [h6] at h7
      have h5 : (fun i => I * ((Fin.cons z y : Fin (d + 1) → ℝ) i : ℂ)) =
          (Fin.cons (I * (z : ℂ)) (fun i => I * (y i : ℂ)) : Fin (d + 1) → ℂ) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [h5, MvPolynomial.eval_eq_eval_mv_eval', ← hQ] at h4
      have h8 : I * (z : ℂ) ∈ (Polynomial.map (MvPolynomial.eval fun i => I * (y i : ℂ)) Q).roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots h3]; exact h4
      exact Finset.mem_coe.2 h8
    · refine Set.Finite.measure_zero (Set.Finite.preimage (fun a _ b _ h => ?_) (Finset.finite_toSet _)) _
      exact Complex.ofReal_injective (mul_left_cancel₀ I_ne_zero h)

theorem ae_sym_ne_zero {P : MvPolynomial (Fin d) ℂ} (hP : P ≠ 0) :
    ∀ᵐ ξ ∂(volume : Measure Rd), sym P ξ ≠ 0 := by
  have h1 : ∀ᵐ x : Fin d → ℝ, MvPolynomial.eval (fun i => I * (x i : ℂ)) P ≠ 0 := by
    rw [ae_iff]; simpa using volume_zeros_pi hP
  exact (EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).quasiMeasurePreserving.ae h1

/-! ### Differential operators on Schwartz functions -/

/-- `∂^α`. -/
def mono (α : Fin d →₀ ℕ) (φ : SchwartzMap Rd ℂ) : SchwartzMap Rd ℂ :=
  (List.finRange d).foldr (fun i ψ => (dS i)^[α i] ψ) φ

/-- `P(∇)φ`. -/
def pd (P : MvPolynomial (Fin d) ℂ) (φ : SchwartzMap Rd ℂ) : SchwartzMap Rd ℂ :=
  ∑ α ∈ P.support, P.coeff α • mono α φ

/-- The formal adjoint `P(∇)*φ = ∑ conj(c_α) (-1)^{|α|} ∂^α φ`. -/
def adj (P : MvPolynomial (Fin d) ℂ) (φ : SchwartzMap Rd ℂ) : SchwartzMap Rd ℂ :=
  ∑ α ∈ P.support, (conj (P.coeff α) * (-1) ^ (∑ i, α i)) • mono α φ

theorem fourier_iter (i : Fin d) (k : ℕ) (φ : SchwartzMap Rd ℂ) (ξ : Rd) :
    𝓕 (⇑((dS i)^[k] φ)) ξ = (2 * Real.pi * I * (ξ i : ℂ)) ^ k * 𝓕 (⇑φ) ξ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', fourier_dS, ih]; ring

theorem fourier_mono (α : Fin d →₀ ℕ) (φ : SchwartzMap Rd ℂ) (ξ : Rd) :
    𝓕 (⇑(mono α φ)) ξ = (∏ i, (2 * Real.pi * I * (ξ i : ℂ)) ^ α i) * 𝓕 (⇑φ) ξ := by
  have h : ∀ l : List (Fin d), 𝓕 (⇑(l.foldr (fun i ψ => (dS i)^[α i] ψ) φ)) ξ =
      (l.map fun i => (2 * Real.pi * I * (ξ i : ℂ)) ^ α i).prod * 𝓕 (⇑φ) ξ := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih => rw [List.foldr_cons, fourier_iter, ih, List.map_cons, List.prod_cons]; ring
  rw [mono, h, ← List.ofFn_eq_map, List.prod_ofFn]

theorem schwartz_sum_apply {ι : Type*} (s : Finset ι) (f : ι → SchwartzMap Rd ℂ) (x : Rd) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SchwartzMap.add_apply, ih]

theorem FU_sum_mono (s : Finset (Fin d →₀ ℕ)) (c : (Fin d →₀ ℕ) → ℂ) (φ : SchwartzMap Rd ℂ) :
    (FU (toL2 (∑ α ∈ s, c α • mono α φ)) : Rd → ℂ) =ᵐ[volume]
      fun ξ => (∑ α ∈ s, c α * ∏ i, (I * (ξ i : ℂ)) ^ α i) * FU (toL2 φ) ξ := by
  filter_upwards [FU_toL2 (∑ α ∈ s, c α • mono α φ), FU_toL2 φ] with ξ h1 h2
  rw [h1, h2]
  have h3 : ∀ η, fS (∑ α ∈ s, c α • mono α φ) η =
      ∑ α ∈ s, c α * ((∏ i, (2 * Real.pi * I * (η i : ℂ)) ^ α i) * 𝓕 (⇑φ) η) := fun η => by
    have : fS (∑ α ∈ s, c α • mono α φ) = ∑ α ∈ s, c α • fS (mono α φ) := by
      simp only [fS, map_sum, map_smul]
    rw [this, schwartz_sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [SchwartzMap.smul_apply, smul_eq_mul, coe_fS, fourier_mono]
  rw [dilF, dilF, h3, coe_fS, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h4 : ∀ i, (2 * Real.pi * I * (((2 * Real.pi)⁻¹ • ξ) i : ℝ) : ℂ) = I * (ξ i : ℂ) := fun i => by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [PiLp.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  simp only [h4]
  ring

theorem FU_pd (P : MvPolynomial (Fin d) ℂ) (φ : SchwartzMap Rd ℂ) :
    (FU (toL2 (pd P φ)) : Rd → ℂ) =ᵐ[volume] fun ξ => sym P ξ * FU (toL2 φ) ξ := by
  filter_upwards [FU_sum_mono P.support (fun α => P.coeff α) φ] with ξ h
  rw [pd, h, sym_eq]

theorem FU_adj (P : MvPolynomial (Fin d) ℂ) (φ : SchwartzMap Rd ℂ) :
    (FU (toL2 (adj P φ)) : Rd → ℂ) =ᵐ[volume] fun ξ => conj (sym P ξ) * FU (toL2 φ) ξ := by
  filter_upwards [FU_sum_mono P.support (fun α => conj (P.coeff α) * (-1) ^ (∑ i, α i)) φ] with ξ h
  rw [adj, h, sym_eq, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, map_prod, mul_assoc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, ← mul_pow]
  congr 1; ring

theorem inner_adj (P : MvPolynomial (Fin d) ℂ) (φ : SchwartzMap Rd ℂ) (u : L2 d) :
    ⟪toL2 (adj P φ), u⟫_ℂ = ∫ ξ, conj (FU (toL2 φ) ξ) * (sym P ξ * FU u ξ) := by
  rw [inner_FU_eq]
  refine integral_congr_ae ?_
  filter_upwards [FU_adj P φ] with ξ h
  rw [h, map_mul, Complex.conj_conj]; ring

/-- `adj P` is the adjoint of `P(∇)`. -/
theorem inner_adj_pd (P : MvPolynomial (Fin d) ℂ) (φ ψ : SchwartzMap Rd ℂ) :
    ⟪toL2 (adj P φ), toL2 ψ⟫_ℂ = ⟪toL2 φ, toL2 (pd P ψ)⟫_ℂ := by
  rw [inner_adj, inner_FU_eq]
  refine integral_congr_ae ?_
  filter_upwards [FU_pd P ψ] with ξ h
  rw [h]

/-! ### Weak solutions -/

/-- `U j = ∂ₜ^j u` (`j ≤ n`) for a solution `u` of `∑_{j ≤ n+1} P_j(∇) ∂ₜ^j u = 0` on `[0,T]`, in the
sense of distributions, with Cauchy data `g`. -/
structure IsSol {n : ℕ} (P : Fin (n + 2) → MvPolynomial (Fin d) ℂ) (T : ℝ) (g : Fin (n + 1) → L2 d)
    (U : Fin (n + 1) → ℝ → L2 d) : Prop where
  init : ∀ j, U j 0 = g j
  cont : ∀ j, ContinuousOn (U j) (Icc 0 T)
  step : ∀ (j : Fin n) (φ : SchwartzMap Rd ℂ), ∀ t ∈ Ioo 0 T,
    HasDerivAt (fun s => ⟪toL2 φ, U j.castSucc s⟫_ℂ) ⟪toL2 φ, U j.succ t⟫_ℂ t
  eqn : ∀ φ : SchwartzMap Rd ℂ, ∀ t ∈ Ioo 0 T,
    HasDerivAt (fun s => ⟪toL2 (adj (P (Fin.last (n + 1))) φ), U (Fin.last n) s⟫_ℂ)
      (-∑ j : Fin (n + 1), ⟪toL2 (adj (P j.castSucc) φ), U j t⟫_ℂ) t

end ReyesMath.GC22
