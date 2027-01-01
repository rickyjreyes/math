import MathProofs.GC16TailInteraction
import MathProofs.GC16MinimizerProfile

/-!
# GC16: no equality pair with a negative common multiplier
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate
namespace ReyesMath.GC16EulerLagrange
open Sobolev Sobolev.H2 StrictBinding GC06SpectralMerging GC16Tube

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

/-! ### Overlap of exponentially decaying profiles -/

theorem overlap_decay {u v : R2 → ℂ} {κ' κ'' : ℝ} (h0 : 0 ≤ κ'') (h : κ'' < κ')
    (hu : Dec u κ') (hv : Dec v κ') :
    ∃ C, 0 ≤ C ∧ ∀ y, ∫ x, ‖u x‖ * ‖v (x + y)‖ ≤ C * Real.exp (-(κ'' * ‖y‖)) := by
  obtain ⟨A, hA, hA'⟩ := hu
  obtain ⟨B, hB, hB'⟩ := hv
  have hi := integrable_exp_neg (sub_pos.2 h)
  refine ⟨A * B * ∫ x : R2, Real.exp (-((κ' - κ'') * ‖x‖)),
    mul_nonneg (mul_nonneg hA hB) (integral_nonneg fun _ => (Real.exp_pos _).le), fun y => ?_⟩
  have e : A * B * (∫ x : R2, Real.exp (-((κ' - κ'') * ‖x‖))) * Real.exp (-(κ'' * ‖y‖)) =
      ∫ x : R2, A * B * Real.exp (-(κ'' * ‖y‖)) * Real.exp (-((κ' - κ'') * ‖x‖)) := by
    rw [integral_const_mul]; ring
  rw [e]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
    (hi.const_mul _) (Eventually.of_forall fun x => ?_)
  have h1 := mul_le_mul (hA' x) (hB' (x + y)) (norm_nonneg _) (by positivity)
  refine h1.trans ?_
  have h2 : Real.exp (-(κ' * ‖x‖)) * Real.exp (-(κ' * ‖x + y‖)) ≤
      Real.exp (-(κ'' * ‖y‖)) * Real.exp (-((κ' - κ'') * ‖x‖)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h3 : ‖y‖ ≤ ‖x‖ + ‖x + y‖ := by
      calc ‖y‖ = ‖(x + y) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖x + y‖ + ‖x‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    nlinarith [norm_nonneg (x + y), norm_nonneg x, mul_le_mul_of_nonneg_left h3 h0]
  calc _ = A * B * (Real.exp (-(κ' * ‖x‖)) * Real.exp (-(κ' * ‖x + y‖))) := by ring
    _ ≤ A * B * (Real.exp (-(κ'' * ‖y‖)) * Real.exp (-((κ' - κ'') * ‖x‖))) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hA hB)
    _ = _ := by ring

theorem dec_sq {u : R2 → ℂ} {κ : ℝ} (hu : Dec u κ) : Dec (fun x => u x ^ 2) (2 * κ) := by
  obtain ⟨A, hA, hA'⟩ := hu
  refine ⟨A ^ 2, by positivity, fun x => ?_⟩
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hA' x) 2).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-! ### Conjugation -/

/-- Complex conjugation on `H²`. -/
noncomputable def conjU (U : H2 2) : H2 2 := ofSp (conjH (toSp U))

theorem toSp_conjU (U : H2 2) : toSp (conjU U) = conjH (toSp U) := toSp_ofSp _

theorem conjU_val_ae (U : H2 2) : ∀ᵐ x ∂(volume : Measure R2),
    (conjU U).val x = conj (U.val x) := vl_conjH_ae (toSp U)

theorem integral_norm_conjU (U : H2 2) (n : ℕ) :
    ∫ x, ‖(conjU U).val x‖ ^ n = ∫ x, ‖U.val x‖ ^ n := by
  refine integral_congr_ae ?_
  filter_upwards [conjU_val_ae U] with x hx
  rw [hx, Complex.norm_conj]

theorem norm_toL2_conjS' (φ : SchwartzMap R2 ℂ) : ‖toL2 (conjS φ)‖ = ‖toL2 φ‖ := norm_toL2_conjS φ

theorem norm_Asp_conjH (e : Hsp 2) : ‖Asp k (conjH e)‖ = ‖Asp k e‖ := by
  refine denseRange_ιS.induction_on e
    (isClosed_eq ((continuous_Asp k).comp conjH.continuous).norm (continuous_Asp k).norm)
    fun φ => ?_
  rw [conjH_ιS, Asp_ιS, Asp_ιS, ← conjS_AS, norm_toL2_conjS]

theorem M_conjU (U : H2 2) : M (conjU U) = M U := by
  have h := integral_norm_conjU U 2
  rw [M, M, norm_sq_L2, norm_sq_L2, h]

theorem T_conjU (U : H2 2) : T k (conjU U) = T k U := by
  have h1 : T k (conjU U) = ‖Asp k (conjH (toSp U))‖ ^ 2 := rfl
  have h2 : T k U = ‖Asp k (toSp U)‖ ^ 2 := rfl
  rw [h1, h2, norm_Asp_conjH]

theorem Q_conjU (U : H2 2) : Q (conjU U) = Q U := integral_norm_conjU U 4
theorem S_conjU (U : H2 2) : S (conjU U) = S U := integral_norm_conjU U 6

theorem energy_conjU (U : H2 2) : energy β γ k (conjU U) = energy β γ k U := by
  rw [energy_eq, energy_eq, T_conjU, Q_conjU, S_conjU]

theorem multiplier_conjU (U : H2 2) : multiplier β γ k (conjU U) = multiplier β γ k U := by
  rw [multiplier, multiplier, T_conjU, Q_conjU, S_conjU, M_conjU]

/-! ### The interaction integral at every separation -/

/-- The trial partner `c v(· + y)`. -/
noncomputable def partner (c : ℂ) (y : R2) (V : H2 2) : H2 2 := H2.smul c (translate y V)

theorem norm_toSp_partner {c : ℂ} (hc : ‖c‖ = 1) (y : R2) (V : H2 2) :
    ‖toSp (partner c y V)‖ = ‖toSp V‖ := by
  have h : ‖toSp (partner c y V)‖ ^ 2 = ‖toSp V‖ ^ 2 := by
    rw [norm_toSp_sq, norm_toSp_sq, partner, M_smul, D_smul, K_smul, hc, M_translate, D_translate,
      K_translate]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem M_partner {c : ℂ} (hc : ‖c‖ = 1) (y : R2) (V : H2 2) : M (partner c y V) = M V := by
  rw [partner, M_smul, hc, M_translate]; ring

theorem energy_partner {c : ℂ} (hc : ‖c‖ = 1) (y : R2) (V : H2 2) :
    energy β γ k (partner c y V) = energy β γ k V := by
  rw [partner, energy_eq, energy_eq, T_smul, Q_smul, S_smul, hc, T_translate, Q_translate,
    S_translate]; ring

theorem multiplier_partner {c : ℂ} (hc : ‖c‖ = 1) (y : R2) (V : H2 2) :
    multiplier β γ k (partner c y V) = multiplier β γ k V := by
  rw [partner, multiplier, multiplier, T_smul, Q_smul, S_smul, M_smul, hc, T_translate,
    Q_translate, S_translate, M_translate]; ring

theorem vl_partner_ae (c : ℂ) (y : R2) (V : H2 2) : ∀ᵐ x ∂(volume : Measure R2),
    vl (toSp (partner c y V)) x = c * V.val (x + y) := by
  have h1 : vl (toSp (partner c y V)) = c • transL2 y V.val := rfl
  rw [h1]
  filter_upwards [Lp.coeFn_smul c (transL2 y V.val), coeFn_transL2 y V.val] with x h2 h3
  rw [h2, Pi.smul_apply, h3, smul_eq_mul]

theorem exists_phase (J : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ -(c * J).re = ‖J‖ := by
  rcases eq_or_ne J 0 with rfl | hJ
  · exact ⟨1, by simp, by simp⟩
  · have hn : ‖J‖ ≠ 0 := norm_ne_zero_iff.2 hJ
    refine ⟨-conj J / (‖J‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, norm_neg, Complex.norm_conj, Complex.norm_real, norm_norm, div_self hn]
    · have h : -conj J / (‖J‖ : ℂ) * J = ((-‖J‖ : ℝ) : ℂ) := by
        rw [div_mul_eq_mul_div, neg_mul, mul_comm (conj J), Complex.mul_conj',
          div_eq_iff (by exact_mod_cast hn)]
        push_cast; ring
      rw [h, Complex.ofReal_re, neg_neg]

/-- **Interaction decay for an equality pair.** -/
theorem interaction_decay (hγ : 0 < γ) {U V : H2 2} (hMU : 0 < M U) (hMV : 0 < M V)
    (hU : energy β γ k U = Imin β γ k (M U)) (hV : energy β γ k V = Imin β γ k (M V))
    (heq : Imin β γ k (M U + M V) = Imin β γ k (M U) + Imin β γ k (M V))
    (hω : multiplier β γ k U = multiplier β γ k V) {u v : R2 → ℂ}
    (hu : (U.val : R2 → ℂ) =ᵐ[volume] u) (hv : (V.val : R2 → ℂ) =ᵐ[volume] v)
    {κ' κ'' : ℝ} (h0 : 0 ≤ κ'') (hκ : κ'' < κ') (hdu : Dec u κ') (hdv : Dec v κ') :
    Dec (fun y => ∫ x, conj (nl β γ (u x)) * v (x + y)) (2 * κ'') := by
  obtain ⟨C, hC, hb⟩ := interaction_bound (β := β) (k := k) (ω := multiplier β γ k V)
    (R := ‖toSp U‖ + ‖toSp V‖) hγ hMU hMV (by positivity) heq
  obtain ⟨C₁, hC₁, h1⟩ := overlap_decay h0 hκ hdu hdv
  obtain ⟨C₂, hC₂, h2⟩ := overlap_decay (by positivity : 0 ≤ 2 * κ'')
    (by linarith : 2 * κ'' < 2 * κ') (dec_sq hdu) (dec_sq hdv)
  refine ⟨C * (C₁ ^ 2 + C₂), by positivity, fun y => ?_⟩
  have hvy : ∀ᵐ x ∂(volume : Measure R2), V.val (x + y) = v (x + y) :=
    (mp_add_right y).quasiMeasurePreserving.ae_eq_comp hv
  set J := ∫ x, conj (nl β γ (u x)) * v (x + y) with hJ
  obtain ⟨c, hc, hcJ⟩ := exists_phase (-J)
  have h3 := hb U (partner c y V) rfl (M_partner hc y V) hU
    ((energy_partner hc y V).trans hV) hω (multiplier_partner hc y V)
    (by linarith [norm_nonneg (toSp V)])
    (by rw [norm_toSp_partner hc]; linarith [norm_nonneg (toSp U)])
  have e1 : inner ℂ (vl (Fnl β γ (toSp U))) (vl (toSp (partner c y V))) = c * -J := by
    rw [L2.inner_def, hJ, ← integral_neg, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [vl_Fnl_ae β γ (toSp U), vl_partner_ae c y V, hu, hvy] with x a1 a2 a3 a4
    have a3' : vl (toSp U) x = u x := a3
    simp only [RCLike.inner_apply]
    rw [a1, a2, a3', a4, nl_eq_neg_fnl, map_neg]; ring
  have e2 : ov1 (toSp U) (toSp (partner c y V)) = ∫ x, ‖u x‖ * ‖v (x + y)‖ := by
    refine integral_congr_ae ?_
    filter_upwards [vl_partner_ae c y V, hu, hvy] with x a2 a3 a4
    have a3' : vl (toSp U) x = u x := a3
    rw [a2, a3', a4, norm_mul, hc, one_mul]
  have e3 : ov2 (toSp U) (toSp (partner c y V)) = ∫ x, ‖u x ^ 2‖ * ‖v (x + y) ^ 2‖ := by
    refine integral_congr_ae ?_
    filter_upwards [vl_partner_ae c y V, hu, hvy] with x a2 a3 a4
    have a3' : vl (toSp U) x = u x := a3
    rw [a2, a3', a4, norm_mul, hc, one_mul, norm_pow, norm_pow]
  rw [e1, hcJ, norm_neg, e2, e3] at h3
  have hP0 : 0 ≤ ∫ x, ‖u x‖ * ‖v (x + y)‖ := integral_nonneg fun _ => by positivity
  have h4 := pow_le_pow_left₀ hP0 (h1 y) 2
  have h5 : Real.exp (-(κ'' * ‖y‖)) ^ 2 = Real.exp (-(2 * κ'' * ‖y‖)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow, h5] at h4
  calc ‖J‖ ≤ _ := h3
    _ ≤ C * (C₁ ^ 2 * Real.exp (-(2 * κ'' * ‖y‖)) + C₂ * Real.exp (-(2 * κ'' * ‖y‖))) :=
      mul_le_mul_of_nonneg_left (add_le_add h4 (h2 y)) hC
    _ = _ := by ring

/-- **No equality pair with negative common multiplier.** -/
theorem no_pair_of_negative (hβ : 0 < β) (hγ : 0 < γ) {U V : H2 2} (hMU : 0 < M U)
    (hMV : 0 < M V) (hU : energy β γ k U = Imin β γ k (M U))
    (hV : energy β γ k V = Imin β γ k (M V))
    (hω : multiplier β γ k U = multiplier β γ k V) (hneg : multiplier β γ k U < 0) :
    Imin β γ k (M U + M V) ≠ Imin β γ k (M U) + Imin β γ k (M V) := by
  intro heq
  set ν := Real.sqrt (-multiplier β γ k U) with hν
  have hν0 : 0 < ν := Real.sqrt_pos.2 (by linarith)
  have hων : multiplier β γ k U = -ν ^ 2 := by rw [hν, Real.sq_sqrt (by linarith)]; ring
  obtain ⟨u, hup, hu⟩ := exists_profile hβ.le hγ hν0 U hMU hU hων
  obtain ⟨v, hvp, hv⟩ := exists_profile hβ.le hγ hν0 V hMV hV (hω ▸ hων)
  have hk := kap_pos k hν0
  have hdu := IsProfile.decay_below_kap hβ.le hγ.le hν0 hup (κ := 7 / 8 * kap k ν) (by linarith)
  have hdv := IsProfile.decay_below_kap hβ.le hγ.le hν0 hvp (κ := 7 / 8 * kap k ν) (by linarith)
  have h1 := interaction_decay hγ hMU hMV hU hV heq hω hu hv
    (κ'' := 3 / 4 * kap k ν) (by linarith) (by linarith) hdu hdv
  have hu' : ((conjU U).val : R2 → ℂ) =ᵐ[volume] fun x => conj (u x) := by
    filter_upwards [conjU_val_ae U, hu] with x a1 a2
    rw [a1, a2]
  have hdu' : Dec (fun x => conj (u x)) (7 / 8 * kap k ν) := by
    obtain ⟨A, hA, hA'⟩ := hdu
    exact ⟨A, hA, fun x => by rw [Complex.norm_conj]; exact hA' x⟩
  have h2 := interaction_decay (U := conjU U) hγ (by rwa [M_conjU]) hMV
    (by rw [energy_conjU, M_conjU, hU]) hV (by rw [M_conjU]; exact heq)
    (by rw [multiplier_conjU, hω]) hu' hv
    (κ'' := 3 / 4 * kap k ν) (by linarith) (by linarith) hdu' hdv
  have e : ∀ x, conj (nl β γ (conj (u x))) = nl β γ (u x) := fun x => by
    rw [nl, nl, map_mul, Complex.conj_ofReal, Complex.conj_conj, Complex.norm_conj]
  simp_rw [e] at h2
  rcases pair_zero hβ.le hγ.le hν0 hup hvp (by linarith : kap k ν < 2 * (3 / 4 * kap k ν)) h1 h2
    with h | h
  · refine hMU.ne' ?_
    rw [M, norm_sq_L2, integral_congr_ae (g := fun _ => (0 : ℝ))
      (by filter_upwards [hu] with x hx; rw [hx, h x]; simp)]
    simp
  · refine hMV.ne' ?_
    rw [M, norm_sq_L2, integral_congr_ae (g := fun _ => (0 : ℝ))
      (by filter_upwards [hv] with x hx; rw [hx, h x]; simp)]
    simp

end ReyesMath.GC16EulerLagrange
