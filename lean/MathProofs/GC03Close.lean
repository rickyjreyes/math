import MathProofs.GC03Profile

/-!
# Every weak energy solution follows the explicit profile

`close`: `‖v(T) - w(T)‖² ≤ C T √(δ T^{2p} + |β|)` for every weak energy solution `v` with the
same initial value as the explicit profile `w`.  `high_mass`: a fixed part of the mass of `w(T)`
sits at frequencies above `c T`.  `high_solution` combines the two.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-! ### The evolution of the profile -/

theorem inner_toL2_ex (γ : ℝ) (ψ g : SchwartzMap Rd ℂ) (hg : HasCompactSupport g) (τ : ℝ)
    (η : L2 d) : inner ℂ η (toL2 (ex γ ψ g hg τ)) = ∫ x, g x * ph γ ψ τ x * conj (η x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 (ex γ ψ g hg τ)] with x hx
  rw [hx, RCLike.inner_apply, ex_apply]

theorem hasDerivAt_ex {γ : ℝ} {ψ : SchwartzMap Rd ℂ} (hψ : ∀ x, conj (ψ x) = ψ x)
    (g : SchwartzMap Rd ℂ) (hg : HasCompactSupport g) (η : L2 d) (τ : ℝ) :
    HasDerivAt (fun t => inner ℂ η (toL2 (ex γ ψ g hg t)))
      (inner ℂ η ((-I * γ : ℂ) • toL2 (ex γ ψ (mulT ψ g hg) (cs_mulT _ _ hg) τ))) τ := by
  rw [inner_smul_right]
  simp only [inner_toL2_ex]
  rw [← integral_const_mul]
  have hm : ∀ (f : SchwartzMap Rd ℂ) t, AEStronglyMeasurable
      (fun x => f x * ph γ ψ t x * conj (η x)) volume := fun f t =>
    ((f.continuous.mul (contDiff_ph γ ψ t).continuous).aestronglyMeasurable).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable η))
  have hi : ∀ f : SchwartzMap Rd ℂ, Integrable fun x => ‖f x‖ * ‖η x‖ := by
    intro f
    have h1 := (L2.integrable_inner (𝕜 := ℂ) η (toL2 f)).norm
    refine h1.congr ?_
    filter_upwards [coeFn_toL2 f] with x hx
    rw [hx, RCLike.inner_apply, norm_mul, RCLike.norm_conj]
  have hn : ∀ (f : SchwartzMap Rd ℂ) t x, ‖f x * ph γ ψ t x * conj (η x)‖ = ‖f x‖ * ‖η x‖ := by
    intro f t x
    rw [norm_mul, norm_mul, norm_ph hψ, mul_one, RCLike.norm_conj]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε := 1)
    (F := fun t x => g x * ph γ ψ t x * conj (η x))
    (F' := fun t x => (-I * γ : ℂ) * (mulT ψ g hg x * ph γ ψ t x * conj (η x)))
    (bound := fun x => |γ| * (‖mulT ψ g hg x‖ * ‖η x‖)) one_pos
    (Eventually.of_forall fun t => hm g t) ((hi g).mono' (hm g τ) (Eventually.of_forall fun x =>
      (hn g τ x).le)) ((hm (mulT ψ g hg) τ).const_mul _) (Eventually.of_forall fun x t _ => ?_)
    ((hi _).const_mul _) (Eventually.of_forall fun x t _ => ?_)).2
  · rw [norm_mul, hn]; simp
  · have h1 : HasDerivAt (fun t : ℝ => ph γ ψ t x) (ph γ ψ t x * ((-I * γ : ℂ) * ψ x)) t := by
      have h2 : HasDerivAt (fun t : ℝ => -I * (γ * t : ℝ) * ψ x) ((-I * γ : ℂ) * ψ x) t := by
        have h3 : HasDerivAt (fun t : ℝ => ((γ * t : ℝ) : ℂ)) ((γ : ℝ) : ℂ) t := by
          have := ((hasDerivAt_id t).const_mul γ).ofReal_comp
          simpa using this
        have h4 := (h3.const_mul (-I)).mul_const (ψ x)
        exact h4
      exact h2.cexp
    have h5 := (h1.const_mul (g x)).mul_const (conj (η x))
    have e : mulT ψ g hg x = ψ x * g x := rfl
    simp only [e]
    convert h5 using 1
    ring

/-- The profile at time `τ`. -/
def Prof.w {s : ℝ} (P : Prof d s) (γ τ : ℝ) : L2 d := toL2 (ex γ P.ψ P.φ P.cφ τ)

/-- The time derivative of the profile. -/
def Prof.w' {s : ℝ} (P : Prof d s) (γ τ : ℝ) : L2 d :=
  (-I * γ : ℂ) • toL2 (ex γ P.ψ (mulT P.ψ P.φ P.cφ) (cs_mulT _ _ P.cφ) τ)

theorem Prof.w_zero {s : ℝ} (P : Prof d s) (γ : ℝ) : P.w γ 0 = toL2 P.φ := by
  rw [Prof.w]; congr 1; ext x
  rw [ex_apply, ph]; simp

theorem Prof.w_ftc {s : ℝ} (P : Prof d s) (γ : ℝ) (η : L2 d) :
    Continuous (fun τ => inner ℂ η (P.w' γ τ)) ∧ ∀ t,
      inner ℂ η (P.w γ t) - inner ℂ η (P.w γ 0) = ∫ τ in (0 : ℝ)..t, inner ℂ η (P.w' γ τ) := by
  have h1 : Continuous (fun τ => inner ℂ η (P.w' γ τ)) := by
    simp only [Prof.w', inner_smul_right]
    refine continuous_const.mul (continuous_iff_continuousAt.2 fun τ => ?_)
    exact (hasDerivAt_ex P.real (mulT P.ψ P.φ P.cφ) (cs_mulT _ _ P.cφ) η τ).continuousAt
  refine ⟨h1, fun t => ?_⟩
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ =>
    hasDerivAt_ex P.real P.φ P.cφ η τ) (h1.intervalIntegrable _ _)).symm

theorem Prof.norm_w {s : ℝ} (P : Prof d s) (γ τ : ℝ) : ‖P.w γ τ‖ = ‖toL2 P.φ‖ :=
  norm_toL2_ex P.real _ _ _

theorem Prof.norm_w_ae {s : ℝ} (P : Prof d s) (γ τ : ℝ) :
    ∀ᵐ x ∂(volume : Measure Rd), ‖P.w γ τ x‖ = P.a x := by
  filter_upwards [coeFn_toL2 (ex γ P.ψ P.φ P.cφ τ)] with x hx
  rw [Prof.w, hx, ex_apply, norm_mul, norm_ph P.real, mul_one, P.hφ, Complex.norm_real,
    Real.norm_of_nonneg (P.a0 x)]

theorem Prof.Pw_w {s : ℝ} (P : Prof d s) (γ τ q : ℝ) : Pw q (P.w γ τ) = Pw q (toL2 P.φ) := by
  rw [Pw, Pw]
  refine integral_congr_ae ?_
  filter_upwards [P.norm_w_ae γ τ, P.norm_ae] with x h1 h2
  rw [h1, h2]

theorem Prof.w_bd {s : ℝ} (P : Prof d s) (hs : 1 < s) (γ : ℝ) (p : ℕ) {T : ℝ} :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, P.w γ t ∈ Bd (d := d) p s B := by
  obtain ⟨C, hC, h⟩ := ((PG.base (γ := γ) (ψ := P.ψ) P.φ P.cφ 0).iter p).bound P.real
  refine ⟨‖toL2 P.φ‖ + ‖toL2 P.φ‖ * (C * (1 + T) ^ (0 + 2 * p)) + Pw (s + 1) (toL2 P.φ),
    fun t ht => ⟨inX_toL2 p hs _, ?_, ?_, ?_⟩⟩
  all_goals
    have h0 : 0 ≤ T := ht.1.trans ht.2
    have h1 := Pw_nonneg (s + 1) (toL2 P.φ)
    have h2 : 0 ≤ ‖toL2 P.φ‖ * (C * (1 + T) ^ (0 + 2 * p)) := by positivity
  · rw [P.norm_w]; linarith
  · have h3 := Kin_toL2_le p (ex γ P.ψ P.φ P.cφ t)
    have h4 := h t ht.1
    have h5 : C * (1 + t) ^ (0 + 2 * p) ≤ C * (1 + T) ^ (0 + 2 * p) := by
      have := ht.1; have := ht.2; gcongr
    rw [norm_toL2_ex P.real] at h3
    have h6 := mul_le_mul_of_nonneg_left (h4.trans h5) (norm_nonneg (toL2 P.φ))
    rw [Prof.w]
    linarith [norm_nonneg (toL2 P.φ)]
  · rw [P.Pw_w]; linarith [norm_nonneg (toL2 P.φ)]

set_option maxHeartbeats 800000 in
/-- The error term in the overlap of the solution with the profile. -/
theorem overlap_integrand {p : ℕ} {δ β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (P : Prof d s)
    (hγ : 0 < γ) (hδ : 0 < δ) {v : L2 d} (hv : InX p s v) (τ : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖rhs p δ β γ r s v (P.w γ τ) + conj (inner ℂ v (P.w' γ τ))‖ ≤
      δ * (‖v‖ * ‖toL2 ((Sobolev.lapS^[p]) (ex γ P.ψ P.φ P.cφ τ))‖) +
      (γ * ((min 1 ((s - 1) / 2))⁻¹ * η⁻¹ * P.Rl v + η * (Pw (s + 1) v + Pw (s + 1) (toL2 P.φ))) +
        |β| * (‖v‖ ^ 2 + ‖toL2 P.φ‖ ^ 2 + Pw (s + 1) v + Pw (s + 1) (toL2 P.φ))) := by
  have hs := hr.trans hrs
  have hwX : InX p s (P.w γ τ) := inX_toL2 p hs _
  have i1 := pr_int (β := β) (γ := γ) hr hrs hv hwX
  have e2 : conj (inner ℂ v (P.w' γ τ)) = ∫ x, I * (γ * (P.ψ x * (v x * conj (P.w γ τ x)))) := by
    rw [inner_conj_symm, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (-I * γ : ℂ) (toL2 (ex γ P.ψ (mulT P.ψ P.φ P.cφ)
      (cs_mulT _ _ P.cφ) τ)), coeFn_toL2 (ex γ P.ψ (mulT P.ψ P.φ P.cφ) (cs_mulT _ _ P.cφ) τ),
      coeFn_toL2 (ex γ P.ψ P.φ P.cφ τ)] with x h1 h2 h3
    have h4 : mulT P.ψ P.φ P.cφ x = P.ψ x * P.φ x := rfl
    rw [Prof.w', Prof.w, h1, Pi.smul_apply, h2, h3, RCLike.inner_apply, ex_apply, ex_apply, h4,
      smul_eq_mul]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, P.real]
    ring
  have i2 : Integrable fun x => I * (γ * (P.ψ x * (v x * conj (P.w γ τ x)))) := by
    have h1 := L2.integrable_inner (𝕜 := ℂ) (P.w γ τ) (mulS P.ψ v)
    refine (h1.const_mul (I * γ)).congr ?_
    filter_upwards [coeFn_mulS P.ψ v] with x hx
    rw [hx, RCLike.inner_apply]; ring
  have e3 : rhs p δ β γ r s v (P.w γ τ) + conj (inner ℂ v (P.w' γ τ)) =
      -I * ((δ : ℂ) * form p v (P.w γ τ)) + ∫ x, (-I * (Fnl β γ r s (v x) * conj (P.w γ τ x)) +
        I * (γ * (P.ψ x * (v x * conj (P.w γ τ x))))) := by
    rw [integral_add (i1.const_mul _) i2, integral_const_mul, ← e2, rhs, pr]; ring
  rw [e3]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    exact mul_le_mul_of_nonneg_left (norm_form_toL2_le p v _) hδ.le
  have j1 := (P.rel_eq hs hv).1
  have j2 := (inX_toL2 p hs P.φ).pow
  have j3 := integrable_norm_sq_L2 v
  have j4 := integrable_norm_sq_L2 (toL2 P.φ)
  obtain ⟨c, hc⟩ : ∃ c, c = (min 1 ((s - 1) / 2))⁻¹ * η⁻¹ := ⟨_, rfl⟩
  have k1 : Integrable fun x => ‖v x‖ ^ (s + 1) + ‖toL2 P.φ x‖ ^ (s + 1) := hv.pow.add j2
  have k2 : Integrable fun x => c * rel s ‖v x‖ (P.a x) +
      η * (‖v x‖ ^ (s + 1) + ‖toL2 P.φ x‖ ^ (s + 1)) := (j1.const_mul c).add (k1.const_mul η)
  have k3 : Integrable fun x => ‖v x‖ ^ 2 + ‖toL2 P.φ x‖ ^ 2 := j3.add j4
  have k4 : Integrable fun x => ‖v x‖ ^ 2 + ‖toL2 P.φ x‖ ^ 2 + ‖v x‖ ^ (s + 1) := k3.add hv.pow
  have k5 : Integrable fun x => ‖v x‖ ^ 2 + ‖toL2 P.φ x‖ ^ 2 + ‖v x‖ ^ (s + 1) +
      ‖toL2 P.φ x‖ ^ (s + 1) := k4.add j2
  have hb : ∀ᵐ x ∂(volume : Measure Rd), ‖-I * (Fnl β γ r s (v x) * conj (P.w γ τ x)) +
      I * (γ * (P.ψ x * (v x * conj (P.w γ τ x))))‖ ≤
      γ * (c * rel s ‖v x‖ (P.a x) + η * (‖v x‖ ^ (s + 1) + ‖toL2 P.φ x‖ ^ (s + 1))) +
      |β| * (‖v x‖ ^ 2 + ‖toL2 P.φ x‖ ^ 2 + ‖v x‖ ^ (s + 1) + ‖toL2 P.φ x‖ ^ (s + 1)) := by
    filter_upwards [P.norm_w_ae γ τ, P.norm_ae] with x h1 h2
    have hx0 := norm_nonneg (v x)
    have ha0 := P.a0 x
    have e4 : -I * (Fnl β γ r s (v x) * conj (P.w γ τ x)) +
        I * (γ * (P.ψ x * (v x * conj (P.w γ τ x)))) =
        -I * (((γ * (‖v x‖ ^ (s - 1) - P.a x ^ (s - 1)) - β * ‖v x‖ ^ (r - 1) : ℝ) : ℂ) *
          (v x * conj (P.w γ τ x))) := by
      rw [Fnl, P.hψ]; push_cast; ring
    rw [e4, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_mul, RCLike.norm_conj, h1, h2]
    have h3 := force_rel hs hx0 ha0 hη
    rw [← hc] at h3
    have h4 := mix_pow (by linarith : 0 < r) hx0 ha0 one_pos
    rw [Real.one_rpow, one_mul, one_mul] at h4
    have h5 := mid_pow hr hrs hx0
    have h6 := mid_pow hr hrs ha0
    have h7 : |γ * (‖v x‖ ^ (s - 1) - P.a x ^ (s - 1)) - β * ‖v x‖ ^ (r - 1)| ≤
        γ * |‖v x‖ ^ (s - 1) - P.a x ^ (s - 1)| + |β| * ‖v x‖ ^ (r - 1) := by
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_pos hγ, abs_of_nonneg (Real.rpow_nonneg hx0 _)]
    calc _ ≤ (γ * |‖v x‖ ^ (s - 1) - P.a x ^ (s - 1)| + |β| * ‖v x‖ ^ (r - 1)) *
          (‖v x‖ * P.a x) := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = γ * (|‖v x‖ ^ (s - 1) - P.a x ^ (s - 1)| * (‖v x‖ * P.a x)) +
          |β| * (‖v x‖ ^ r * P.a x) := by rw [← pow_pred_mul hr hx0]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h3 hγ.le)
          (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    ((i1.const_mul _).add i2).norm ((k2.const_mul γ).add (k5.const_mul |β|)) hb).trans
      (le_of_eq ?_))
  simp only [Pi.add_apply]
  rw [integral_add (k2.const_mul γ) (k5.const_mul _), integral_const_mul, integral_const_mul,
    integral_add (j1.const_mul c) (k1.const_mul η), integral_const_mul, integral_const_mul,
    integral_add hv.pow j2, integral_add k4 j2, integral_add k3 hv.pow, integral_add j3 j4,
    ← SpectralConc.norm_sq_L2, ← SpectralConc.norm_sq_L2, hc]
  rfl

set_option maxHeartbeats 1000000 in
/-- **Closeness to the explicit profile.** -/
theorem close {p : ℕ} (hp : 1 ≤ p) {γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ)
    (P : Prof d s) : ∃ C : ℝ, 0 < C ∧ ∀ (δ β T : ℝ) (v : ℝ → L2 d), 0 < δ → δ ≤ 1 →
      |β| ≤ γ / (2 * (s + 1)) → 1 ≤ T → δ * T ^ (2 * p) + |β| ≤ 1 →
      WeakSol p δ β γ r s T v → v 0 = toL2 P.φ →
        ‖v T - P.w γ T‖ ^ 2 ≤ C * (T * √(δ * T ^ (2 * p) + |β|)) := by
  have hs := hr.trans hrs
  obtain ⟨C₁, hC₁, hrel⟩ := relative_bound hp hr hrs hγ P
  obtain ⟨C₂, hC₂, hgr⟩ := ((PG.base (γ := γ) (ψ := P.ψ) P.φ P.cφ 0).iter p).bound P.real
  obtain ⟨N, hN⟩ : ∃ N, N = ‖toL2 P.φ‖ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Pw (s + 1) (toL2 P.φ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (min 1 ((s - 1) / 2))⁻¹ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ norm_nonneg _
  have hQ0 : 0 ≤ Q := hQ ▸ Pw_nonneg _ _
  have hm0 : 0 ≤ m := by rw [hm]; exact inv_nonneg.2 (le_min zero_le_one (by linarith))
  obtain ⟨D, hD⟩ : ∃ D, D = N * (C₂ * 2 ^ (2 * p)) + γ * (m * C₁ + (C₁ + Q)) +
    (N ^ 2 + N ^ 2 + C₁ + Q) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨2 * D + 1, by positivity, fun δ β T v hδ hδ1 hβ hT he h h0 => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨e, hee⟩ : ∃ e, e = δ * T ^ (2 * p) + |β| := ⟨_, rfl⟩
  rw [← hee] at he ⊢
  have he0 : 0 < e := by rw [hee]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = √e := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ Real.sqrt_pos.2 he0
  have hηe : η * η = e := by rw [hη]; exact Real.mul_self_sqrt he0.le
  have hη1 : η ≤ 1 := by rw [hη]; exact Real.sqrt_le_one.2 he
  have heη : e ≤ η := by rw [← hηe]; exact mul_le_of_le_one_left hη0.le hη1
  rw [← hη]
  have hb := hrel δ β T v hδ hδ1 hβ hT h h0
  rw [← hee] at hb
  have hmass : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ N := fun t ht => by
    have := h.mass t ht; rwa [h0, ← hN] at this
  have hbd : ∀ t ∈ Icc 0 T, ‖rhs p δ β γ r s (v t) (P.w γ t) + conj (inner ℂ (v t) (P.w' γ t))‖ ≤
      D * η := by
    intro t ht
    obtain ⟨b1, b2⟩ := hb t ht
    have b3 := hmass t ht
    have b4 := (h.mem t ht)
    have b5 := Kin_nonneg p (v t)
    have b6 := P.Rl_nonneg hs (v t)
    have b7 := Pw_nonneg (s + 1) (v t)
    have b8 : P.Rl (v t) ≤ C₁ * e := by nlinarith
    refine (overlap_integrand hr hrs P hγ hδ b4 t hη0).trans ?_
    rw [← hN, ← hQ, ← hm]
    have a1 : δ * (‖v t‖ * ‖toL2 ((Sobolev.lapS^[p]) (ex γ P.ψ P.φ P.cφ t))‖) ≤
        N * (C₂ * 2 ^ (2 * p)) * η := by
      have g1 := hgr t ht.1
      rw [zero_add] at g1
      have g2 : C₂ * (1 + t) ^ (2 * p) ≤ C₂ * (2 ^ (2 * p) * T ^ (2 * p)) := by
        rw [← mul_pow]
        have := ht.1; have := ht.2
        have g3 : 1 + t ≤ 2 * T := by linarith
        gcongr
      have g4 : ‖v t‖ * ‖toL2 ((Sobolev.lapS^[p]) (ex γ P.ψ P.φ P.cφ t))‖ ≤
          N * (C₂ * (2 ^ (2 * p) * T ^ (2 * p))) :=
        mul_le_mul b3 (g1.trans g2) (norm_nonneg _) hN0
      have g5 : δ * T ^ (2 * p) ≤ η := by
        have := abs_nonneg β
        linarith
      calc _ ≤ δ * (N * (C₂ * (2 ^ (2 * p) * T ^ (2 * p)))) := mul_le_mul_of_nonneg_left g4 hδ.le
        _ = N * (C₂ * 2 ^ (2 * p)) * (δ * T ^ (2 * p)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left g5 (by positivity)
    have a2 : m * η⁻¹ * P.Rl (v t) ≤ m * C₁ * η := by
      calc m * η⁻¹ * P.Rl (v t) ≤ m * η⁻¹ * (C₁ * e) := mul_le_mul_of_nonneg_left b8 (by positivity)
        _ = m * C₁ * η := by rw [← hηe]; field_simp
    have a3 : η * (Pw (s + 1) (v t) + Q) ≤ η * (C₁ + Q) := by gcongr
    have a4 : |β| * (‖v t‖ ^ 2 + N ^ 2 + Pw (s + 1) (v t) + Q) ≤ η * (N ^ 2 + N ^ 2 + C₁ + Q) := by
      have g1 : |β| ≤ η := by
        have : 0 ≤ δ * T ^ (2 * p) := by positivity
        linarith
      gcongr
    have a5 := mul_le_mul_of_nonneg_left (add_le_add a2 a3) hγ.le
    rw [hD]
    calc _ ≤ _ := add_le_add a1 (add_le_add a5 a4)
      _ = _ := by ring
  -- the overlap identity
  obtain ⟨B₁, hB₁⟩ := P.w_bd hs γ p (T := T)
  obtain ⟨B, hBv, hBw⟩ : ∃ B, (∀ t ∈ Icc 0 T, v t ∈ Bd (d := d) p s B) ∧
      ∀ t ∈ Icc 0 T, P.w γ t ∈ Bd (d := d) p s B := by
    refine ⟨N + C₁ * e / δ + C₁ + |B₁|, fun t ht => ⟨h.mem t ht, ?_, ?_, ?_⟩, fun t ht => ?_⟩
    · have := hmass t ht
      have : 0 ≤ C₁ * e / δ := by positivity
      linarith [abs_nonneg B₁]
    · have b1 := (hb t ht).1
      have b6 := P.Rl_nonneg hs (v t)
      have : Kin p (v t) ≤ C₁ * e / δ := by rw [le_div_iff₀ hδ]; linarith
      linarith [abs_nonneg B₁]
    · have b1 := (hb t ht).2
      have : 0 ≤ C₁ * e / δ := by positivity
      linarith [abs_nonneg B₁]
    · obtain ⟨c1, c2, c3, c4⟩ := hB₁ t ht
      have : 0 ≤ C₁ * e / δ := by positivity
      have := le_abs_self B₁
      exact ⟨c1, by linarith, by linarith, by linarith⟩
  obtain ⟨C₃, hC₃⟩ := rhs_bound (d := d) (p := p) (δ := δ) (β := β) (γ := γ) hr hrs B
  obtain ⟨C₄, hC₄⟩ : ∃ C₄, ∀ τ, ‖P.w' γ τ‖ ≤ C₄ :=
    ⟨‖(-I * γ : ℂ)‖ * ‖toL2 (mulT P.ψ P.φ P.cφ)‖, fun τ => by
      rw [Prof.w', norm_smul, norm_toL2_ex P.real]⟩
  have key := product_rule (𝒦 := Bd (d := d) p s B) (y := v) (z := fun t => P.w γ t)
    (R := fun τ η => rhs p δ β γ r s (v τ) η) (Q := fun τ η => inner ℂ η (P.w' γ τ))
    (B := |C₃| + |B| * |C₄|) hT0 hBv hBw (fun η hη => h.int η hη.1)
    (fun η hη => h.weak η hη.1) (fun η hη => (P.w_ftc γ η).1.intervalIntegrable _ _)
    (fun η hη t ht => (P.w_ftc γ η).2 t)
    (fun τ hτ η hη => (hC₃ _ (hBv τ hτ) _ hη).trans ((le_abs_self _).trans (by
      have : 0 ≤ |B| * |C₄| := by positivity
      linarith)))
    (fun τ hτ η hη => by
      refine (norm_inner_le_norm _ _).trans ?_
      have h1 := mul_le_mul (hη.2.1.trans (le_abs_self _)) ((hC₄ τ).trans (le_abs_self _))
        (norm_nonneg _) (abs_nonneg B)
      linarith [abs_nonneg C₃])
    (fun τ hτ => tendsto_rhs hr hrs (h.mem τ hτ) (B := B)
      (by filter_upwards [self_mem_nhdsWithin] with t ht using hBw t ht) (hBw τ hτ) fun ζ => by
        have h1 : Continuous fun t => inner ℂ ζ (P.w γ t) :=
          continuous_iff_continuousAt.2 fun t => (hasDerivAt_ex P.real P.φ P.cφ ζ t).continuousAt
        have h2 := Complex.continuous_conj.comp h1
        have h3 : (fun t => inner ℂ (P.w γ t) ζ) = (starRingEnd ℂ) ∘ fun t => inner ℂ ζ (P.w γ t) := by
          funext t; simp only [Function.comp_apply, inner_conj_symm]
        have h4 : Continuous fun t => inner ℂ (P.w γ t) ζ := h3 ▸ h2
        exact (h4.tendsto τ).mono_left nhdsWithin_le_nhds)
    (fun τ hτ => h.weakly_continuous hs hT0.le _ hτ)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
    (f := fun τ => rhs p δ β γ r s (v τ) (P.w γ τ) + conj (inner ℂ (v τ) (P.w' γ τ))) (C := D * η)
    fun τ hτ => by
      rw [uIoc_of_le hT0.le] at hτ
      exact hbd τ ⟨hτ.1.le, hτ.2⟩
  rw [← key] at h1
  simp only at h1
  rw [sub_zero, abs_of_pos hT0, P.w_zero, h0, inner_self_eq_norm_sq_to_K, ← hN] at h1
  have h2 := (Complex.abs_re_le_norm _).trans h1
  rw [Complex.sub_re] at h2
  have h3 : (((N : ℝ) : ℂ) ^ 2).re = N ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have h4 := (abs_le.1 h2).1
  have h5 : ‖v T - P.w γ T‖ ^ 2 = ‖v T‖ ^ 2 - 2 * (inner ℂ (P.w γ T) (v T)).re + N ^ 2 := by
    rw [@norm_sub_sq ℂ, P.norm_w, ← hN, inner_re_symm]; rfl
  have h6 := pow_le_pow_left₀ (norm_nonneg _) (hmass T ⟨hT0.le, le_rfl⟩) 2
  have h7 : 0 ≤ T * η := by positivity
  rw [h5]
  have h8 : (((N : ℝ) : ℂ) ^ 2).re = N ^ 2 := h3
  have h9 : -(D * η * T) ≤ (inner ℂ (P.w γ T) (v T)).re - N ^ 2 := by
    rw [← h8]; exact h4
  nlinarith

end ReyesMath.GC03
