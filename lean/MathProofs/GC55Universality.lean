import MathProofs.GC55Embedding

/-!
# GC55: the critical exponent of the binding gap in `ℝ⁴`

Family: `E_{β,γ,s}(u) = ∫_{ℝ⁴} |Δu|² - β|u|⁴ + γ|u|^s` with `β, γ > 0`, `s > 4`, infimum `I_{β,γ,s}(m)`
over `‖u‖²₂ = m`.

`gc55`: with one absolute constant `μ > 0`, the critical mass is `m_c = μ / β`, and
`-I_{β,γ,s}(m) / (m - m_c)^ν → c(β,γ,s) > 0` as `m ↓ m_c`, with `ν = (s - 2) / (s - 4)`.  So the exponent does not
depend on `β, γ`, and it changes whenever `s` does.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate ENNReal Pointwise
noncomputable section
namespace ReyesMath.GC55
open Sobolev Sobolev.H2 SpectralConc FMult GC10

local notation "R4" => EuclideanSpace ℝ (Fin 4)

/-- The energy `∫ |Δu|² - β|u|⁴ + γ|u|^s`. -/
def En (β γ s : ℝ) (U : H2 4) : ℝ :=
  ∫ x, (‖U.lap x‖ ^ 2 - β * ‖U.val x‖ ^ 4 + γ * ‖U.val x‖ ^ s)

/-- The mass infimum. -/
def I (β γ s m : ℝ) : ℝ := sInf {x | ∃ U : H2 4, M U = m ∧ En β γ s U = x}

theorem En_eq (β γ : ℝ) {s : ℝ} (hs : 2 < s) (U : H2 4) : En β γ s U = D U - β * Q U + γ * T s U := by
  have i1 := integrable_norm_sq_L2 U.lap
  have i4 := (six_all U).four.const_mul β
  have j : Integrable fun x => ‖U.lap x‖ ^ 2 - β * ‖U.val x‖ ^ 4 := i1.sub i4
  rw [En, integral_add j ((integrable_T hs U).const_mul γ), integral_sub i1 i4, integral_const_mul,
    integral_const_mul, ← SpectralConc.norm_sq_L2, D, Q, T]

/-- Amplitude and length scaling in `ℝ⁴`. -/
theorem scale (U : H2 4) {b L : ℝ} (hb : 0 < b) (hL : 0 < L) : ∃ V : H2 4,
    M V = b * M U ∧ D V = b * L * D U ∧ Q V = b ^ 2 * L * Q U ∧
      ∀ s : ℝ, T s V = b ^ (s / 2) * L ^ ((s - 2) / 2) * T s U := by
  obtain ⟨lam, hl0, hl⟩ : ∃ lam : ℝ, 0 < lam ∧ lam ^ 4 = L :=
    ⟨L ^ ((4 : ℕ) : ℝ)⁻¹, Real.rpow_pos_of_pos hL _, Real.rpow_inv_natCast_pow hL.le (by norm_num)⟩
  obtain ⟨a, ha⟩ : ∃ a, a = √b := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact Real.sqrt_pos.2 hb
  have ha2 : a ^ 2 = b := by rw [ha, Real.sq_sqrt hb.le]
  have hn : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  refine ⟨H2.smul (a : ℂ) (dil hl0 U), by rw [M_smul, hn, M_dil, ha2],
    by rw [D_smul, hn, D_dil, ha2, hl, mul_assoc], ?_, fun s => ?_⟩
  · have h := scale_pow a ha0 hl0 U 2
    simp only [Nat.reduceMul] at h
    rw [Q, h, Q, show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2, hl]; field_simp
  · have h1 : T s (H2.smul (a : ℂ) (dil hl0 U)) =
        ∫ x, a ^ s * (fun t : ℝ => t ^ (s / 2)) (‖(dil hl0 U).val x‖ ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (a : ℂ) (dil hl0 U).val] with x e
      have e1 : ((H2.smul (a : ℂ) (dil hl0 U)).val : R4 → ℂ) x = (a : ℂ) * (dil hl0 U).val x := by
        show (((a : ℂ) • (dil hl0 U).val : L2 4) : R4 → ℂ) x = _
        rw [e, Pi.smul_apply, smul_eq_mul]
      beta_reduce
      rw [e1, norm_mul, hn, Real.mul_rpow ha0.le (norm_nonneg _), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 2; push_cast; ring
    have h2 := integral_dil hl0 U fun t : ℝ => t ^ (s / 2)
    rw [h1, integral_const_mul, h2, hl]
    have h3 : (fun y => (L * ‖U.val y‖ ^ 2) ^ (s / 2)) = fun y => L ^ (s / 2) * ‖U.val y‖ ^ s := by
      funext y
      rw [Real.mul_rpow hL.le (sq_nonneg _), ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 2; push_cast; ring
    rw [h3, integral_const_mul, ← ha2, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha0.le, T,
      show (s - 2) / 2 = s / 2 - 1 by ring, Real.rpow_sub_one hL.ne']
    rw [show ((2 : ℕ) : ℝ) * (s / 2) = s by push_cast; ring]
    ring

/-! ### Exact dependence on `β` and `γ` -/

/-- `E_{β,γ,s}` is a rescaled `E_{1,1,s}`. -/
theorem En_scale {β γ s : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hs : 4 < s) {U V : H2 4} {L c : ℝ}
    (hc : c = (β / γ) ^ (2 / (s - 4))) (hL : L = (c * β)⁻¹) (hD : D V = β * L * D U)
    (hQ : Q V = β ^ 2 * L * Q U) (hT : T s V = β ^ (s / 2) * L ^ ((s - 2) / 2) * T s U) :
    En β γ s U = c * En 1 1 s V := by
  have hs4 : 0 < s - 4 := by linarith
  have hc0 : 0 < c := by rw [hc]; exact Real.rpow_pos_of_pos (by positivity) _
  have hcβ : 0 < c * β := by positivity
  have h1 : c * (β ^ (s / 2) * L ^ ((s - 2) / 2)) = γ := by
    have e1 : c ^ ((s - 4) / 2) = β / γ := by
      rw [hc, ← Real.rpow_mul (by positivity)]
      rw [show 2 / (s - 4) * ((s - 4) / 2) = 1 by field_simp, Real.rpow_one]
    have e2 : L ^ ((s - 2) / 2) = (c ^ ((s - 4) / 2) * c * (β ^ (s / 2) * β⁻¹))⁻¹ := by
      rw [hL, Real.inv_rpow hcβ.le, Real.mul_rpow hc0.le hβ.le]
      congr 2
      · rw [← Real.rpow_add_one hc0.ne']; congr 1; ring
      · rw [← div_eq_mul_inv, ← Real.rpow_sub_one hβ.ne']; congr 1; ring
    have hβs : 0 < β ^ (s / 2) := Real.rpow_pos_of_pos hβ _
    rw [e2, e1]; field_simp
  rw [En_eq _ _ (by linarith), En_eq _ _ (by linarith), hD, hQ, hT]
  have h2 : c * (β * L) = 1 := by rw [hL]; field_simp
  calc D U - β * Q U + γ * T s U =
      c * (β * L) * D U - β * (c * (β * L)) * Q U + c * (β ^ (s / 2) * L ^ ((s - 2) / 2)) * T s U := by
        rw [h1, h2]; ring
    _ = _ := by ring

/-- **Exact universality relation.** -/
theorem I_scale {β γ s : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hs : 4 < s) (m : ℝ) :
    I β γ s m = (β / γ) ^ (2 / (s - 4)) * I 1 1 s (β * m) := by
  obtain ⟨c, hc⟩ : ∃ c, c = (β / γ) ^ (2 / (s - 4)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨L, hL⟩ : ∃ L, L = (c * β)⁻¹ := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  have hset : {x | ∃ U : H2 4, M U = m ∧ En β γ s U = x} =
      c • {x | ∃ U : H2 4, M U = β * m ∧ En 1 1 s U = x} := by
    ext x
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨U, hM, rfl⟩
      obtain ⟨V, v1, v2, v3, v4⟩ := scale U hβ hL0
      exact ⟨_, ⟨V, by rw [v1, hM], rfl⟩, (En_scale hβ hγ hs hc hL v2 v3 (v4 s)).symm⟩
    · rintro ⟨y, ⟨V, hM, rfl⟩, rfl⟩
      obtain ⟨U, v1, v2, v3, v4⟩ := scale V (inv_pos.2 hβ) (inv_pos.2 hL0)
      refine ⟨U, by rw [v1, hM]; field_simp, En_scale hβ hγ hs hc hL ?_ ?_ ?_⟩
      · rw [v2]; field_simp
      · rw [v3]; field_simp
      · have h1 : 0 < β ^ (s / 2) := Real.rpow_pos_of_pos hβ _
        have h2 : 0 < L ^ ((s - 2) / 2) := Real.rpow_pos_of_pos hL0 _
        rw [v4 s, Real.inv_rpow hβ.le, Real.inv_rpow hL0.le]; field_simp
  rw [I, hset, Real.sInf_smul_of_nonneg hc0.le, smul_eq_mul, ← hc, I]

/-! ### The normalized problem -/

theorem exists_mass {m : ℝ} (hm : 0 < m) : ∃ U : H2 4, M U = m := by
  obtain ⟨U, -, hU⟩ := exists_six (d := 4)
  obtain ⟨V, v1, -⟩ := scale U (b := m / M U) (by positivity) one_pos
  exact ⟨V, by rw [v1, div_mul_cancel₀ _ hU.ne']⟩

theorem En_lower {s : ℝ} (hs : 4 < s) (U : H2 4) : -M U ≤ En 1 1 s U := by
  have h1 : Q U ≤ T s U + M U := by
    rw [Q, T, M_int, ← integral_add (integrable_T (by linarith) U) (integrable_sq_val U)]
    refine integral_mono (six_all U).four ((integrable_T (by linarith) U).add (integrable_sq_val U))
      fun x => ?_
    simp only [Pi.add_apply]
    have h0 := norm_nonneg (U.val x)
    rcases le_total ‖U.val x‖ 1 with h | h
    · have h2 : ‖U.val x‖ ^ 4 ≤ ‖U.val x‖ ^ 2 := pow_le_pow_of_le_one h0 h (by norm_num)
      have h3 := Real.rpow_nonneg h0 s
      linarith
    · have h2 : ‖U.val x‖ ^ (4 : ℕ) ≤ ‖U.val x‖ ^ s := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h (by push_cast; linarith)
      have h3 := sq_nonneg ‖U.val x‖
      linarith
  rw [En_eq _ _ (by linarith)]
  linarith [D_nonneg U]

theorem bddBelow {s : ℝ} (hs : 4 < s) (m : ℝ) : BddBelow {x | ∃ U : H2 4, M U = m ∧ En 1 1 s U = x} :=
  ⟨-m, by rintro x ⟨U, hM, rfl⟩; rw [← hM]; exact En_lower hs U⟩

theorem I_le {s : ℝ} (hs : 4 < s) (U : H2 4) : I 1 1 s (M U) ≤ En 1 1 s U :=
  csInf_le (bddBelow hs _) ⟨U, rfl, rfl⟩

/-- Up to the threshold the infimum is `0`. -/
theorem I_zero {s m : ℝ} (hs : 4 < s) (hm : 0 < m) (hm2 : m ≤ mc 4) : I 1 1 s m = 0 := by
  obtain ⟨U, hU⟩ := exists_mass hm
  refine le_antisymm ?_ (le_csInf ⟨_, U, hU, rfl⟩ ?_)
  · have hp : 0 < (s - 2) / 2 := by linarith
    have hc : ContinuousAt (fun L : ℝ => L * D U - L * Q U + L ^ ((s - 2) / 2) * T s U) 0 :=
      ((continuousAt_id.mul continuousAt_const).sub (continuousAt_id.mul continuousAt_const)).add
        ((Real.continuousAt_rpow_const _ _ (Or.inr hp.le)).mul continuousAt_const)
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Real.zero_rpow hp.ne', zero_mul, zero_mul, zero_mul, sub_zero, add_zero] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with L (hL : 0 < L)
    obtain ⟨V, v1, v2, v3, v4⟩ := scale U one_pos hL
    have h2 := I_le hs V
    rw [v1, hU, one_mul, En_eq _ _ (by linarith), v2, v3, v4 s, Real.one_rpow] at h2
    linarith
  · rintro x ⟨V, hV, rfl⟩
    rw [En_eq _ _ (by linarith)]
    linarith [Q_le_D (U := V) (by rw [hV]; exact hm2), T_nonneg s V]

/-- The exponent. -/
def ν (s : ℝ) : ℝ := (s - 2) / (s - 4)

theorem ν_pos {s : ℝ} (hs : 4 < s) : 0 < ν s := div_pos (by linarith) (by linarith)

theorem ν_rel {s : ℝ} (hs : 4 < s) : (1 - ν s) * ((s - 4) / 2) = -1 ∧ ν s * ((s - 4) / 2) = (s - 2) / 2 := by
  have : s - 4 ≠ 0 := by linarith
  constructor <;> · rw [ν]; field_simp; try ring

/-- Comparison of two masses above the threshold. -/
theorem step {s : ℝ} (hs : 4 < s) {θ₁ θ₂ : ℝ} (h1 : 1 < θ₁) (h2 : θ₁ ≤ θ₂) {U : H2 4}
    (hU : M U = θ₁ * mc 4) : ∃ V : H2 4, M V = θ₂ * mc 4 ∧
      En 1 1 s V ≤ ((θ₁ - 1) / (θ₂ - 1)) ^ (-ν s) * (θ₂ / θ₁) ^ (1 - ν s) * En 1 1 s U := by
  have hm := mc_pos (d := 4) le_rfl
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (θ₁ - 1) / (θ₂ - 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = θ₂ / θ₁ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos (by linarith) (by linarith)
  have hb0 : 0 < b := by rw [hb]; exact div_pos (by linarith) (by linarith)
  obtain ⟨L, hL⟩ : ∃ L, L = ρ ^ (1 - ν s) * b ^ (-ν s) := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; exact mul_pos (Real.rpow_pos_of_pos hρ0 _) (Real.rpow_pos_of_pos hb0 _)
  obtain ⟨V, v1, v2, v3, v4⟩ := scale U hb0 hL0
  obtain ⟨r1, r2⟩ := ν_rel hs
  have hk : L * b / ρ = ρ ^ (-ν s) * b ^ (1 - ν s) := by
    rw [hL, sub_eq_add_neg, Real.rpow_add hρ0, Real.rpow_add hb0, Real.rpow_one, Real.rpow_one]
    field_simp
  have hLp : L ^ ((s - 4) / 2) = ρ⁻¹ * b ^ (-((s - 2) / 2)) := by
    rw [hL, Real.mul_rpow (Real.rpow_nonneg hρ0.le _) (Real.rpow_nonneg hb0.le _), ← Real.rpow_mul hρ0.le,
      ← Real.rpow_mul hb0.le, r1, neg_mul, r2, Real.rpow_neg_one]
  have hTk : b ^ (s / 2) * L ^ ((s - 2) / 2) = L * b / ρ := by
    rw [show (s - 2) / 2 = (s - 4) / 2 + 1 by ring, Real.rpow_add_one hL0.ne', hLp,
      show -((s - 2) / 2) = 1 - s / 2 by ring, Real.rpow_sub hb0, Real.rpow_one]
    have : 0 < b ^ (s / 2) := Real.rpow_pos_of_pos hb0 _
    field_simp
  refine ⟨V, by rw [v1, hU, hb]; field_simp, ?_⟩
  rw [← hρ, ← hb, ← hk, En_eq _ _ (by linarith), En_eq _ _ (by linarith), v2, v3, v4 s, hTk]
  have hQ : Q U ≤ θ₁ * D U := by
    have h3 := Q_le U
    rw [hU, show θ₁ * mc 4 * D U = mc 4 * (θ₁ * D U) by ring] at h3
    exact le_of_mul_le_mul_left h3 hm
  have key : (Q U - D U) ≤ ρ * (b * Q U - D U) := by
    have h4 : 0 < θ₂ - 1 := by linarith
    have h5 : ρ * (b * Q U - D U) - (Q U - D U) = (θ₂ - θ₁) * (θ₁ * D U - Q U) / (θ₁ * (θ₂ - 1)) := by
      rw [hρ, hb]; field_simp; ring
    have h6 : 0 ≤ (θ₂ - θ₁) * (θ₁ * D U - Q U) / (θ₁ * (θ₂ - 1)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  have h7 : L * b / ρ * (Q U - D U) ≤ L * b * (b * Q U - D U) := by
    calc _ ≤ L * b / ρ * (ρ * (b * Q U - D U)) := by gcongr
      _ = _ := by field_simp
  linarith

/-- The normalized gap. -/
def W (s θ : ℝ) : ℝ := -I 1 1 s (θ * mc 4) * θ ^ (ν s - 1) / (θ - 1) ^ ν s

theorem W_mono {s : ℝ} (hs : 4 < s) : MonotoneOn (W s) (Ioi 1) := by
  intro θ₁ (h1 : 1 < θ₁) θ₂ (h2' : 1 < θ₂) h2
  have hm := mc_pos (d := 4) le_rfl
  have ht1 : 0 < θ₁ := by linarith
  have ht2 : 0 < θ₂ := by linarith
  have hu1 : 0 < θ₁ - 1 := by linarith
  have hu2 : 0 < θ₂ - 1 := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = ((θ₁ - 1) / (θ₂ - 1)) ^ (-ν s) * (θ₂ / θ₁) ^ (1 - ν s) := ⟨_, rfl⟩
  have hk0 : 0 < k := by
    rw [hk]; exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
  have h3 : I 1 1 s (θ₂ * mc 4) / k ≤ I 1 1 s (θ₁ * mc 4) := by
    obtain ⟨U, hU⟩ := exists_mass (m := θ₁ * mc 4) (by positivity)
    refine le_csInf ⟨_, U, hU, rfl⟩ ?_
    rintro x ⟨V, hV, rfl⟩
    obtain ⟨V', hM, hE⟩ := step hs h1 h2 hV
    rw [div_le_iff₀ hk0, ← hM]
    rw [← hk, mul_comm k] at hE
    exact (I_le hs V').trans hE
  rw [div_le_iff₀ hk0] at h3
  have e : k = (θ₂ - 1) ^ ν s / (θ₁ - 1) ^ ν s * (θ₁ ^ (ν s - 1) / θ₂ ^ (ν s - 1)) := by
    rw [hk, Real.rpow_neg (by positivity), Real.div_rpow hu1.le hu2.le, inv_div,
      show 1 - ν s = -(ν s - 1) by ring, Real.rpow_neg (by positivity), Real.div_rpow ht2.le ht1.le, inv_div]
  have p1 : 0 < θ₁ ^ (ν s - 1) := Real.rpow_pos_of_pos ht1 _
  have p2 : 0 < θ₂ ^ (ν s - 1) := Real.rpow_pos_of_pos ht2 _
  have p3 : 0 < (θ₁ - 1) ^ ν s := Real.rpow_pos_of_pos hu1 _
  have p4 : 0 < (θ₂ - 1) ^ ν s := Real.rpow_pos_of_pos hu2 _
  rw [W, W, div_le_div_iff₀ p3 p4]
  have h4 : -I 1 1 s (θ₁ * mc 4) * (θ₁ ^ (ν s - 1) * (θ₂ - 1) ^ ν s) =
      -I 1 1 s (θ₁ * mc 4) * k * (θ₂ ^ (ν s - 1) * (θ₁ - 1) ^ ν s) := by rw [e]; field_simp
  calc _ = -I 1 1 s (θ₁ * mc 4) * k * (θ₂ ^ (ν s - 1) * (θ₁ - 1) ^ ν s) := by rw [← h4]; ring
    _ ≤ -I 1 1 s (θ₂ * mc 4) * (θ₂ ^ (ν s - 1) * (θ₁ - 1) ^ ν s) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- The normalized gap stays away from zero. -/
theorem W_lower {s : ℝ} (hs : 4 < s) : ∃ w > 0, ∀ θ > 1, w ≤ W s θ := by
  have hm := mc_pos (d := 4) le_rfl
  obtain ⟨U, hM, hQ, hD⟩ := exists_optimizer
  have hU : 0 < M U := by rw [hM]; exact hm
  have hT : 0 < T s U := by
    refine lt_of_le_of_ne (T_nonneg s U) fun h0 => ?_
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (norm_nonneg (U.val x)) s)
      (integrable_T (by linarith) U)).1 h0.symm
    have h2 : M U = 0 := by
      rw [M_int, integral_eq_zero_of_ae]
      filter_upwards [h1] with x e
      simp only [Pi.zero_apply] at e ⊢
      rw [Real.rpow_eq_zero (norm_nonneg _) (by linarith)] at e
      rw [e, sq, zero_mul]
    exact hU.ne' h2
  have hs4 : 0 < s - 4 := by linarith
  obtain ⟨η, hη⟩ : ∃ η, η = (D U / (2 * T s U)) ^ (2 / (s - 4)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact Real.rpow_pos_of_pos (by positivity) _
  have hη2 : η ^ ((s - 4) / 2) = D U / (2 * T s U) := by
    rw [hη, ← Real.rpow_mul (by positivity), show 2 / (s - 4) * ((s - 4) / 2) = 1 by field_simp,
      Real.rpow_one]
  obtain ⟨r1, r2⟩ := ν_rel hs
  refine ⟨η * D U / 2, by positivity, fun θ hθ => ?_⟩
  have hθ0 : 0 < θ := by linarith
  have hu : 0 < θ - 1 := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = η * ((θ - 1) ^ (ν s - 1) * θ ^ (-ν s)) := ⟨_, rfl⟩
  have q1 : 0 < (θ - 1) ^ (ν s - 1) := Real.rpow_pos_of_pos hu _
  have q2 : 0 < θ ^ (-ν s) := Real.rpow_pos_of_pos hθ0 _
  have hL0 : 0 < L := by rw [hL]; positivity
  have hLp : L ^ ((s - 4) / 2) = D U / (2 * T s U) * ((θ - 1) * θ ^ (-((s - 2) / 2))) := by
    rw [hL, Real.mul_rpow hη0.le (by positivity), Real.mul_rpow q1.le q2.le, ← Real.rpow_mul hu.le,
      ← Real.rpow_mul hθ0.le, hη2, neg_mul, r2, show (ν s - 1) * ((s - 4) / 2) = 1 by linarith, Real.rpow_one]
  obtain ⟨V, v1, v2, v3, v4⟩ := scale U hθ0 hL0
  have h1 := I_le hs V
  have hTk : θ ^ (s / 2) * L ^ ((s - 2) / 2) * T s U = θ * L * ((θ - 1) * D U / 2) := by
    rw [show (s - 2) / 2 = (s - 4) / 2 + 1 by ring, Real.rpow_add_one hL0.ne', hLp,
      show -((s - 2) / 2) = 1 - s / 2 by ring, Real.rpow_sub hθ0, Real.rpow_one]
    have : 0 < θ ^ (s / 2) := Real.rpow_pos_of_pos hθ0 _
    field_simp
  rw [En_eq _ _ (by linarith), v1, v2, v3, v4 s, hTk, hQ, hM] at h1
  have h2 : θ * L * ((θ - 1) * D U / 2) ≤ -I 1 1 s (θ * mc 4) := by linarith
  have p2 : 0 < θ ^ (ν s - 1) := Real.rpow_pos_of_pos hθ0 _
  have p3 : 0 < (θ - 1) ^ ν s := Real.rpow_pos_of_pos hu _
  rw [W, le_div_iff₀ p3]
  have h3 : θ * L * ((θ - 1) * D U / 2) * θ ^ (ν s - 1) = η * D U / 2 * (θ - 1) ^ ν s := by
    have e1 : (θ - 1) ^ ν s = (θ - 1) ^ (ν s - 1) * (θ - 1) := by
      rw [← Real.rpow_add_one hu.ne']; congr 1; ring
    have e2 : θ ^ (-ν s) * θ * θ ^ (ν s - 1) = 1 := by
      rw [← Real.rpow_add_one hθ0.ne', ← Real.rpow_add hθ0, show -ν s + 1 + (ν s - 1) = 0 by ring,
        Real.rpow_zero]
    rw [e1, hL]
    calc _ = η * D U / 2 * ((θ - 1) ^ (ν s - 1) * (θ - 1)) * (θ ^ (-ν s) * θ * θ ^ (ν s - 1)) := by ring
      _ = _ := by rw [e2, mul_one]
  rw [← h3]
  exact mul_le_mul_of_nonneg_right h2 p2.le

/-- The limit for the normalized problem. -/
theorem limit_one {s : ℝ} (hs : 4 < s) : ∃ κ > 0,
    Tendsto (fun m => -I 1 1 s m / (m - mc 4) ^ ν s) (𝓝[>] (mc 4)) (𝓝 κ) := by
  have hm := mc_pos (d := 4) le_rfl
  obtain ⟨w, hw, hW⟩ := W_lower hs
  have hbdd : BddBelow (W s '' Ioi 1) := ⟨w, by rintro x ⟨θ, hθ, rfl⟩; exact hW θ hθ⟩
  have h1 := (W_mono hs).tendsto_nhdsGT hbdd
  have hl : w ≤ sInf (W s '' Ioi 1) :=
    le_csInf ⟨_, 2, by norm_num, rfl⟩ (by rintro x ⟨θ, hθ, rfl⟩; exact hW θ hθ)
  refine ⟨sInf (W s '' Ioi 1) * (mc 4 ^ ν s)⁻¹, mul_pos (hw.trans_le hl)
    (inv_pos.2 (Real.rpow_pos_of_pos hm _)), ?_⟩
  have h2 : Tendsto (fun m : ℝ => m / mc 4) (𝓝[>] (mc 4)) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun m : ℝ => m / mc 4) (𝓝 (mc 4)) (𝓝 (mc 4 / mc 4)) :=
        (continuous_id.div_const _).tendsto _
      rw [div_self hm.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m (hm' : mc 4 < m)
      exact (one_lt_div hm).2 hm'
  have h3 : Tendsto (fun m : ℝ => (m / mc 4) ^ (1 - ν s)) (𝓝[>] (mc 4)) (𝓝 1) := by
    have h4 : ContinuousAt (fun x : ℝ => x ^ (1 - ν s)) 1 :=
      Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
    have h5 := h4.tendsto.comp (h2.mono_right nhdsWithin_le_nhds)
    rwa [Real.one_rpow] at h5
  have h6 := ((h1.comp h2).mul h3).mul_const (mc 4 ^ ν s)⁻¹
  rw [mul_one] at h6
  refine h6.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m (hm' : mc 4 < m)
  have hm0 : 0 < m := hm.trans hm'
  have hθ : 0 < m / mc 4 := by positivity
  have hu : 0 < m / mc 4 - 1 := by have := (one_lt_div hm).2 hm'; linarith
  simp only [Function.comp_apply]
  rw [W, div_mul_cancel₀ _ hm.ne']
  have e1 : (m - mc 4) ^ ν s = (m / mc 4 - 1) ^ ν s * mc 4 ^ ν s := by
    rw [← Real.mul_rpow hu.le hm.le]; congr 1; field_simp
  have e2 : (m / mc 4) ^ (ν s - 1) * (m / mc 4) ^ (1 - ν s) = 1 := by
    rw [← Real.rpow_add hθ, show ν s - 1 + (1 - ν s) = 0 by ring, Real.rpow_zero]
  have p3 : 0 < (m / mc 4 - 1) ^ ν s := Real.rpow_pos_of_pos hu _
  have p4 : 0 < mc 4 ^ ν s := Real.rpow_pos_of_pos hm _
  rw [e1]
  calc _ = -I 1 1 s m * ((m / mc 4) ^ (ν s - 1) * (m / mc 4) ^ (1 - ν s)) /
        ((m / mc 4 - 1) ^ ν s * mc 4 ^ ν s) := by field_simp
    _ = _ := by rw [e2, mul_one]

theorem I_neg {s m : ℝ} (hs : 4 < s) (hm' : mc 4 < m) : I 1 1 s m < 0 := by
  have hm := mc_pos (d := 4) le_rfl
  obtain ⟨w, hw, hW⟩ := W_lower hs
  have h1 := hW (m / mc 4) ((one_lt_div hm).2 hm')
  have hu : 0 < m / mc 4 - 1 := by have := (one_lt_div hm).2 hm'; linarith
  have hθ : 0 < m / mc 4 := by linarith
  have p2 : 0 < (m / mc 4) ^ (ν s - 1) := Real.rpow_pos_of_pos hθ _
  have p3 : 0 < (m / mc 4 - 1) ^ ν s := Real.rpow_pos_of_pos hu _
  rw [W, div_mul_cancel₀ _ hm.ne', le_div_iff₀ p3] at h1
  by_contra hcon
  push_neg at hcon
  have h2 : 0 < w * (m / mc 4 - 1) ^ ν s := by positivity
  have h3 : -I 1 1 s m * (m / mc 4) ^ (ν s - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) p2.le
  linarith

/-- A function has at most one critical exponent at a point. -/
theorem exponent_unique {f : ℝ → ℝ} {x p q c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (h : Tendsto (fun m => f m / (m - x) ^ p) (𝓝[>] x) (𝓝 c))
    (h' : Tendsto (fun m => f m / (m - x) ^ q) (𝓝[>] x) (𝓝 c')) : p = q := by
  have key : ∀ {p q c c' : ℝ}, 0 < c → 0 < c' → Tendsto (fun m => f m / (m - x) ^ p) (𝓝[>] x) (𝓝 c) →
      Tendsto (fun m => f m / (m - x) ^ q) (𝓝[>] x) (𝓝 c') → ¬ p < q := by
    intro p q c c' hc hc' h h' hlt
    have h1 := h.div h' hc'.ne'
    have h2 : Tendsto (fun m : ℝ => (m - x) ^ (q - p)) (𝓝[>] x) (𝓝 0) := by
      have h3 : ContinuousAt (fun y : ℝ => y ^ (q - p)) 0 :=
        Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
      have h4 : Tendsto (fun m : ℝ => m - x) (𝓝[>] x) (𝓝 0) := by
        have : Tendsto (fun m : ℝ => m - x) (𝓝 x) (𝓝 (x - x)) := (continuous_id.sub continuous_const).tendsto _
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h5 := h3.tendsto.comp h4
      rwa [Real.zero_rpow (by linarith)] at h5
    have h6 : Tendsto (fun m : ℝ => (m - x) ^ (q - p)) (𝓝[>] x) (𝓝 (c / c')) := by
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin, h.eventually_const_lt hc] with m (hm : x < m) hpos
      have hu : 0 < m - x := by linarith
      have q1 : 0 < (m - x) ^ p := Real.rpow_pos_of_pos hu _
      have q2 : 0 < (m - x) ^ q := Real.rpow_pos_of_pos hu _
      have hf : f m ≠ 0 := by rintro e; rw [e, zero_div] at hpos; exact lt_irrefl _ hpos
      rw [Real.rpow_sub hu, Pi.div_apply]; field_simp
    have h7 := tendsto_nhds_unique h2 h6
    have : 0 < c / c' := by positivity
    linarith
  rcases lt_trichotomy p q with h1 | h1 | h1
  · exact absurd h1 (key hc hc' h h')
  · exact h1
  · exact absurd h1 (key hc' hc h' h)

/-- **GC55.** -/
theorem gc55 : ∃ μ > 0, ∀ s > 4, ∃ κ > 0, ∀ β > 0, ∀ γ > 0,
    (∀ m, 0 < m → m ≤ μ / β → I β γ s m = 0) ∧ (∀ m > μ / β, I β γ s m < 0) ∧
    Tendsto (fun m => -I β γ s m / (m - μ / β) ^ ((s - 2) / (s - 4))) (𝓝[>] (μ / β))
      (𝓝 (κ * ((β / γ) ^ (2 / (s - 4)) * β ^ ((s - 2) / (s - 4))))) ∧
    (∀ m, I β γ s m = (β / γ) ^ (2 / (s - 4)) * I 1 1 s (β * m)) ∧
    ∀ ν' c' : ℝ, 0 < c' → Tendsto (fun m => -I β γ s m / (m - μ / β) ^ ν') (𝓝[>] (μ / β)) (𝓝 c') →
      ν' = (s - 2) / (s - 4) := by
  have hm := mc_pos (d := 4) le_rfl
  refine ⟨mc 4, hm, fun s hs => ?_⟩
  obtain ⟨κ, hκ, hlim⟩ := limit_one hs
  refine ⟨κ, hκ, fun β hβ γ hγ => ?_⟩
  have hc0 : 0 < (β / γ) ^ (2 / (s - 4)) := Real.rpow_pos_of_pos (by positivity) _
  have hβν : 0 < β ^ ν s := Real.rpow_pos_of_pos hβ _
  have hT : Tendsto (fun m => -I β γ s m / (m - mc 4 / β) ^ ((s - 2) / (s - 4))) (𝓝[>] (mc 4 / β))
      (𝓝 (κ * ((β / γ) ^ (2 / (s - 4)) * β ^ ((s - 2) / (s - 4))))) := by
    have h2 : Tendsto (fun m : ℝ => β * m) (𝓝[>] (mc 4 / β)) (𝓝[>] (mc 4)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun m : ℝ => β * m) (𝓝 (mc 4 / β)) (𝓝 (β * (mc 4 / β))) :=
          (continuous_const.mul continuous_id).tendsto _
        rw [mul_div_cancel₀ _ hβ.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with m (hm' : mc 4 / β < m)
        rw [div_lt_iff₀ hβ] at hm'
        show mc 4 < β * m
        linarith
    refine ((hlim.comp h2).mul_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m (hm' : mc 4 / β < m)
    have hu : 0 < m - mc 4 / β := by linarith
    have e : (β * m - mc 4) ^ ν s = β ^ ν s * (m - mc 4 / β) ^ ν s := by
      rw [← Real.mul_rpow hβ.le hu.le]; congr 1; field_simp
    have p : 0 < (m - mc 4 / β) ^ ν s := Real.rpow_pos_of_pos hu _
    show -I 1 1 s (β * m) / (β * m - mc 4) ^ ν s * ((β / γ) ^ (2 / (s - 4)) * β ^ ν s) =
      -I β γ s m / (m - mc 4 / β) ^ ν s
    rw [e, I_scale hβ hγ hs]; field_simp
  refine ⟨fun m h0 h1 => ?_, fun m h1 => ?_, hT, I_scale hβ hγ hs, fun ν' c' hc' h' => ?_⟩
  · rw [I_scale hβ hγ hs, I_zero hs (by positivity) (by rw [le_div_iff₀ hβ] at h1; linarith), mul_zero]
  · rw [I_scale hβ hγ hs]
    refine mul_neg_of_pos_of_neg hc0 (I_neg hs ?_)
    rw [gt_iff_lt, div_lt_iff₀ hβ] at h1; linarith
  · exact exponent_unique hc' (by positivity) h' hT

/-- **The exponent changes exactly with `s`.** -/
theorem exponent_injective {s s' : ℝ} (hs : 4 < s) (hs' : 4 < s') :
    (s - 2) / (s - 4) = (s' - 2) / (s' - 4) ↔ s = s' := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [div_eq_div_iff (by linarith) (by linarith)] at h
  linarith

end ReyesMath.GC55
