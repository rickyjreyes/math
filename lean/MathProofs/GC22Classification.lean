import MathProofs.GC22Exist

/-!
# GC22: which constant-coefficient equations are well posed

For `∑_{j ≤ n+1} P_j(∇) ∂ₜ^j u = 0` on `ℝ^d`, with arbitrary complex polynomials `P_j` of any degree and
any temporal order `n + 1 ≥ 1`, and `P_{n+1} ≠ 0`:

* `gc22`: the Cauchy problem is well posed in Sobolev spaces on `[0,∞)` (existence and uniqueness for
  data in some `H^{2k}`, with `‖∂ₜ^j u(t)‖_{L²} ≤ C e^{ωt} ∑ ‖∂ₜ^i u(0)‖_{H^{2k}}`) if and only if

  1. the real parts of the roots `τ` of `∑ P_j(iξ) τ^j = 0` are bounded above, uniformly in `ξ`;
  2. `|P_j(iξ)| ≤ C (1 + |ξ|²)^k (|P_{n+1}(iξ)| + |P_n(iξ)|)` for `j < n`.

* `gc22_on`: the same on a bounded time interval, with the real parts bounded by `C (1 + log(1 + |ξ|²))`.
* `gc22_petrowsky`: if `P_{n+1} = 1`, condition 2 always holds, which is the classical criterion.
* `gc22_degenerate`: condition 2 is not superfluous: for `Δ²∂ₜ²u + u = 0` condition 1 holds and the
  problem is ill posed.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC22
open Sobolev SpectralConc FMult

variable {d n : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The norm of `H^{2k}`. -/
def sobNorm (k : ℕ) (u : L2 d) : ℝ := √(∫ ξ, (bw ξ ^ k * ‖FU u ξ‖) ^ 2)

theorem integrable_sob {k : ℕ} {u : L2 d} (hu : InH k u) :
    Integrable (fun ξ => (bw ξ ^ k * ‖FU u ξ‖) ^ 2) volume := by
  refine (MemLp.norm hu).integrable_sq.congr (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (bw_pos ξ).le k)]

/-- Well-posedness on `[0,∞)` in the scale of Sobolev spaces. -/
def WellPosed (P : Fin (n + 2) → MvPolynomial (Fin d) ℂ) : Prop :=
  ∃ (k : ℕ) (C ω : ℝ), ∀ g : Fin (n + 1) → L2 d, (∀ j, InH k (g j)) →
    ∃ U : Fin (n + 1) → ℝ → L2 d, (∀ T > 0, IsSol P T g U) ∧
      (∀ j, ∀ t ≥ 0, ‖U j t‖ ≤ C * Real.exp (ω * t) * ∑ i, sobNorm k (g i)) ∧
      ∀ V : Fin (n + 1) → ℝ → L2 d, (∀ T > 0, IsSol P T g V) → ∀ j, ∀ t ≥ 0, V j t = U j t

/-- Well-posedness on `[0,T]` in the scale of Sobolev spaces. -/
def WellPosedOn (T : ℝ) (P : Fin (n + 2) → MvPolynomial (Fin d) ℂ) : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ g : Fin (n + 1) → L2 d, (∀ j, InH k (g j)) →
    ∃ U : Fin (n + 1) → ℝ → L2 d, IsSol P T g U ∧
      (∀ j, ∀ t ∈ Icc 0 T, ‖U j t‖ ≤ C * ∑ i, sobNorm k (g i)) ∧
      ∀ V : Fin (n + 1) → ℝ → L2 d, IsSol P T g V → ∀ j, ∀ t ∈ Icc 0 T, V j t = U j t

/-- `τ` is a characteristic root at frequency `ξ`. -/
def IsChar (P : Fin (n + 2) → MvPolynomial (Fin d) ℂ) (ξ : Rd) (τ : ℂ) : Prop :=
  sym (P (Fin.last (n + 1))) ξ ≠ 0 ∧ ∑ j, sym (P j) ξ * τ ^ (j : ℕ) = 0

/-- The lower coefficients are controlled by the top two. -/
def Tame (P : Fin (n + 2) → MvPolynomial (Fin d) ℂ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), ∀ (ξ : Rd) (j : Fin n), ‖sym (P j.castSucc.castSucc) ξ‖ ≤
    C * bw ξ ^ k * (‖sym (P (Fin.last (n + 1))) ξ‖ + ‖sym (P (Fin.last n).castSucc) ξ‖)

theorem char_iff {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} {ξ : Rd} {τ : ℂ}
    (h0 : sym (P (Fin.last (n + 1))) ξ ≠ 0) : IsChar P ξ τ ↔ (poly (co P ξ)).eval τ = 0 := by
  have h : ∑ j, sym (P j) ξ * τ ^ (j : ℕ) =
      sym (P (Fin.last (n + 1))) ξ * (poly (co P ξ)).eval τ := by
    rw [Fin.sum_univ_castSucc, poly_eval, mul_add, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [co, Fin.coe_castSucc]; field_simp
  rw [IsChar, h]
  simp [h0]

/-! ### Sufficiency -/

theorem const_growth (n : ℕ) {c : ℝ} (hc : 0 ≤ c) : ∃ D, 0 ≤ D ∧ ∀ x : ℝ, 1 ≤ x →
    K (1 + Cst n * (c * x)) n * ((n + 1) * (Cst n * (c * x)) + 1) ≤ D * x ^ ((n + 1) ^ 2 + 1) := by
  have hC := Cst_pos n
  refine ⟨(2 * (2 + Cst n * c)) ^ ((n + 1) ^ 2) * ((n + 1) * (Cst n * c) + 1), by positivity,
    fun x hx => ?_⟩
  have h1 : 2 * (1 + (1 + Cst n * (c * x))) ≤ 2 * (2 + Cst n * c) * x := by nlinarith
  have h2 : (n + 1) * (Cst n * (c * x)) + 1 ≤ ((n + 1) * (Cst n * c) + 1) * x := by nlinarith
  rw [K]
  calc _ ≤ (2 * (2 + Cst n * c) * x) ^ ((n + 1) ^ 2) * (((n + 1) * (Cst n * c) + 1) * x) := by
        gcongr
    _ = _ := by rw [mul_pow]; ring

/-- Bound for the flow from the two conditions. -/
theorem flow_bound {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} (hT : Tame P) :
    ∃ (D : ℝ) (N : ℕ), 0 ≤ D ∧ ∀ (ξ : Rd) (ω : ℝ), sym (P (Fin.last (n + 1))) ξ ≠ 0 →
      (∀ τ, IsChar P ξ τ → τ.re ≤ ω) → ∀ (v : Fin (n + 1) → ℂ) (t : ℝ), 0 ≤ t →
      ‖flow t (co P ξ) v‖ ≤ D * bw ξ ^ N * Real.exp ((ω + n) * t) * ‖v‖ := by
  obtain ⟨C, k, hC⟩ := hT
  obtain ⟨D, hD, hDb⟩ := const_growth n (c := |C| + 1) (by positivity)
  refine ⟨D, k * ((n + 1) ^ 2 + 1), hD, fun ξ ω h0 hω v t ht => ?_⟩
  have hbk : 1 ≤ bw ξ ^ k := one_le_pow₀ (one_le_bw ξ)
  have hL : 1 ≤ (|C| + 1) * bw ξ ^ k := by nlinarith [abs_nonneg C]
  have h1 := flow_le hL (fun r hr => hω r ((char_iff h0).2 hr)) (fun i hi => by
    have h2 := hC ξ ⟨i, hi⟩
    have h3 : (⟨i, hi⟩ : Fin n).castSucc.castSucc = i.castSucc := rfl
    rw [h3] at h2
    have h4 : 0 < ‖sym (P (Fin.last (n + 1))) ξ‖ := norm_pos_iff.2 h0
    rw [co, co, norm_div, norm_div, div_le_iff₀ h4]
    refine h2.trans ?_
    have h5 : C * bw ξ ^ k ≤ (|C| + 1) * bw ξ ^ k := by
      have := le_abs_self C
      gcongr; linarith
    calc _ ≤ (|C| + 1) * bw ξ ^ k *
          (‖sym (P (Fin.last (n + 1))) ξ‖ + ‖sym (P (Fin.last n).castSucc) ξ‖) := by gcongr
      _ = _ := by field_simp) v ht
  refine h1.trans ?_
  have h6 : (1 + t) ^ n ≤ Real.exp (n * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) n
  have h7 := hDb (bw ξ ^ k) hbk
  rw [← pow_mul] at h7
  have h8 : 0 ≤ D * bw ξ ^ (k * ((n + 1) ^ 2 + 1)) :=
    mul_nonneg hD (pow_nonneg (bw_pos ξ).le _)
  calc _ ≤ D * bw ξ ^ (k * ((n + 1) ^ 2 + 1)) * ‖v‖ * Real.exp (n * t) * Real.exp (ω * t) := by
        gcongr
    _ = _ := by rw [add_mul, Real.exp_add]; ring

/-- A pointwise bound for the flow gives the solution with its estimate. -/
theorem solve {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} (hP : P (Fin.last (n + 1)) ≠ 0)
    {N : ℕ} {T : ℝ} {m : ℝ → ℝ} {M : ℝ} (hm0 : ∀ t ∈ Icc 0 T, 0 ≤ m t) (hm : ∀ t ∈ Icc 0 T, m t ≤ M)
    (hb : ∀ ξ : Rd, sym (P (Fin.last (n + 1))) ξ ≠ 0 → ∀ v, ∀ t ∈ Icc 0 T,
      ‖flow t (co P ξ) v‖ ≤ m t * bw ξ ^ N * ‖v‖)
    {g : Fin (n + 1) → L2 d} (hg : ∀ j, InH N (g j)) :
    IsSol P T g (solU P g) ∧ ∀ j, ∀ t ∈ Icc 0 T,
      ‖solU P g j t‖ ≤ m t * (n + 1) * ∑ i, sobNorm N (g i) := by
  obtain ⟨G, hG⟩ : ∃ G : Rd → ℝ, G = fun ξ => ∑ i, bw ξ ^ N * ‖FU (g i) ξ‖ := ⟨_, rfl⟩
  have hGi : ∀ i, MemLp (fun ξ => bw ξ ^ N * ‖FU (g i) ξ‖) 2 volume := fun i => by
    refine (MemLp.norm (hg i)).ae_eq (Eventually.of_forall fun ξ => ?_)
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (bw_pos ξ).le N)]
  have hGm : MemLp G 2 volume := by rw [hG]; exact memLp_finset_sum _ fun i _ => hGi i
  have hG0 : ∀ ξ, 0 ≤ G ξ := fun ξ => by
    rw [hG]; exact Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (bw_pos ξ).le N) (norm_nonneg _)
  have hv : ∀ ξ, bw ξ ^ N * ‖vec g ξ‖ ≤ G ξ := fun ξ => by
    have h1 : ‖vec g ξ‖ ≤ ∑ i, ‖FU (g i) ξ‖ :=
      (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun i =>
        Finset.single_le_sum (f := fun i => ‖FU (g i) ξ‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    rw [hG]; simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (bw_pos ξ).le N)
  have hpt : ∀ᵐ ξ ∂(volume : Measure Rd), ∀ t ∈ Icc 0 T, ‖uhat P g t ξ‖ ≤ m t * G ξ := by
    filter_upwards [ae_sym_ne_zero hP] with ξ h0 t ht
    refine (hb ξ h0 (vec g ξ) t ht).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hv ξ) (hm0 t ht)
  obtain ⟨hS, hFU⟩ := isSol_solU hP g (T := T) (hGm.const_mul M) (by
    filter_upwards [hpt] with ξ h t ht
    exact (h t ht).trans (mul_le_mul_of_nonneg_right (hm t ht) (hG0 ξ)))
  refine ⟨hS, fun j t ht => ?_⟩
  have hs0 : ∀ i, 0 ≤ sobNorm N (g i) := fun i => Real.sqrt_nonneg _
  have hsq : ∀ i, sobNorm N (g i) ^ 2 = ∫ ξ, (bw ξ ^ N * ‖FU (g i) ξ‖) ^ 2 := fun i =>
    Real.sq_sqrt (integral_nonneg fun ξ => sq_nonneg _)
  have h1 : ‖solU P g j t‖ ^ 2 ≤ (m t * (n + 1) * ∑ i, sobNorm N (g i)) ^ 2 := by
    rw [← norm_FU, SpectralConc.norm_sq_L2]
    have h2 : ∀ᵐ ξ ∂(volume : Measure Rd), ‖FU (solU P g j t) ξ‖ ^ 2 ≤
        m t ^ 2 * ((n + 1) * ∑ i, (bw ξ ^ N * ‖FU (g i) ξ‖) ^ 2) := by
      filter_upwards [hpt, hFU j t ht] with ξ e1 e2
      rw [e2]
      have e3 := (norm_le_pi_norm (uhat P g t ξ) j).trans (e1 t ht)
      have e4 : G ξ ^ 2 ≤ (n + 1) * ∑ i, (bw ξ ^ N * ‖FU (g i) ξ‖) ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (n + 1))))
          (f := fun i => bw ξ ^ N * ‖FU (g i) ξ‖)
        rw [Finset.card_univ, Fintype.card_fin] at this
        rw [hG]; push_cast at this; exact this
      calc _ ≤ (m t * G ξ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e3 2
        _ = m t ^ 2 * G ξ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e4 (sq_nonneg _)
    have hint := ((integrable_finset_sum Finset.univ fun i _ => integrable_sob (hg i)).const_mul
      ((n : ℝ) + 1)).const_mul (m t ^ 2)
    refine (integral_mono_ae (integrable_norm_sq_L2 _) hint h2).trans ?_
    rw [integral_const_mul, integral_const_mul, integral_finset_sum _ fun i _ => integrable_sob (hg i)]
    simp only [← hsq]
    have h3 : ∑ i, sobNorm N (g i) ^ 2 ≤ (∑ i, sobNorm N (g i)) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hs0 i
    have h4 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc _ ≤ m t ^ 2 * (((n : ℝ) + 1) ^ 2 * (∑ i, sobNorm N (g i)) ^ 2) := by gcongr
      _ = _ := by ring
  have h5 : 0 ≤ m t * (n + 1) * ∑ i, sobNorm N (g i) :=
    mul_nonneg (mul_nonneg (hm0 t ht) (by positivity)) (Finset.sum_nonneg fun i _ => hs0 i)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h5 two_ne_zero).1 h1

/-! ### Necessity -/

theorem flow_smul (t : ℝ) (a v : Fin (n + 1) → ℂ) (c : ℂ) : flow t a (c • v) = c • flow t a v :=
  map_smul _ _ _

attribute [local irreducible] flow

theorem continuousAt_co {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} {ξ : Rd}
    (h0 : sym (P (Fin.last (n + 1))) ξ ≠ 0) : ContinuousAt (co P) ξ :=
  continuousAt_pi.2 fun _ => (continuous_sym _).continuousAt.div (continuous_sym _).continuousAt h0

theorem FU_smul_ind {B : Set Rd} (hB : MeasurableSet B) (hfin : volume B ≠ ⊤) (c : ℂ) :
    (FU (c • (FU (d := d)).symm (ind B hB hfin)) : Rd → ℂ) =ᵐ[volume] B.indicator fun _ => c := by
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [Lp.coeFn_smul c (ind B hB hfin), coeFn_ind B hB hfin] with ξ e1 e2
  rw [e1, Pi.smul_apply, e2]
  by_cases h : ξ ∈ B <;> simp [h]

theorem cont_left {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : ℝ × X × Y → Z} (hf : Continuous f) (t : ℝ) (v : Y) : Continuous fun a : X => f (t, a, v) :=
  hf.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))

theorem cont_pair {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : ℝ × X × Y → Z} (hf : Continuous f) (v : Y) : Continuous fun q : ℝ × X => f (q.1, q.2, v) :=
  hf.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

theorem continuous_flow_left (t : ℝ) (v : Fin (n + 1) → ℂ) :
    Continuous fun a : Fin (n + 1) → ℂ => flow t a v := cont_left continuous_flow t v

theorem continuous_flow_pair (v : Fin (n + 1) → ℂ) :
    Continuous fun q : ℝ × (Fin (n + 1) → ℂ) => flow q.1 q.2 v := cont_pair continuous_flow v

/-- A strict inequality at `ξ₀` holds with room on a ball, on which the flow is bounded. -/
theorem exists_ball {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} {k : ℕ} {q t : ℝ} (hq0 : 0 ≤ q)
    (T : ℝ) {ξ₀ : Rd} (h0 : sym (P (Fin.last (n + 1))) ξ₀ ≠ 0) (v : Fin (n + 1) → ℂ)
    (j : Fin (n + 1)) (hcon : q * (bw ξ₀ ^ k * ‖v‖) < ‖flow t (co P ξ₀) v j‖) :
    ∃ β m r M, 0 ≤ β ∧ 0 < m ∧ q * β < m ∧ 0 < r ∧ ∀ ξ ∈ Metric.closedBall ξ₀ r,
      m < ‖flow t (co P ξ) v j‖ ∧ bw ξ ^ k * ‖v‖ < β ∧ ∀ s ∈ Icc 0 T, ‖flow s (co P ξ) v‖ ≤ M := by
  obtain ⟨a, ha⟩ : ∃ a, a = ‖flow t (co P ξ₀) v j‖ := ⟨_, rfl⟩
  rw [← ha] at hcon
  obtain ⟨b, hb⟩ : ∃ b, b = bw ξ₀ ^ k * ‖v‖ := ⟨_, rfl⟩
  rw [← hb] at hcon
  obtain ⟨β, hβ, hβ2⟩ : ∃ β, b < β ∧ q * β < a := by
    refine ⟨b + (a - q * b) / (2 * (q + 1)), by
      have : 0 < (a - q * b) / (2 * (q + 1)) := div_pos (by linarith) (by positivity)
      linarith, ?_⟩
    have h1 : q * ((a - q * b) / (2 * (q + 1))) ≤ (a - q * b) / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    rw [mul_add]; linarith
  have hb0 : 0 ≤ b := by rw [hb]; exact mul_nonneg (pow_nonneg (bw_pos ξ₀).le _) (norm_nonneg _)
  obtain ⟨m, hm1, hm2⟩ := exists_between hβ2
  have hm0 : 0 < m := lt_of_le_of_lt (mul_nonneg hq0 (hb0.trans hβ.le)) hm1
  have e1 : ∀ᶠ ξ in 𝓝 ξ₀, m < ‖flow t (co P ξ) v j‖ := by
    have h1 : Continuous fun a : Fin (n + 1) → ℂ => ‖flow t a v j‖ :=
      ((continuous_apply j).comp (continuous_flow_left t v)).norm
    have h2 : ContinuousAt (fun ξ => ‖flow t (co P ξ) v j‖) ξ₀ :=
      h1.continuousAt.comp (continuousAt_co h0)
    exact h2.eventually_const_lt (by beta_reduce; rw [← ha]; exact hm2)
  have e2 : ∀ᶠ ξ in 𝓝 ξ₀, bw ξ ^ k * ‖v‖ < β := by
    have : ContinuousAt (fun ξ : Rd => bw ξ ^ k * ‖v‖) ξ₀ :=
      ((continuous_bw.pow k).mul continuous_const).continuousAt
    exact this.eventually_lt_const (by beta_reduce; rw [← hb]; exact hβ)
  have e3 : ∀ᶠ ξ in 𝓝 ξ₀, sym (P (Fin.last (n + 1))) ξ ≠ 0 :=
    (continuous_sym _).continuousAt.eventually_ne h0
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((e1.and e2).and e3)
  have hcont : ContinuousOn (fun q : ℝ × Rd => flow q.1 (co P q.2) v)
      (Icc 0 T ×ˢ Metric.closedBall ξ₀ r) := by
    refine (continuous_flow_pair v).comp_continuousOn (continuousOn_fst.prodMk ?_)
    intro q hq
    exact ((continuousAt_co (hball hq.2).2).comp continuousAt_snd).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall ξ₀ r)).exists_bound_of_continuousOn hcont
  exact ⟨β, m, r, M, hb0.trans hβ.le, hm0, hm1, hr, fun ξ hξ =>
    ⟨(hball hξ).1.1, (hball hξ).1.2, fun s hs => hM (s, ξ) ⟨hs, hξ⟩⟩⟩

/-- Data concentrated in frequency on a set `B` of finite measure. -/
theorem bump {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} (hP : P (Fin.last (n + 1)) ≠ 0)
    {T M : ℝ} {B : Set Rd} (hBc : IsCompact B) (v : Fin (n + 1) → ℂ)
    (hM : ∀ ξ ∈ B, ∀ s ∈ Icc 0 T, ‖flow s (co P ξ) v‖ ≤ M) :
    ∃ g : Fin (n + 1) → L2 d, (∀ i, (FU (g i) : Rd → ℂ) =ᵐ[volume] B.indicator fun _ => v i) ∧
      (∀ k i, InH k (g i)) ∧ IsSol P T g (solU P g) ∧ ∀ j, ∀ t ∈ Icc 0 T,
        (FU (solU P g j t) : Rd → ℂ) =ᵐ[volume] B.indicator fun ξ => flow t (co P ξ) v j := by
  have hBm : MeasurableSet B := hBc.measurableSet
  have hBfin : volume B ≠ ⊤ := hBc.measure_lt_top.ne
  obtain ⟨g, hg⟩ : ∃ g : Fin (n + 1) → L2 d,
      g = fun i => v i • (FU (d := d)).symm (ind B hBm hBfin) := ⟨_, rfl⟩
  have hgF : ∀ i, (FU (g i) : Rd → ℂ) =ᵐ[volume] B.indicator fun _ => v i := fun i => by
    rw [hg]; exact FU_smul_ind hBm hBfin (v i)
  have hu : ∀ᵐ ξ ∂(volume : Measure Rd), ∀ s, uhat P g s ξ = B.indicator (fun ξ => flow s (co P ξ) v) ξ := by
    filter_upwards [ae_all_iff.2 hgF] with ξ e s
    by_cases hξ : ξ ∈ B
    · have h1 : vec g ξ = v := by funext i; rw [vec, e i, indicator_of_mem hξ]
      rw [uhat, h1, indicator_of_mem hξ]
    · have h1 : vec g ξ = (0 : ℂ) • v := by
        funext i; rw [vec, e i, indicator_of_notMem hξ, zero_smul]; rfl
      rw [uhat, h1, flow_smul, zero_smul, indicator_of_notMem hξ]
  obtain ⟨hS, hSF⟩ := isSol_solU hP g (T := T) (G₀ := B.indicator fun _ => M)
    (memLp_indicator_const 2 hBm M (Or.inr hBfin)) (by
      filter_upwards [hu] with ξ e s hs
      rw [e s]
      by_cases hξ : ξ ∈ B
      · rw [indicator_of_mem hξ, indicator_of_mem hξ]; exact hM ξ hξ s hs
      · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, norm_zero])
  refine ⟨g, hgF, fun k i => ?_, hS, fun j t ht => ?_⟩
  · obtain ⟨R, hR⟩ := hBc.isBounded.exists_norm_le
    refine inH_of_bounded (R := R) ?_
    filter_upwards [hgF i] with ξ e hξ
    rw [e, indicator_of_notMem]
    exact fun hmem => absurd (hR ξ hmem) (not_le.2 hξ)
  · filter_upwards [hSF j t ht, hu] with ξ e1 e2
    rw [e1, e2 t]
    by_cases hξ : ξ ∈ B
    · rw [indicator_of_mem hξ, indicator_of_mem hξ]
    · rw [indicator_of_notMem hξ, indicator_of_notMem hξ]; rfl

theorem integral_ind_sq {B : Set Rd} (hBm : MeasurableSet B) (c : ℝ) :
    ∫ ξ, B.indicator (fun _ => c ^ 2) ξ = (c * √(volume B).toReal) ^ 2 := by
  rw [integral_indicator_const _ hBm, smul_eq_mul, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
    mul_comm]; rfl

/-- **Localization in frequency**: an estimate for the solutions gives the corresponding bound for the
flow at every frequency. -/
theorem pointwise {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} (hP : P (Fin.last (n + 1)) ≠ 0)
    {T : ℝ} {k : ℕ} {c t : ℝ} (hc : 0 ≤ c) (ht : t ∈ Icc 0 T)
    (h : ∀ g : Fin (n + 1) → L2 d, (∀ j, InH k (g j)) → ∃ U : Fin (n + 1) → ℝ → L2 d,
      IsSol P T g U ∧ ∀ j, ‖U j t‖ ≤ c * ∑ i, sobNorm k (g i))
    {ξ₀ : Rd} (h0 : sym (P (Fin.last (n + 1))) ξ₀ ≠ 0) (v : Fin (n + 1) → ℂ) :
    ‖flow t (co P ξ₀) v‖ ≤ c * (n + 1) * bw ξ₀ ^ k * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by have := bw_pos ξ₀; positivity)).2 fun j => ?_
  by_contra hcon
  push_neg at hcon
  rw [mul_assoc] at hcon
  obtain ⟨β, m, r, M, hβ0, hm0, hm1, hr, hball⟩ := exists_ball (by positivity) T h0 v j hcon
  obtain ⟨B, hB⟩ : ∃ B : Set Rd, B = Metric.closedBall ξ₀ r := ⟨_, rfl⟩
  rw [← hB] at hball
  have hBc : IsCompact B := by rw [hB]; exact isCompact_closedBall _ _
  have hBm : MeasurableSet B := hBc.measurableSet
  have hBfin : volume B ≠ ⊤ := hBc.measure_lt_top.ne
  have hBpos : 0 < √(volume B).toReal := by
    refine Real.sqrt_pos.2 (ENNReal.toReal_pos ?_ hBfin)
    rw [hB]; exact (Metric.measure_closedBall_pos volume ξ₀ hr).ne'
  have hIi : ∀ x : ℝ, Integrable (B.indicator fun _ => x) (volume : Measure Rd) := fun x =>
    (integrable_indicator_iff hBm).2 (integrableOn_const hBfin)
  obtain ⟨g, hgF, hgH, hS, hSF⟩ := bump hP hBc v fun ξ hξ => (hball ξ hξ).2.2
  obtain ⟨U, hU, hUb⟩ := h g (hgH k)
  have h1 := hUb j
  rw [hU.unique hP hS j t ht] at h1
  have h7 : m * √(volume B).toReal ≤ ‖solU P g j t‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← norm_FU, SpectralConc.norm_sq_L2, ← integral_ind_sq hBm]
    refine integral_mono_ae (hIi _) (integrable_norm_sq_L2 _) ?_
    filter_upwards [hSF j t ht] with ξ e4
    rw [e4]
    by_cases hξ : ξ ∈ B
    · rw [indicator_of_mem hξ, indicator_of_mem hξ]
      exact pow_le_pow_left₀ hm0.le (hball ξ hξ).1.le 2
    · rw [indicator_of_notMem hξ]; exact sq_nonneg _
  have h4 : ∀ i, sobNorm k (g i) ≤ β * √(volume B).toReal := by
    intro i
    have h5 : ∫ ξ, (bw ξ ^ k * ‖FU (g i) ξ‖) ^ 2 ≤ (β * √(volume B).toReal) ^ 2 := by
      rw [← integral_ind_sq hBm]
      refine integral_mono_ae (integrable_sob (hgH k i)) (hIi _) ?_
      filter_upwards [hgF i] with ξ e6
      rw [e6]
      by_cases hξ : ξ ∈ B
      · rw [indicator_of_mem hξ, indicator_of_mem hξ]
        refine pow_le_pow_left₀ (mul_nonneg (pow_nonneg (bw_pos ξ).le _) (norm_nonneg _)) ?_ 2
        exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (pow_nonneg (bw_pos ξ).le _)).trans
          (hball ξ hξ).2.1.le
      · rw [indicator_of_notMem hξ, indicator_of_notMem hξ]; simp
    calc sobNorm k (g i) ≤ √((β * √(volume B).toReal) ^ 2) := Real.sqrt_le_sqrt h5
      _ = _ := Real.sqrt_sq (by positivity)
  have h6 : ‖solU P g j t‖ ≤ c * (n + 1) * β * √(volume B).toReal := by
    refine h1.trans ?_
    calc c * ∑ i, sobNorm k (g i) ≤ c * ∑ _i : Fin (n + 1), β * √(volume B).toReal := by
          gcongr with i; exact h4 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp; ring
  have h9 := le_of_mul_le_mul_right (h7.trans h6) hBpos
  linarith

/-- Roots and coefficients from a polynomial bound for the flow on `[0,T]`. -/
theorem tame_of_bound {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} (hP : P (Fin.last (n + 1)) ≠ 0)
    {T A : ℝ} {k : ℕ} (hT : 0 < T) (hA : 1 ≤ A)
    (h : ∀ ξ : Rd, sym (P (Fin.last (n + 1))) ξ ≠ 0 → ∀ t ∈ Icc 0 T, ∀ v,
      ‖flow t (co P ξ) v‖ ≤ A * bw ξ ^ k * ‖v‖) : Tame P := by
  refine ⟨4 * A * (1 / T + 2 * (n + 1) * A), 2 * k, fun ξ j => ?_⟩
  have hcl : IsClosed {ξ : Rd | ‖sym (P j.castSucc.castSucc) ξ‖ ≤
      4 * A * (1 / T + 2 * (n + 1) * A) * bw ξ ^ (2 * k) *
        (‖sym (P (Fin.last (n + 1))) ξ‖ + ‖sym (P (Fin.last n).castSucc) ξ‖)} :=
    isClosed_le (continuous_sym _).norm ((continuous_const.mul (continuous_bw.pow _)).mul
      ((continuous_sym _).norm.add (continuous_sym _).norm))
  have hd : Dense {ξ : Rd | sym (P (Fin.last (n + 1))) ξ ≠ 0} :=
    Measure.dense_of_ae (ae_sym_ne_zero hP)
  refine hcl.closure_subset_iff.2 (fun ξ h0 => ?_) (hd ξ)
  have hb : 1 ≤ bw ξ ^ k := one_le_pow₀ (one_le_bw ξ)
  have h1 := coeff_le (M := A * bw ξ ^ k) hT (by nlinarith) (fun t h0' h1' v => h ξ h0 t ⟨h0', h1'⟩ v)
    j.castSucc (by simp)
  have h4 : 0 < ‖sym (P (Fin.last (n + 1))) ξ‖ := norm_pos_iff.2 h0
  rw [co, co, norm_div, norm_div, div_le_iff₀ h4] at h1
  refine h1.trans ?_
  have h5 : 1 / T + 2 * (n + 1) * (A * bw ξ ^ k) ≤ (1 / T + 2 * (n + 1) * A) * bw ξ ^ k := by
    have : 0 < 1 / T := by positivity
    nlinarith
  have hb0 : 0 < bw ξ ^ k := by linarith
  have h6 : bw ξ ^ (2 * k) = bw ξ ^ k * bw ξ ^ k := by rw [two_mul, pow_add]
  calc _ ≤ 4 * (A * bw ξ ^ k) * ((1 / T + 2 * (n + 1) * A) * bw ξ ^ k) *
        (1 + ‖sym (P (Fin.last n).castSucc) ξ‖ / ‖sym (P (Fin.last (n + 1))) ξ‖) *
          ‖sym (P (Fin.last (n + 1))) ξ‖ := by gcongr
    _ = _ := by rw [h6]; field_simp

theorem sobNorm_sum_nonneg (k : ℕ) (g : Fin (n + 1) → L2 d) : 0 ≤ ∑ i, sobNorm k (g i) :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- **GC22.**  Necessary and sufficient conditions for well-posedness on `[0,∞)`. -/
theorem gc22 {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} (hP : P (Fin.last (n + 1)) ≠ 0) :
    WellPosed P ↔ (∃ ω : ℝ, ∀ (ξ : Rd) (τ : ℂ), IsChar P ξ τ → τ.re ≤ ω) ∧ Tame P := by
  constructor
  · rintro ⟨k, C, ω, h⟩
    have hpt : ∀ ξ : Rd, sym (P (Fin.last (n + 1))) ξ ≠ 0 → ∀ t ≥ 0, ∀ v,
        ‖flow t (co P ξ) v‖ ≤ |C| * Real.exp (ω * t) * (n + 1) * bw ξ ^ k * ‖v‖ := by
      intro ξ h0 t ht v
      refine pointwise hP (T := t + 1) (by positivity) ⟨ht, by linarith⟩ (fun g hg => ?_) h0 v
      obtain ⟨U, hU, hUb, -⟩ := h g hg
      refine ⟨U, hU _ (by linarith), fun j => (hUb j t ht).trans ?_⟩
      have := le_abs_self C
      have h1 := sobNorm_sum_nonneg k g
      gcongr
    constructor
    · refine ⟨ω, fun ξ τ hτ => ?_⟩
      have h0 := hτ.1
      have hr := (char_iff h0).1 hτ
      by_contra hcon
      push_neg at hcon
      obtain ⟨D, hD⟩ : ∃ D, D = |C| * (n + 1) * bw ξ ^ k := ⟨_, rfl⟩
      have h1 : ∀ t ≥ 0, Real.exp ((τ.re - ω) * t) ≤ D := fun t ht => by
        have h2 := root_le (T := t) (M := D * Real.exp (ω * t)) (fun v =>
          (hpt ξ h0 t ht v).trans (le_of_eq (by rw [hD]; ring))) hr
        rw [sub_mul, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
        exact h2
      have h3 : 0 < τ.re - ω := by linarith
      have h4 := h1 (|D| / (τ.re - ω)) (by positivity)
      rw [mul_div_cancel₀ _ h3.ne'] at h4
      have h5 := Real.add_one_le_exp |D|
      linarith [le_abs_self D]
    · refine tame_of_bound hP (T := 1) (A := |C| * Real.exp |ω| * (n + 1) + 1) (k := k) one_pos
        (by have : 0 ≤ |C| * Real.exp |ω| * (n + 1) := by positivity
            linarith) fun ξ h0 t ht v => ?_
      refine (hpt ξ h0 t ht.1 v).trans ?_
      have h1 : Real.exp (ω * t) ≤ Real.exp |ω| := Real.exp_le_exp.2 (by
        calc ω * t ≤ |ω| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1
          _ ≤ |ω| * 1 := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
          _ = _ := mul_one _)
      have h2 := bw_pos ξ
      have h3 : |C| * Real.exp (ω * t) * (n + 1) ≤ |C| * Real.exp |ω| * (n + 1) + 1 := by
        have : |C| * Real.exp (ω * t) * (n + 1) ≤ |C| * Real.exp |ω| * (n + 1) := by gcongr
        linarith
      gcongr
  · rintro ⟨⟨ω, hω⟩, hT⟩
    obtain ⟨D, N, hD, hb⟩ := flow_bound hT
    obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun t => D * Real.exp ((ω + n) * t) := ⟨_, rfl⟩
    have hs : ∀ g : Fin (n + 1) → L2 d, (∀ j, InH N (g j)) → ∀ T,
        IsSol P T g (solU P g) ∧ ∀ j, ∀ t ∈ Icc 0 T,
          ‖solU P g j t‖ ≤ m t * (n + 1) * ∑ i, sobNorm N (g i) := fun g hg T => by
      refine solve hP (M := D * Real.exp (|ω + n| * |T|)) (fun t _ => by rw [hm]; positivity)
        (fun t ht => ?_) (fun ξ h0 v t ht => ?_) hg
      · rw [hm]
        have h1 : (ω + n) * t ≤ |ω + n| * |T| :=
          mul_le_mul (le_abs_self _) (ht.2.trans (le_abs_self _)) ht.1 (abs_nonneg _)
        show D * _ ≤ _
        gcongr
      · refine (hb ξ ω h0 (fun τ => hω ξ τ) v t ht.1).trans (le_of_eq ?_)
        rw [hm]; ring
    refine ⟨N, D * (n + 1), ω + n, fun g hg => ⟨solU P g, fun T _ => (hs g hg T).1, fun j t ht => ?_,
      fun V hV j t ht => (hV (t + 1) (by linarith)).unique hP (hs g hg (t + 1)).1 j t
        ⟨ht, by linarith⟩⟩⟩
    refine ((hs g hg t).2 j t ⟨ht, le_rfl⟩).trans (le_of_eq ?_)
    rw [hm]; ring

/-- **GC22 on a bounded time interval.** -/
theorem gc22_on {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} (hP : P (Fin.last (n + 1)) ≠ 0)
    {T : ℝ} (hT : 0 < T) : WellPosedOn T P ↔
      (∃ C : ℝ, ∀ (ξ : Rd) (τ : ℂ), IsChar P ξ τ → τ.re ≤ C * (1 + Real.log (bw ξ))) ∧ Tame P := by
  constructor
  · rintro ⟨k, C, h⟩
    have hpt : ∀ ξ : Rd, sym (P (Fin.last (n + 1))) ξ ≠ 0 → ∀ t ∈ Icc 0 T, ∀ v,
        ‖flow t (co P ξ) v‖ ≤ (|C| * (n + 1) + 1) * bw ξ ^ k * ‖v‖ := by
      intro ξ h0 t ht v
      refine (pointwise hP (k := k) (c := |C|) (by positivity) ht (fun g hg => ?_) h0 v).trans ?_
      · obtain ⟨U, hU, hUb, -⟩ := h g hg
        refine ⟨U, hU, fun j => (hUb j t ht).trans ?_⟩
        have := le_abs_self C
        have h1 := sobNorm_sum_nonneg k g
        gcongr
      · have h2 := bw_pos ξ
        gcongr; linarith
    have hA : 1 ≤ |C| * (n + 1) + 1 := by
      have : 0 ≤ |C| * (n + 1) := by positivity
      linarith
    refine ⟨⟨(Real.log (|C| * (n + 1) + 1) + k) / T, fun ξ τ hτ => ?_⟩, tame_of_bound hP hT hA hpt⟩
    have h0 := hτ.1
    have h1 := root_le (T := T) (M := (|C| * (n + 1) + 1) * bw ξ ^ k) (fun v =>
      hpt ξ h0 T ⟨hT.le, le_rfl⟩ v) ((char_iff h0).1 hτ)
    have h2 := bw_pos ξ
    have h3 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, Real.log_mul (by linarith) (by positivity), Real.log_pow] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ hT]
    have h4 := Real.log_nonneg hA
    have h5 := Real.log_nonneg (one_le_bw ξ)
    have h6 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  · rintro ⟨⟨C, hC⟩, hTm⟩
    obtain ⟨D, N, hD, hb⟩ := flow_bound hTm
    obtain ⟨q, hq⟩ := exists_nat_ge (|C| * T)
    obtain ⟨E, hE⟩ : ∃ E, E = D * Real.exp ((|C| + n) * T) := ⟨_, rfl⟩
    have hE0 : 0 ≤ E := by rw [hE]; positivity
    have hpt : ∀ ξ : Rd, sym (P (Fin.last (n + 1))) ξ ≠ 0 → ∀ v, ∀ t ∈ Icc 0 T,
        ‖flow t (co P ξ) v‖ ≤ E * bw ξ ^ (N + q) * ‖v‖ := by
      intro ξ h0 v t ht
      have hl := Real.log_nonneg (one_le_bw ξ)
      refine (hb ξ (|C| * (1 + Real.log (bw ξ))) h0 (fun τ hτ => (hC ξ τ hτ).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) v t ht.1).trans ?_
      have h1 : (|C| * (1 + Real.log (bw ξ)) + n) * t ≤ (|C| + n) * T + q * Real.log (bw ξ) := by
        have h2 : (|C| * (1 + Real.log (bw ξ)) + n) * t ≤ (|C| * (1 + Real.log (bw ξ)) + n) * T :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
        nlinarith
      have h3 : Real.exp (q * Real.log (bw ξ)) = bw ξ ^ q := by
        rw [Real.exp_nat_mul, Real.exp_log (bw_pos ξ)]
      have h4 := Real.exp_le_exp.2 h1
      rw [Real.exp_add, h3] at h4
      have h5 := bw_pos ξ
      calc _ ≤ D * bw ξ ^ N * (Real.exp ((|C| + n) * T) * bw ξ ^ q) * ‖v‖ := by gcongr
        _ = _ := by rw [hE, pow_add]; ring
    refine ⟨N + q, E * (n + 1), fun g hg => ?_⟩
    obtain ⟨h1, h2⟩ := solve hP (m := fun _ => E) (fun _ _ => hE0) (fun _ _ => le_rfl) hpt hg
    exact ⟨solU P g, h1, h2, fun V hV => hV.unique hP h1⟩

/-- **Petrowsky's criterion**: for equations solved for the top time derivative only the roots matter. -/
theorem gc22_petrowsky {P : Fin (n + 2) → MvPolynomial (Fin d) ℂ} (hP : P (Fin.last (n + 1)) = 1) :
    WellPosed P ↔ ∃ ω : ℝ, ∀ (ξ : Rd) (τ : ℂ), ∑ j, sym (P j) ξ * τ ^ (j : ℕ) = 0 → τ.re ≤ ω := by
  have hs : ∀ ξ : Rd, sym (P (Fin.last (n + 1))) ξ = 1 := fun ξ => by rw [hP, sym, map_one]
  have hT : Tame P := by
    obtain ⟨C, hC⟩ : ∃ C : Fin n → ℝ, ∀ j, 0 ≤ C j ∧ ∃ k : ℕ, ∀ ξ : Rd,
        ‖sym (P j.castSucc.castSucc) ξ‖ ≤ C j * bw ξ ^ k :=
      ⟨fun j => (sym_growth (P j.castSucc.castSucc)).choose,
        fun j => (sym_growth (P j.castSucc.castSucc)).choose_spec⟩
    choose k hk using fun j => (hC j).2
    refine ⟨∑ j, C j, Finset.univ.sup k, fun ξ j => ?_⟩
    have h1 : C j ≤ ∑ j, C j := Finset.single_le_sum (fun j _ => (hC j).1) (Finset.mem_univ j)
    have h2 : bw ξ ^ k j ≤ bw ξ ^ Finset.univ.sup k :=
      pow_le_pow_right₀ (one_le_bw ξ) (Finset.le_sup (Finset.mem_univ j))
    have h3 := bw_pos ξ
    have h4 : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => (hC j).1
    rw [hs, norm_one]
    calc _ ≤ C j * bw ξ ^ k j := hk j ξ
      _ ≤ (∑ j, C j) * bw ξ ^ Finset.univ.sup k := by have := (hC j).1; gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg (sym (P (Fin.last n).castSucc) ξ)])
  rw [gc22 (by rw [hP]; exact one_ne_zero), and_iff_left hT]
  simp [IsChar, hs]

/-- The operator `Δ²∂ₜ²u + u` in one space dimension, `∂ₓ⁴∂ₜ²u + u`. -/
def degenerate : Fin 3 → MvPolynomial (Fin 1) ℂ := ![1, 0, MvPolynomial.X 0 ^ 4]

/-- **The second condition is needed.**  For `∂ₓ⁴∂ₜ²u + u = 0` all characteristic roots are purely
imaginary, and the Cauchy problem is ill posed in every Sobolev space. -/
theorem gc22_degenerate : (∀ (ξ : EuclideanSpace ℝ (Fin 1)) (τ : ℂ), IsChar degenerate ξ τ → τ.re = 0) ∧
    ¬ WellPosed degenerate ∧ ∀ T > 0, ¬ WellPosedOn T degenerate := by
  have hs0 : ∀ ξ : EuclideanSpace ℝ (Fin 1), sym (degenerate 0) ξ = 1 := fun ξ => by
    show sym 1 ξ = 1; rw [sym, map_one]
  have hs1 : ∀ ξ : EuclideanSpace ℝ (Fin 1), sym (degenerate 1) ξ = 0 := fun ξ => by
    show sym 0 ξ = 0; rw [sym, map_zero]
  have hs2 : ∀ ξ : EuclideanSpace ℝ (Fin 1), sym (degenerate 2) ξ = ((ξ 0 ^ 4 : ℝ) : ℂ) := fun ξ => by
    show sym (MvPolynomial.X 0 ^ 4) ξ = _
    rw [sym, map_pow, MvPolynomial.eval_X, mul_pow, I_pow_four, one_mul]; push_cast; rfl
  have hP : degenerate (Fin.last 2) ≠ 0 := by
    show (MvPolynomial.X 0 ^ 4 : MvPolynomial (Fin 1) ℂ) ≠ 0
    exact pow_ne_zero _ (MvPolynomial.X_ne_zero 0)
  have hT : ¬ Tame degenerate := by
    rintro ⟨C, k, h⟩
    have h1 := h 0 0
    have h2 : sym (degenerate (Fin.last 2)) (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      have := hs2 0; simpa using this
    have h3 : sym (degenerate (Fin.last 1).castSucc) (0 : EuclideanSpace ℝ (Fin 1)) = 0 := hs1 0
    have h4 : sym (degenerate (0 : Fin 1).castSucc.castSucc) (0 : EuclideanSpace ℝ (Fin 1)) = 1 := hs0 0
    rw [h2, h3, h4] at h1
    norm_num at h1
  refine ⟨fun ξ τ hτ => ?_, fun h => hT ((gc22 hP).1 h).2, fun T hT0 h => hT ((gc22_on hP hT0).1 h).2⟩
  have h1 := hτ.2
  have h2 : ξ 0 ^ 4 ≠ 0 := fun h => hτ.1 (by
    have := hs2 ξ; rw [h, Complex.ofReal_zero] at this; exact this)
  rw [Fin.sum_univ_three, hs0, hs1, hs2] at h1
  simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, zero_mul, add_zero, Fin.val_two] at h1
  have h3 := congrArg Complex.re h1
  have h4 := congrArg Complex.im h1
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.one_re, Complex.zero_re, sq, Complex.mul_re] at h3
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.one_im, Complex.zero_im, sq, Complex.mul_im] at h4
  have h5 : τ.re * τ.im = 0 := by
    have : ξ 0 ^ 4 * (2 * (τ.re * τ.im)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2
    · linarith
  rcases mul_eq_zero.1 h5 with h | h
  · exact h
  · exfalso
    rw [h, mul_zero, sub_zero] at h3
    have : 0 ≤ ξ 0 ^ 4 * (τ.re * τ.re) := mul_nonneg (by positivity) (mul_self_nonneg _)
    linarith

end ReyesMath.GC22
