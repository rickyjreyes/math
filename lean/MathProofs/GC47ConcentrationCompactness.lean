import MathProofs.GC47Cutoff

/-!
# GC47: concentration compactness for bounded sequences in `H²(ℝ²)`

`gc47`: every sequence bounded in `H²(ℝ²)` has a subsequence whose masses converge to some `m` and
for which vanishing, compactness modulo translations, or dichotomy holds.

* *Vanishing:* for each `R` the mass in `B(y, R)` tends to `0` uniformly in `y`; then also `∫|u|⁴`
  and `∫|u|⁶` tend to `0`.
* *Compactness:* translates converge to some `U ∈ H²` strongly in `L²`, weakly in `H²`, and the
  masses are uniformly concentrated near the translation points.
* *Dichotomy:* for some `0 < a < m` the translates split, up to an error tending to `0` in `L²`, into
  `vₙ` supported in `B(0, rₙ)` and `zₙ` vanishing in `B(0, 2rₙ)` with `rₙ → ∞`, with masses tending to
  `a` and `m - a`, and without creating `∫|Δu|²` in the limit.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC47
open Sobolev SpectralConc Sobolev.H2

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- The mass in the ball `B(y, R)`. -/
def ballMass (U : H2 2) (y : R2) (R : ℝ) : ℝ := ∫ x in Metric.ball y R, ‖U.val x‖ ^ 2

theorem ballMass_translate (y : R2) (U : H2 2) (R : ℝ) :
    ballMass (translate y U) 0 R = ballMass U y R := by
  have h : ballMass (translate y U) 0 R = ∫ x in Metric.ball 0 R, ‖U.val (x + y)‖ ^ 2 := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [coeFn_transL2 y U.val] with x hx _
    show ‖(transL2 y U.val : R2 → ℂ) x‖ ^ 2 = _
    rw [hx]
  have hpre : (fun x : R2 => x + y) ⁻¹' Metric.ball y R = Metric.ball 0 R := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  rw [h, ← hpre]
  exact (mp_add_right y).setIntegral_preimage_emb (measurableEmbedding_addRight y)
    (fun x => ‖U.val x‖ ^ 2) _

/-! ### Vanishing -/

theorem ball_le_aux {f : R2 → ℝ} (h2 : Integrable fun x => f x ^ 2) (h4 : Integrable fun x => f x ^ 4)
    (y : R2) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in Metric.ball y R, f x ^ 2 ≤ ε * vol2 R + (∫ x, f x ^ 4) / ε := by
  have h1 : ∀ x, f x ^ 2 ≤ ε + f x ^ 4 / ε := fun x => by
    have h : ε + f x ^ 4 / ε = (ε * ε + f x ^ 4) / ε := by field_simp
    rw [h, le_div_iff₀ hε]
    nlinarith [sq_nonneg (f x ^ 2 - ε), sq_nonneg (f x ^ 2), sq_nonneg ε]
  have hfin : volume (Metric.ball y R) ≠ ⊤ := measure_ball_lt_top.ne
  have hi : IntegrableOn (fun _ : R2 => ε) (Metric.ball y R) := integrableOn_const hfin
  have hQ : Integrable fun x => f x ^ 4 / ε := h4.div_const ε
  have h3 : ∫ x in Metric.ball y R, (ε + f x ^ 4 / ε) =
      ε * vol2 R + ∫ x in Metric.ball y R, f x ^ 4 / ε := by
    rw [integral_add hi hQ.integrableOn, setIntegral_const, volume_real_ball, smul_eq_mul,
      mul_comm]
  have h5 : ∫ x in Metric.ball y R, f x ^ 4 / ε ≤ ∫ x, f x ^ 4 / ε :=
    setIntegral_le_integral hQ (Eventually.of_forall fun x => by
      show 0 ≤ f x ^ 4 / ε
      positivity)
  have h7 : ∫ x, f x ^ 4 / ε = (∫ x, f x ^ 4) / ε := integral_div _ _
  rw [h7] at h5
  have h6 : ∫ x in Metric.ball y R, f x ^ 2 ≤ ∫ x in Metric.ball y R, (ε + f x ^ 4 / ε) :=
    setIntegral_mono h2.integrableOn (hi.add hQ.integrableOn) h1
  exact h6.trans (by rw [h3]; exact add_le_add_left h5 _)

theorem ballMass_le (U : H2 2) (y : R2) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ballMass U y R ≤ ε * vol2 R + Q U / ε :=
  ball_le_aux (integrable_sq_val U) (integrable_Q U) y R hε

theorem vanishing {u : ℕ → H2 2} {B : ℝ} (hB : ∀ n, D (u n) + M (u n) ≤ B)
    (hQ : Tendsto (fun n => Q (u n)) atTop (𝓝 0)) :
    (∀ R, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y, ballMass (u n) y R ≤ ε) ∧
      Tendsto (fun n => S (u n)) atTop (𝓝 0) := by
  constructor
  · intro R ε hε
    have hv : 0 ≤ vol2 R := ENNReal.toReal_nonneg
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (2 * (vol2 R + 1)) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; positivity
    have h1 : δ * vol2 R ≤ ε / 2 := by
      rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    filter_upwards [hQ.eventually_lt_const (show 0 < δ * (ε / 2) by positivity)] with n hn y
    have h2 : Q (u n) / δ ≤ ε / 2 := by
      rw [div_le_iff₀ hδ0, mul_comm]; exact hn.le
    linarith [ballMass_le (u n) y R hδ0]
  · refine squeeze_zero (fun n => S_nonneg _) (fun n => ?_) (by simpa using hQ.const_mul (B / 4))
    refine (S_le (u n)).trans (mul_le_mul_of_nonneg_right ?_ (Q_nonneg _))
    linarith [sqrt_MD_le (hB n)]

/-! ### Profiles -/

theorem exists_translations' {q₀ B : ℝ} (hq : 0 < q₀) {u : ℕ → H2 2}
    (hB : ∀ n, D (u n) + M (u n) ≤ B) (hQ : ∀ n, q₀ ≤ Q (u n)) :
    ∃ r > 0, ∃ c₀ > 0, ∃ y : ℕ → R2, ∀ n,
      c₀ ≤ ‖inner ℂ (ballInd 0 r) (translate (y n) (u n)).val‖ := by
  have hCH := CH_nonneg
  have hMpos : ∀ n, 0 < M (u n) := fun n => by
    by_contra h
    have h0 : M (u n) = 0 := le_antisymm (not_lt.1 h) (M_nonneg _)
    have := Q_le_of_bound (hB n)
    rw [h0, mul_zero] at this
    linarith [hQ n]
  have hMB : ∀ n, M (u n) ≤ B := fun n => by linarith [hB n, D_nonneg (u n)]
  have hB0 : 0 < B := (hMpos 0).trans_le (hMB 0)
  obtain ⟨r, hr⟩ : ∃ r, r = q₀ / (9 * B * (CH * B + 1)) := ⟨_, rfl⟩
  have hrpos : 0 < r := by rw [hr]; positivity
  have hsmall : ∀ n, CH * r * (D (u n) + M (u n)) ≤ q₀ / (9 * M (u n)) := by
    intro n
    calc CH * r * (D (u n) + M (u n)) ≤ CH * r * B :=
          mul_le_mul_of_nonneg_left (hB n) (mul_nonneg hCH hrpos.le)
      _ ≤ (CH * B + 1) * r := by nlinarith
      _ = q₀ / (9 * B) := by rw [hr]; field_simp
      _ ≤ q₀ / (9 * M (u n)) :=
          div_le_div_of_nonneg_left hq.le (by linarith [hMpos n]) (by linarith [hMB n])
  choose y hy using fun n => exists_ball_avg (hMpos n) hq (hQ n) hrpos (hsmall n)
  have hv := vol2_pos hrpos
  have hs : 0 < Real.sqrt (q₀ / B) := Real.sqrt_pos.2 (by positivity)
  refine ⟨r, hrpos, vol2 r * (Real.sqrt (q₀ / B) / 3), by positivity, y, fun n => ?_⟩
  rw [inner_ballInd_translate]
  refine le_trans ?_ (hy n)
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num))
    hv.le
  exact div_le_div_of_nonneg_left hq.le (hMpos n) (hMB n)

theorem norm_bounds {U : H2 2} {B : ℝ} (hB : D U + M U ≤ B) :
    ‖U.val‖ ≤ Real.sqrt B ∧ ‖U.lap‖ ≤ Real.sqrt B ∧ ∀ i, ‖U.grad i‖ ≤ Real.sqrt B := by
  have h1 : ‖U.val‖ ^ 2 ≤ B := by have := D_nonneg U; rw [M] at hB; linarith
  have h2 : ‖U.lap‖ ^ 2 ≤ B := by have := M_nonneg U; rw [D] at hB; linarith
  refine ⟨Real.le_sqrt_of_sq_le h1, Real.le_sqrt_of_sq_le h2, fun i => Real.le_sqrt_of_sq_le ?_⟩
  have h3 : ‖U.grad i‖ ^ 2 ≤ K U :=
    Finset.single_le_sum (f := fun j => ‖U.grad j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h4 := K_le U
  rw [D, M] at hB
  nlinarith [sq_nonneg (‖U.val‖ - ‖U.lap‖), sq_nonneg ‖U.val‖, sq_nonneg ‖U.lap‖]

theorem exists_profile' {B r c₀ : ℝ} (hc₀ : 0 < c₀) {w : ℕ → H2 2}
    (hB : ∀ n, D (w n) + M (w n) ≤ B) (hball : ∀ n, c₀ ≤ ‖inner ℂ (ballInd 0 r) (w n).val‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : H2 2, 0 < M U ∧
      (∀ z, Tendsto (fun n => inner ℂ z (w (φ n)).val) atTop (𝓝 (inner ℂ z U.val))) ∧
      (∀ i z, Tendsto (fun n => inner ℂ z ((w (φ n)).grad i)) atTop (𝓝 (inner ℂ z (U.grad i)))) ∧
      (∀ z, Tendsto (fun n => inner ℂ z (w (φ n)).lap) atTop (𝓝 (inner ℂ z U.lap))) := by
  have hbd : ∀ n o, ‖comp3 (w n).val (w n).lap (w n).grad o‖ ≤ Real.sqrt B := by
    intro n o
    obtain ⟨h1, h2, h3⟩ := norm_bounds (hB n)
    rcases o with _ | _ | i
    · exact h1
    · exact h2
    · exact h3 i
  obtain ⟨φ, hφ, Y, hY⟩ := WeakCompact.exists_weak_subseq
    (fun n => comp3 (w n).val (w n).lap (w n).grad) hbd
  obtain ⟨U, hU0, hU1, hU2⟩ := exists_weak_limit (fun n => w (φ n)) (u := Y none)
    (l := Y (some none)) (g := fun i => Y (some (some i))) (fun z => hY none z)
    (fun i z => hY (some (some i)) z) (fun z => hY (some none) z)
  refine ⟨φ, hφ, U, ?_, fun z => ?_, fun i z => ?_, fun z => ?_⟩
  · have hlim : Tendsto (fun n => ‖inner ℂ (ballInd 0 r) (w (φ n)).val‖) atTop
        (𝓝 ‖inner ℂ (ballInd 0 r) U.val‖) := by
      rw [hU0]
      exact (hY none (ballInd 0 r)).norm
    have hge : c₀ ≤ ‖inner ℂ (ballInd 0 r) U.val‖ :=
      ge_of_tendsto' hlim fun n => hball (φ n)
    rcases (M_nonneg U).lt_or_eq with h | h
    · exact h
    · exfalso
      have : U.val = 0 := by
        rw [M, eq_comm, sq_eq_zero_iff, norm_eq_zero] at h
        exact h
      rw [this, inner_zero_right, norm_zero] at hge
      linarith
  · rw [hU0]; exact hY none z
  · rw [hU1]; exact hY (some (some i)) z
  · rw [hU2]; exact hY (some none) z

/-- Local compactness: weak convergence in `H²` gives strong convergence in `L²(B(0, R))`. -/
theorem local_compactness {V : ℕ → H2 2} {B : ℝ} (hB : ∀ n, D (V n) + M (V n) ≤ B)
    (hw : ∀ z, Tendsto (fun n => inner ℂ z (V n).val) atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun n => ballMass (V n) 0 R) atTop (𝓝 0) := by
  have h1 := ae_tendsto_zero_of_weak V hB hw
  have h2 : Tendsto (fun n => ∫ x in Metric.ball (0 : R2) R, ‖(V n).val x‖ ^ 2) atTop
      (𝓝 (∫ _x in Metric.ball (0 : R2) R, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B / 4) (fun n => ?_)
      (integrableOn_const measure_ball_lt_top.ne) (fun n => ?_) ?_
    · exact ((Lp.aestronglyMeasurable (V n).val).norm.pow 2).restrict
    · refine ae_restrict_of_ae ?_
      filter_upwards [ae_sup_bound_opt (V n)] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      linarith [sqrt_MD_le (hB n)]
    · refine ae_restrict_of_ae ?_
      filter_upwards [h1] with x hx
      simpa using hx.norm.pow 2
  rw [integral_zero] at h2
  exact h2

theorem ballMass_ge (W U : H2 2) (R : ℝ) :
    M W - 2 * (M U - ballMass U 0 R) - 2 * M (sub W U) ≤ ballMass W 0 R := by
  have h1 : ∀ V : H2 2, ballMass V 0 R + ∫ x in (Metric.ball (0 : R2) R)ᶜ, ‖V.val x‖ ^ 2 = M V :=
    fun V => by rw [M_eq_integral]; exact integral_add_compl measurableSet_ball (integrable_sq_val V)
  have hi := ((integrable_sq_val U).const_mul 2).add ((integrable_sq_val (sub W U)).const_mul 2)
  have h2 : ∫ x in (Metric.ball (0 : R2) R)ᶜ, ‖W.val x‖ ^ 2 ≤
      2 * (∫ x in (Metric.ball (0 : R2) R)ᶜ, ‖U.val x‖ ^ 2) + 2 * M (sub W U) := by
    calc _ ≤ ∫ x in (Metric.ball (0 : R2) R)ᶜ,
          (2 * ‖U.val x‖ ^ 2 + 2 * ‖(sub W U).val x‖ ^ 2) := by
          refine integral_mono_ae (integrable_sq_val W).integrableOn hi.integrableOn
            (ae_restrict_of_ae ?_)
          filter_upwards [sub_val_add_ae W U] with x hx
          have h3 := norm_add_le ((sub W U).val x) (U.val x)
          rw [hx] at h3
          have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
          show ‖W.val x‖ ^ 2 ≤ 2 * ‖U.val x‖ ^ 2 + 2 * ‖(sub W U).val x‖ ^ 2
          nlinarith [sq_nonneg (‖(sub W U).val x‖ - ‖U.val x‖)]
      _ = 2 * (∫ x in (Metric.ball (0 : R2) R)ᶜ, ‖U.val x‖ ^ 2) +
          2 * ∫ x in (Metric.ball (0 : R2) R)ᶜ, ‖(sub W U).val x‖ ^ 2 := by
          rw [integral_add ((integrable_sq_val U).const_mul 2).integrableOn
            ((integrable_sq_val (sub W U)).const_mul 2).integrableOn, integral_const_mul,
            integral_const_mul]
      _ ≤ _ := by
          have h5 : 0 ≤ ballMass (sub W U) 0 R :=
            setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
          linarith [h1 (sub W U)]
  linarith [h1 W, h1 U]

/-! ### Cutoffs on `L²` -/

theorem norm_chi_mul_sq_le (n : ℕ) (V : H2 2) {R : ℝ} (hR : 2 * ((n : ℝ) + 1) < R) :
    ‖(chi n).mul V.val‖ ^ 2 ≤ ballMass V 0 R := by
  rw [SpectralConc.norm_sq_L2, ballMass, ← integral_indicator measurableSet_ball]
  refine integral_mono_ae (integrable_norm_sq_L2 _)
    ((integrable_sq_val V).indicator measurableSet_ball) ?_
  filter_upwards [(chi n).coeFn_mul V.val] with x hx
  show ‖((chi n).mul V.val : R2 → ℂ) x‖ ^ 2 ≤ _
  rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (chi_nonneg n x), mul_pow]
  by_cases h : x ∈ Metric.ball (0 : R2) R
  · rw [indicator_of_mem h]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (chi_nonneg n x) (chi_le_one n x))
  · rw [indicator_of_notMem h, chi_eq_zero]
    · simp
    · rw [mem_ball_zero_iff, not_lt] at h; linarith

theorem tendsto_chi_mul (f : L2 2) : Tendsto (fun n => (chi n).mul f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hint : Integrable fun x => ‖f x‖ ^ 2 := integrable_norm_sq_L2 f
  have h1 : Tendsto (fun n => ∫ x, ‖((chi n).mul f - f : L2 2) x‖ ^ 2) atTop
      (𝓝 (∫ _x : R2, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2) (fun n => ?_) hint
      (fun n => ?_) ?_
    · exact (Lp.aestronglyMeasurable _).norm.pow 2
    · filter_upwards [(chi n).coeFn_mul f, Lp.coeFn_sub ((chi n).mul f) f] with x h1 h2
      rw [h2, Pi.sub_apply, h1, Real.norm_of_nonneg (sq_nonneg _)]
      have h3 : ((chi n).f x : ℂ) * f x - f x = (((chi n).f x - 1 : ℝ) : ℂ) * f x := by
        push_cast; ring
      rw [h3, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      have h4 := chi_nonneg n x
      have h5 := chi_le_one n x
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    · filter_upwards [ae_all_iff.2 fun n => (chi n).coeFn_mul f,
        ae_all_iff.2 fun n => Lp.coeFn_sub ((chi n).mul f) f] with x h1 h2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
      have : ‖x‖ ≤ n + 1 := (Nat.le_ceil _).trans (by exact_mod_cast hn.trans (Nat.le_succ n))
      rw [h2, Pi.sub_apply, h1, chi_eq_one this]
      simp
  rw [integral_zero] at h1
  have h2 := (h1.congr fun n => (SpectralConc.norm_sq_L2 _).symm).sqrt
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h2

/-- The two cutoffs `χ_j` and `1 - χ_{4j+3}` have disjoint supports. -/
theorem split_norm_sq_le {j k : ℕ} (hk : k = 4 * j + 3) (f : L2 2) :
    ‖(chi j).mul f‖ ^ 2 + ‖f - (chi k).mul f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  subst hk
  rw [SpectralConc.norm_sq_L2, SpectralConc.norm_sq_L2, SpectralConc.norm_sq_L2,
    ← integral_add (integrable_norm_sq_L2 _) (integrable_norm_sq_L2 _)]
  refine integral_mono_ae ((integrable_norm_sq_L2 _).add (integrable_norm_sq_L2 _))
    (integrable_norm_sq_L2 _) ?_
  filter_upwards [(chi j).coeFn_mul f, (chi (4 * j + 3)).coeFn_mul f,
    Lp.coeFn_sub f ((chi (4 * j + 3)).mul f)] with x h1 h2 h3
  show ‖((chi j).mul f : R2 → ℂ) x‖ ^ 2 + ‖(f - (chi (4 * j + 3)).mul f : L2 2) x‖ ^ 2 ≤ ‖f x‖ ^ 2
  rw [h3, Pi.sub_apply, h1, h2]
  have h4 := chi_nonneg j x
  have h5 := chi_le_one j x
  rcases le_total (2 * ((j : ℝ) + 1)) ‖x‖ with h | h
  · rw [chi_eq_zero h]
    have h6 := chi_nonneg (4 * j + 3) x
    have h7 := chi_le_one (4 * j + 3) x
    have h8 : f x - ((chi (4 * j + 3)).f x : ℂ) * f x =
        ((1 - (chi (4 * j + 3)).f x : ℝ) : ℂ) * f x := by push_cast; ring
    have h10 : ‖((0 : ℝ) : ℂ) * f x‖ ^ 2 = 0 := by simp
    rw [h10, h8, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    have := mul_le_of_le_one_left (sq_nonneg ‖f x‖)
      (show (1 - (chi (4 * j + 3)).f x) ^ 2 ≤ 1 by nlinarith)
    linarith
  · have h9 : ‖x‖ ≤ ((4 * j + 3 : ℕ) : ℝ) + 1 := by
      push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    rw [chi_eq_one h9, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [Complex.ofReal_one, one_mul, sub_self, norm_zero]
    have := mul_le_of_le_one_left (sq_nonneg ‖f x‖) (show (chi j).f x ^ 2 ≤ 1 by nlinarith)
    linarith

/-! ### Dichotomy -/

/-- The dichotomy alternative for a sequence `w` of mass tending to `m`. -/
def Dichotomy (w : ℕ → H2 2) (m : ℝ) : Prop :=
  ∃ a, 0 < a ∧ a < m ∧ ∃ (v z : ℕ → H2 2) (r : ℕ → ℝ), Tendsto r atTop atTop ∧
    (∀ n, ∀ᵐ x ∂(volume : Measure R2), r n ≤ ‖x‖ → (v n).val x = 0) ∧
    (∀ n, ∀ᵐ x ∂(volume : Measure R2), ‖x‖ ≤ 2 * r n → (z n).val x = 0) ∧
    Tendsto (fun n => ‖(w n).val - (v n).val - (z n).val‖) atTop (𝓝 0) ∧
    Tendsto (fun n => M (v n)) atTop (𝓝 a) ∧ Tendsto (fun n => M (z n)) atTop (𝓝 (m - a)) ∧
    ∀ ε > 0, ∀ᶠ n in atTop, D (v n) + D (z n) ≤ D (w n) + ε

theorem D_sub (W U : H2 2) : D (sub W U) = ‖W.lap - U.lap‖ ^ 2 := rfl

theorem sq_le_of_near {E : Type*} [NormedAddCommGroup E] {a b : E} {s δ : ℝ} (hs : 0 ≤ s)
    (hδ : 0 ≤ δ) (h1 : ‖a - b‖ ≤ δ) (h2 : ‖b‖ ≤ s) : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 + (2 * s * δ + δ ^ 2) := by
  have h3 : ‖a‖ ≤ ‖b‖ + δ := by
    have := norm_add_le b (a - b)
    rw [add_sub_cancel] at this; linarith
  have h4 : ‖a‖ ^ 2 ≤ (‖b‖ + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith

theorem sum_sq_le_of_near {E : Type*} [NormedAddCommGroup E] {a a' b b' f : E} {s δ : ℝ}
    (hδ : 0 ≤ δ) (h1 : ‖a - b‖ ≤ δ) (h1' : ‖a' - b'‖ ≤ δ) (hf : ‖f‖ ≤ s)
    (h : ‖b‖ ^ 2 + ‖b'‖ ^ 2 ≤ ‖f‖ ^ 2) :
    ‖a‖ ^ 2 + ‖a'‖ ^ 2 ≤ ‖f‖ ^ 2 + 2 * (2 * s * δ + δ ^ 2) := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hf
  have hb : ‖b‖ ≤ s := ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by linarith [sq_nonneg ‖b'‖])).trans hf
  have hb' : ‖b'‖ ≤ s := ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by linarith [sq_nonneg ‖b‖])).trans hf
  linarith [sq_le_of_near hs hδ h1 hb, sq_le_of_near hs hδ h1' hb']

theorem lap_split {W : H2 2} {B δ : ℝ} {j k : ℕ} (hk : k = 4 * j + 3) (hB : D W + M W ≤ B)
    (hδ : 0 ≤ δ) (h1 : ‖((chi j).mulH W).lap - (chi j).mul W.lap‖ ≤ δ)
    (h2 : ‖((chi k).mulH W).lap - (chi k).mul W.lap‖ ≤ δ) :
    D ((chi j).mulH W) + D (sub W ((chi k).mulH W)) ≤
      D W + 2 * (2 * Real.sqrt B * δ + δ ^ 2) := by
  have h2' : ‖(W.lap - ((chi k).mulH W).lap) - (W.lap - (chi k).mul W.lap)‖ ≤ δ := by
    rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact h2
  exact sum_sq_le_of_near hδ h1 h2' (norm_bounds hB).2.1 (split_norm_sq_le hk W.lap)

theorem dichotomy {w : ℕ → H2 2} {U : H2 2} {B m : ℝ} (hB : ∀ n, D (w n) + M (w n) ≤ B)
    (hm : Tendsto (fun n => M (w n)) atTop (𝓝 m))
    (hw : ∀ z, Tendsto (fun n => inner ℂ z (w n).val) atTop (𝓝 (inner ℂ z U.val)))
    (hU : 0 < M U) (hUm : M U < m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Dichotomy (fun n => w (φ n)) m := by
  have hV : ∀ n, D (sub (w n) U) + M (sub (w n) U) ≤ 2 * B + 2 * (D U + M U) := fun n =>
    (DM_sub_le (w n) U).trans (by linarith [hB n])
  have hV0 : ∀ z, Tendsto (fun n => inner ℂ z (sub (w n) U).val) atTop (𝓝 0) := by
    intro z
    have := (hw z).sub_const (inner ℂ z U.val)
    rw [sub_self] at this
    refine this.congr fun n => ?_
    simp only [sub, inner_sub_right]
  obtain ⟨φ, hφ, hφ2⟩ := extraction_forall_of_eventually
    (P := fun j n => ballMass (sub (w n) U) 0 (8 * (j : ℝ) + 9) < 1 / ((j : ℝ) + 1)) fun j =>
      (local_compactness hV hV0 _).eventually_lt_const (by positivity)
  have h1n : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- both cutoffs of `w - U` tend to zero
  have hc : ∀ k : ℕ → ℕ, (∀ j, k j ≤ 4 * j + 3) →
      Tendsto (fun j => (chi (k j)).mul (sub (w (φ j)) U).val) atTop (𝓝 0) := by
    intro k hk
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun j => ‖(chi (k j)).mul (sub (w (φ j)) U).val‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun j => ?_) h1n
      refine (norm_chi_mul_sq_le (k j) _ ?_).trans (hφ2 j).le
      have : (k j : ℝ) ≤ 4 * j + 3 := by exact_mod_cast hk j
      linarith
    have h3 := h2.sqrt
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h3
  have hcU : ∀ k : ℕ → ℕ, (∀ j, k j ≤ 4 * j + 3) → (∀ j, j ≤ k j) →
      Tendsto (fun j => (chi (k j)).mul (w (φ j)).val) atTop (𝓝 U.val) := by
    intro k hk hk'
    have h2 := (tendsto_chi_mul U.val).comp
      (tendsto_atTop_mono hk' tendsto_id : Tendsto k atTop atTop)
    have h3 := (hc k hk).add h2
    rw [zero_add] at h3
    refine h3.congr fun j => ?_
    show (chi (k j)).mul ((w (φ j)).val - U.val) + (chi (k j)).mul U.val = _
    rw [← map_add, sub_add_cancel]
  have hv := hcU (fun j => j) (fun j => (by omega : j ≤ 4 * j + 3)) fun j => le_rfl
  have hv' := hcU (fun j => 4 * j + 3) (fun j => le_rfl) fun j => (by omega : j ≤ 4 * j + 3)
  have hsplit := (tendsto_M_split w U hw).comp hφ.tendsto_atTop
  have hVm : Tendsto (fun j => M (sub (w (φ j)) U)) atTop (𝓝 (m - M U)) := by
    have h2 := ((hm.comp hφ.tendsto_atTop).sub_const (M U)).sub hsplit
    rw [sub_zero] at h2
    refine h2.congr fun j => ?_
    simp only [Function.comp_apply]; ring
  obtain ⟨C, hC0, hC⟩ := exists_cut (d := 2)
  refine ⟨φ, hφ, M U, hU, hUm, fun j => (chi j).mulH (w (φ j)),
    fun j => sub (w (φ j)) ((chi (4 * j + 3)).mulH (w (φ j))), fun j => 2 * ((j : ℝ) + 1),
    ?_, fun j => ?_, fun j => ?_, ?_, ?_, ?_, ?_⟩
  · exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos
  · filter_upwards [(chi j).coeFn_mul (w (φ j)).val] with x hx h
    show ((chi j).mul (w (φ j)).val : R2 → ℂ) x = 0
    rw [hx, chi_eq_zero h]; simp
  · filter_upwards [(chi (4 * j + 3)).coeFn_mul (w (φ j)).val,
      Lp.coeFn_sub (w (φ j)).val ((chi (4 * j + 3)).mul (w (φ j)).val)] with x hx h2 h
    show ((w (φ j)).val - (chi (4 * j + 3)).mul (w (φ j)).val : L2 2) x = 0
    have h9 : ‖x‖ ≤ ((4 * j + 3 : ℕ) : ℝ) + 1 := by push_cast; linarith
    rw [h2, Pi.sub_apply, hx, chi_eq_one h9]; simp
  · have h2 := (hv'.sub hv).norm
    rw [sub_self, norm_zero] at h2
    refine h2.congr fun j => ?_
    show _ = ‖(w (φ j)).val - (chi j).mul (w (φ j)).val -
      ((w (φ j)).val - (chi (4 * j + 3)).mul (w (φ j)).val)‖
    congr 1; abel
  · exact hv.norm.pow 2
  · -- `z = (w - U) - (χ' w - U)`
    have h2 : Tendsto (fun j => ‖(sub (w (φ j)) ((chi (4 * j + 3)).mulH (w (φ j)))).val‖ -
        ‖(sub (w (φ j)) U).val‖) atTop (𝓝 0) := by
      have h3 := (hv'.sub_const U.val).norm
      rw [sub_self, norm_zero] at h3
      refine squeeze_zero_norm (fun j => ?_) h3
      rw [Real.norm_eq_abs]
      refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
      show ‖(w (φ j)).val - (chi (4 * j + 3)).mul (w (φ j)).val - ((w (φ j)).val - U.val)‖ = _
      rw [← norm_neg]
      congr 1; abel
    have h4 : Tendsto (fun j => ‖(sub (w (φ j)) U).val‖) atTop (𝓝 (Real.sqrt (m - M U))) := by
      refine hVm.sqrt.congr fun j => ?_
      rw [M, Real.sqrt_sq (norm_nonneg _)]
    have h5 := (h2.add h4).pow 2
    rw [zero_add, Real.sq_sqrt (by linarith)] at h5
    refine h5.congr fun j => ?_
    rw [sub_add_cancel, M]
  · obtain ⟨N, hN⟩ : ∃ N, N = C * (Real.sqrt B + 2 * Real.sqrt B) := ⟨_, rfl⟩
    have hsB := Real.sqrt_nonneg B
    have hN0 : 0 ≤ N := by rw [hN]; positivity
    have hNw : ∀ j, ‖(w (φ j)).val‖ + ∑ i, ‖(w (φ j)).grad i‖ ≤ Real.sqrt B + 2 * Real.sqrt B := by
      intro j
      obtain ⟨h1, _, h3⟩ := norm_bounds (hB (φ j))
      rw [Fin.sum_univ_two]; linarith [h3 0, h3 1]
    have herr : ∀ k j : ℕ, j ≤ k →
        ‖((chi k).mulH (w (φ j))).lap - (chi k).mul (w (φ j)).lap‖ ≤ N * (1 / ((j : ℝ) + 1)) := by
      intro k j hjk
      refine (hC k (w (φ j))).trans ?_
      have h1 : C / ((k : ℝ) + 1) ≤ C / (j + 1) :=
        div_le_div_of_nonneg_left hC0 (by positivity) (by gcongr)
      calc _ ≤ C / (j + 1) * (Real.sqrt B + 2 * Real.sqrt B) :=
            mul_le_mul h1 (hNw j) (by positivity) (by positivity)
        _ = N * (1 / ((j : ℝ) + 1)) := by rw [hN]; ring
    have hlim : Tendsto (fun j : ℕ => 2 * (2 * Real.sqrt B * (N * (1 / ((j : ℝ) + 1))) +
        (N * (1 / ((j : ℝ) + 1))) ^ 2)) atTop (𝓝 0) := by
      have h1 := h1n.const_mul N
      have := ((h1.const_mul (2 * Real.sqrt B)).add (h1.pow 2)).const_mul 2
      simpa using this
    intro ε hε
    filter_upwards [hlim.eventually_lt_const hε] with j hj
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = N * (1 / ((j : ℝ) + 1)) := ⟨_, rfl⟩
    have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
    rw [← hδ] at hj
    have h1 := herr j j le_rfl
    have h2 := herr (4 * j + 3) j (by omega)
    rw [← hδ] at h1 h2
    exact (lap_split rfl (hB (φ j)) hδ0 h1 h2).trans (by linarith)

/-! ### The theorem -/

/-- **GC47: concentration compactness in `H²(ℝ²)`.** -/
theorem gc47 {u : ℕ → H2 2} {B : ℝ} (hB : ∀ n, D (u n) + M (u n) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m, Tendsto (fun n => M (u (φ n))) atTop (𝓝 m) ∧
      -- vanishing
      (((∀ R, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y, ballMass (u (φ n)) y R ≤ ε) ∧
          Tendsto (fun n => Q (u (φ n))) atTop (𝓝 0) ∧
          Tendsto (fun n => S (u (φ n))) atTop (𝓝 0)) ∨
      -- compactness modulo translations
        (∃ (y : ℕ → R2) (U : H2 2), 0 < m ∧ M U = m ∧
          Tendsto (fun n => (translate (y n) (u (φ n))).val) atTop (𝓝 U.val) ∧
          (∀ i f, Tendsto (fun n => inner ℂ f ((translate (y n) (u (φ n))).grad i)) atTop
            (𝓝 (inner ℂ f (U.grad i)))) ∧
          (∀ f, Tendsto (fun n => inner ℂ f (translate (y n) (u (φ n))).lap) atTop
            (𝓝 (inner ℂ f U.lap))) ∧
          ∀ ε > 0, ∃ R, ∀ᶠ n in atTop, m - ε ≤ ballMass (u (φ n)) (y n) R) ∨
      -- dichotomy
        ∃ y : ℕ → R2, Dichotomy (fun n => translate (y n) (u (φ n))) m) := by
  have hMB : ∀ n, M (u n) ∈ Icc 0 B := fun n =>
    ⟨M_nonneg _, by linarith [hB n, D_nonneg (u n)]⟩
  by_cases hQ : Tendsto (fun n => Q (u n)) atTop (𝓝 0)
  · obtain ⟨m, _, φ, hφ, hm⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc 0 B) hMB
    have hQ' := hQ.comp hφ.tendsto_atTop
    obtain ⟨h1, h2⟩ := vanishing (fun n => hB (φ n)) hQ'
    exact ⟨φ, hφ, m, hm, Or.inl ⟨h1, hQ', h2⟩⟩
  -- a subsequence with `Q ≥ q₀`
  obtain ⟨q₀, hq₀, hfreq⟩ : ∃ q₀ > 0, ∃ᶠ n in atTop, q₀ ≤ Q (u n) := by
    by_contra hcon
    push_neg at hcon
    refine hQ (tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (Q_nonneg _),
      fun a ha => ?_⟩)
    have := hcon a ha
    rw [not_frequently] at this
    filter_upwards [this] with n hn using not_le.1 hn
  obtain ⟨φ₁, hφ₁, hq⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨m, _, φ₂, hφ₂, hm⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc 0 B)
    fun n => hMB (φ₁ n)
  obtain ⟨r, _, c₀, hc₀, y, hy⟩ := exists_translations' hq₀ (fun n => hB (φ₁ (φ₂ n)))
    fun n => hq (φ₂ n)
  have hBt : ∀ n, D (translate (y n) (u (φ₁ (φ₂ n)))) + M (translate (y n) (u (φ₁ (φ₂ n)))) ≤ B :=
    fun n => by rw [D_translate, M_translate]; exact hB _
  obtain ⟨φ₃, hφ₃, U, hU, h0, h1, h2⟩ := exists_profile' hc₀ hBt hy
  have hm3 := hm.comp hφ₃.tendsto_atTop
  have hmw : Tendsto (fun n => M (translate (y (φ₃ n)) (u (φ₁ (φ₂ (φ₃ n)))))) atTop (𝓝 m) :=
    hm3.congr fun n => by rw [M_translate]; rfl
  have hsplit := tendsto_M_split _ U h0
  have hVm : Tendsto (fun n => M (sub (translate (y (φ₃ n)) (u (φ₁ (φ₂ (φ₃ n))))) U)) atTop
      (𝓝 (m - M U)) := by
    have h2 := (hmw.sub_const (M U)).sub hsplit
    rw [sub_zero] at h2
    exact h2.congr fun n => by ring
  have hUm : M U ≤ m := by
    have := ge_of_tendsto' hVm fun n => M_nonneg _
    linarith
  rcases hUm.lt_or_eq with hlt | heq
  · obtain ⟨φ₄, hφ₄, hd⟩ := dichotomy (fun n => hBt (φ₃ n)) hmw h0 hU hlt
    exact ⟨fun n => φ₁ (φ₂ (φ₃ (φ₄ n))), hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄)), m,
      hm3.comp hφ₄.tendsto_atTop, Or.inr (Or.inr ⟨fun n => y (φ₃ (φ₄ n)), hd⟩)⟩
  · have hstrong : Tendsto (fun n => (translate (y (φ₃ n)) (u (φ₁ (φ₂ (φ₃ n))))).val) atTop
        (𝓝 U.val) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      rw [heq, sub_self] at hVm
      have h3 := hVm.sqrt
      rw [Real.sqrt_zero] at h3
      refine h3.congr fun n => ?_
      rw [M, Real.sqrt_sq (norm_nonneg _)]
      rfl
    refine ⟨fun n => φ₁ (φ₂ (φ₃ n)), hφ₁.comp (hφ₂.comp hφ₃), m, hm3, Or.inr (Or.inl
      ⟨fun n => y (φ₃ n), U, heq ▸ hU, heq, hstrong, h1, h2, fun ε hε => ?_⟩)⟩
    -- uniform concentration
    have h3 : Tendsto (fun R : ℕ => ballMass U 0 R) atTop (𝓝 m) := by
      have h4 := (integrable_sq_val U).integrableOn (s := univ)
      have h5 := tendsto_setIntegral_of_monotone (μ := (volume : Measure R2))
        (s := fun R : ℕ => Metric.ball (0 : R2) R) (f := fun x => ‖U.val x‖ ^ 2)
        (fun _ => measurableSet_ball)
        (fun a b hab => Metric.ball_subset_ball (by exact_mod_cast hab))
        (integrable_sq_val U).integrableOn
      rw [Metric.iUnion_ball_nat, setIntegral_univ, ← M_eq_integral, heq] at h5
      exact h5
    obtain ⟨R, hR⟩ := (h3.eventually_const_lt (show m - ε / 4 < m by linarith)).exists
    rw [heq, sub_self] at hVm
    refine ⟨R, ?_⟩
    filter_upwards [hVm.eventually_lt_const (show (0 : ℝ) < ε / 8 by linarith),
      hmw.eventually_const_lt (show m - ε / 4 < m by linarith)] with n h4 h5
    rw [← ballMass_translate]
    have h6 := ballMass_ge (translate (y (φ₃ n)) (u (φ₁ (φ₂ (φ₃ n))))) U R
    rw [heq] at h6
    linarith

end ReyesMath.GC47
