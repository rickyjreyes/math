import MathProofs.GC134Confine

/-!
# GC134 and GC90 in the notation of the registry

For the model energy `E(u) = ∫ |(Δ + k²)u|² - ½|u|⁴ + ⅓|u|⁶` (the registry uses `k = 1`) put

* `r90 U = inf {r > 0 : ∃ a, ∫_{B_r(a)} |U|² ≥ (9/10) M(U)}`,
* `Amp k m = sup ‖U‖_∞`, `RadInf k m = inf r90 U`, `RadSup k m = sup r90 U` over all minimizers `U` of mass `m`.

`growth` collects the bounds for large mass and `radii_finite` those valid at every mass.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
noncomputable section
namespace ReyesMath.GC134
open Sobolev Sobolev.H2 StrictBinding GC47 GC18 GC37

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- The radii `r > 0` for which some open disc of radius `r` contains nine tenths of the mass. -/
def radii (U : H2 2) : Set ℝ := {r | 0 < r ∧ ∃ a : R2, 9 / 10 * M U ≤ ∫ x in Metric.ball a r, ‖U.val x‖ ^ 2}

/-- `r_{9/10}(U)`. -/
def r90 (U : H2 2) : ℝ := sInf (radii U)

/-- `A(m)`. -/
def Amp (k m : ℝ) : ℝ := sSup {t | ∃ U : H2 2, IsMinimizer 1 1 k U ∧ M U = m ∧ supNorm U = t}

/-- The values of `r_{9/10}` on the set of minimizers of mass `m`. -/
def radSet (k m : ℝ) : Set ℝ := {t | ∃ U : H2 2, IsMinimizer 1 1 k U ∧ M U = m ∧ r90 U = t}

/-- `R(m)`. -/
def RadInf (k m : ℝ) : ℝ := sInf (radSet k m)

/-- The largest `r_{9/10}` of a minimizer of mass `m`. -/
def RadSup (k m : ℝ) : ℝ := sSup (radSet k m)

theorem radSet_nonempty (k : ℝ) {m : ℝ} (hm : 0 < m) : (radSet k m).Nonempty := by
  obtain ⟨U, hU, hUm⟩ := exists_minimizer k hm
  exact ⟨_, U, hU, hUm, rfl⟩

theorem r90_le {U : H2 2} {a : R2} {r : ℝ} (hr : 0 < r) (h : 9 / 10 * M U ≤ ∫ x in Metric.closedBall a r, ‖U.val x‖ ^ 2) :
    r90 U ≤ 2 * r := by
  refine csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨by linarith, a, h.trans ?_⟩
  exact setIntegral_mono_set (int_sq U.val).integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
    (Metric.closedBall_subset_ball (by linarith)).eventuallyLE

/-- Every function has some disc with nine tenths of its mass. -/
theorem radii_nonempty {U : H2 2} (hU : 0 < M U) : (radii U).Nonempty := by
  have h := tendsto_tail U.val
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (by linarith : 0 < M U / 10))).exists
  refine ⟨n + 1, by positivity, 0, ?_⟩
  have h1 : (∫ x in Metric.ball (0 : R2) (n + 1), ‖U.val x‖ ^ 2) + ∫ x in (Metric.ball (0 : R2) (n + 1))ᶜ, ‖U.val x‖ ^ 2 = M U := by
    rw [integral_add_compl Metric.isOpen_ball.measurableSet (int_sq U.val), M, normSq_eq_integral]
  have h2 : (Metric.ball (0 : R2) (n + 1))ᶜ = {x | (n : ℝ) + 1 ≤ ‖x‖} := by
    ext x; simp [Metric.mem_ball, dist_zero_right]
  rw [h2] at h1
  unfold SI at hn
  linarith

theorem ball_to_closed {U : H2 2} {a : R2} {r : ℝ} (h : 9 / 10 * M U ≤ ∫ x in Metric.ball a r, ‖U.val x‖ ^ 2) :
    9 / 10 * M U ≤ ∫ x in Metric.closedBall a r, ‖U.val x‖ ^ 2 :=
  h.trans (setIntegral_mono_set (int_sq U.val).integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
    Metric.ball_subset_closedBall.eventuallyLE)

/-- **An explicit lower bound at every mass.** -/
theorem r90_lower (k : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ U : H2 2, IsMinimizer 1 1 k U → c * √(M U) ≤ r90 U := by
  obtain ⟨C, hC, h⟩ := sup_bound k
  refine ⟨√(9 / (10 * C * Real.pi)), Real.sqrt_pos.2 (by positivity), fun U hU => ?_⟩
  refine le_csInf (radii_nonempty hU.1) fun r ⟨hr, a, ha⟩ => ?_
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_iff.2 ⟨hr.le, ?_⟩
  have h1 : ∫ x in Metric.closedBall a r, ‖U.val x‖ ^ 2 ≤ C * (r ^ 2 * Real.pi) := by
    have h2 : ∫ x in Metric.closedBall a r, ‖U.val x‖ ^ 2 ≤ ∫ _ in Metric.closedBall a r, C :=
      setIntegral_mono_ae (int_sq U.val).integrableOn (integrableOn_const measure_closedBall_lt_top.ne) (h U hU)
    refine h2.trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, EuclideanSpace.volume_closedBall_fin_two]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
    congr 2
    exact ENNReal.toReal_ofReal Real.pi_pos.le
  have h3 := (ball_to_closed ha).trans h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem tendsto_BI (R : ℝ) {v : ℕ → L2 2} {w : L2 2} (h : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => BI R (v n)) atTop (𝓝 (BI R w)) := by
  have hL2 : Tendsto (fun n => ∫ x, ‖v n x - w x‖ ^ 2) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => ‖v n - w‖ ^ 2) atTop (𝓝 0) := by simpa using (h.sub_const w).norm.pow 2
    refine h3.congr fun n => ?_
    rw [normSq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (v n) w] with x hx
    rw [hx, Pi.sub_apply]
  have hd := tendsto_sq_diff (fun n => Lp.memLp (v n)) (Lp.memLp w) hL2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hd
  rw [BI, BI, ← integral_sub (int_sq _).integrableOn (int_sq _).integrableOn]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact setIntegral_le_integral ((int_sq (v n)).sub (int_sq w)).norm (Eventually.of_forall fun _ => norm_nonneg _)

/-- **Finiteness at every mass.** The radii of the minimizers of one mass are bounded. -/
theorem r90_bddAbove (k : ℝ) {m : ℝ} (hm : 0 < m) : BddAbove (radSet k m) := by
  by_contra hcon
  rw [not_bddAbove_iff] at hcon
  choose t ht1 ht2 using fun n : ℕ => hcon n
  choose u hu1 hu2 hu3 using ht1
  have hE : ∀ n, energy 1 1 k (u n) = Imin 1 1 k m := fun n => by rw [(hu1 n).2, hu2]
  obtain ⟨φ, hφ, y, U, hUm, -, hlim⟩ := GC16AllMass.compactness_all (β := 1) (γ := 1) one_pos one_pos k hm (u := u) hu2
    (by simp_rw [hE]; exact tendsto_const_nhds)
  have hv : Tendsto (fun n => transL2 (y n) (u (φ n)).val) atTop (𝓝 U.val) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => GC06Classification.norm_val_sub_le_distH2 (translate (y n) (u (φ n))) U) hlim
  obtain ⟨r, hr, ha⟩ : ∃ r : ℝ, 0 < r ∧ 19 / 20 * m ≤ BI r U.val := by
    obtain ⟨n, hn⟩ := ((tendsto_tail U.val).eventually (gt_mem_nhds (by linarith : 0 < m / 20))).exists
    refine ⟨n + 1, by positivity, ?_⟩
    have h1 : BI (n + 1) U.val + SI (Metric.closedBall (0 : R2) (n + 1))ᶜ U.val = M U := by
      rw [M, normSq_eq_integral]; exact integral_add_compl Metric.isClosed_closedBall.measurableSet (int_sq U.val)
    have h2 : SI (Metric.closedBall (0 : R2) (n + 1))ᶜ U.val ≤ SI {x | (n : ℝ) + 1 ≤ ‖x‖} U.val := SI_mono (fun x hx => by
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le) _
    linarith
  obtain ⟨n, hn1, hn2⟩ := (((tendsto_BI r hv).eventually (lt_mem_nhds (by linarith : 9 / 10 * m < BI r U.val))).and
    (eventually_ge_atTop ⌈2 * r⌉₊)).exists
  have h3 : 9 / 10 * M (u (φ n)) ≤ ∫ x in Metric.closedBall (y n) r, ‖(u (φ n)).val x‖ ^ 2 := by
    rw [hu2, ← BI_translate]; exact hn1.le
  have h4 := r90_le hr h3
  rw [hu3] at h4
  have h5 := ht2 (φ n)
  have h6 : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
  have h7 : 2 * r ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn2)
  linarith

/-- **GC90.** At every mass `m > 0` minimizers exist and `c √m ≤ inf r_{9/10} ≤ sup r_{9/10} < ∞` over all of them. -/
theorem radii_finite (k : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ m, 0 < m → (radSet k m).Nonempty ∧ BddAbove (radSet k m) ∧
    c * √m ≤ RadInf k m ∧ RadInf k m ≤ RadSup k m := by
  obtain ⟨c, hc, h⟩ := r90_lower k
  refine ⟨c, hc, fun m hm => ?_⟩
  have h0 := radSet_nonempty k hm
  have h1 : ∀ t ∈ radSet k m, c * √m ≤ t := by rintro t ⟨U, hU, rfl, rfl⟩; exact h U hU
  exact ⟨h0, r90_bddAbove k hm, le_csInf h0 h1, csInf_le_csSup ⟨_, h1⟩ (r90_bddAbove k hm) h0⟩

/-- **GC134, growth for large mass.** Minimizers exist at every mass. Their largest amplitude stays between
`√(3/4) - o(1)` and a constant, every `r_{9/10}` is at least of order `√m`, and every interval `[m/Λ, m]` contains a mass at
which the radii of **all** minimizers are at most of order `√m`. -/
theorem growth (k : ℝ) : ∃ c C Λ m₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ Λ ∧ ∀ m, m₀ ≤ m →
    (∃ U : H2 2, IsMinimizer 1 1 k U ∧ M U = m) ∧
    3 / 4 - C * m ^ (-(1 / 4) : ℝ) ≤ Amp k m ^ 2 ∧ Amp k m ^ 2 ≤ C ∧
    c * √m ≤ RadInf k m ∧ ∃ m', m / Λ ≤ m' ∧ m' ≤ m ∧ RadSup k m' ≤ C * √m' := by
  obtain ⟨C₁, hC₁, h1⟩ := amplitude k
  obtain ⟨c, hc, h2⟩ := radii_finite k
  obtain ⟨Λ, C₂, m₀, hΛ, hC₂, h3⟩ := confinement k
  refine ⟨c, C₁ + 2 * C₂, Λ, 12 + Λ * |m₀| + |m₀|, hc, by positivity, hΛ, fun m hm => ?_⟩
  have hm0 := abs_nonneg m₀
  have hΛm : 0 ≤ Λ * |m₀| := by positivity
  have hm12 : 12 ≤ m := by linarith
  have hmpos : 0 < m := by linarith
  have hex := exists_minimizer k hmpos
  obtain ⟨S, hS⟩ : ∃ S, S = {t | ∃ U : H2 2, IsMinimizer 1 1 k U ∧ M U = m ∧ supNorm U = t} := ⟨_, rfl⟩
  have hSup : ∀ t ∈ S, 0 ≤ t ∧ 3 / 4 - C₁ * m ^ (-(1 / 4) : ℝ) ≤ t ^ 2 ∧ t ^ 2 ≤ C₁ := by
    rw [hS]; rintro t ⟨U, hU, rfl, rfl⟩
    exact ⟨ENNReal.toReal_nonneg, h1 U hU hm12⟩
  have hne : S.Nonempty := by obtain ⟨U, hU, hUm⟩ := hex; rw [hS]; exact ⟨_, U, hU, hUm, rfl⟩
  have hbd : ∀ t ∈ S, t ≤ √C₁ := fun t ht => Real.le_sqrt_of_sq_le (hSup t ht).2.2
  have hA1 : Amp k m ≤ √C₁ := by rw [Amp, ← hS]; exact csSup_le hne hbd
  obtain ⟨t, ht⟩ := hne
  have hA2 : t ≤ Amp k m := by rw [Amp, ← hS]; exact le_csSup ⟨_, hbd⟩ ht
  have ht0 := (hSup t ht).1
  have hpow : 0 ≤ m ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hmpos.le _
  refine ⟨hex, ?_, ?_, (h2 m hmpos).2.2.1, ?_⟩
  · have h4 := pow_le_pow_left₀ ht0 hA2 2
    have h5 := (hSup t ht).2.1
    have h6 : 0 ≤ 2 * C₂ * m ^ (-(1 / 4) : ℝ) := by positivity
    linarith
  · have h4 := pow_le_pow_left₀ (ht0.trans hA2) hA1 2
    rw [Real.sq_sqrt hC₁.le] at h4
    linarith
  · obtain ⟨m', a1, a2, a3⟩ := h3 m (by linarith [le_abs_self m₀])
    have hm' : 0 < m' := lt_of_lt_of_le (by positivity) a1
    refine ⟨m', a1, a2, csSup_le (radSet_nonempty k hm') ?_⟩
    rintro t ⟨U, hU, hUm, rfl⟩
    obtain ⟨a, ha⟩ := a3 U hU hUm
    have hs := Real.sqrt_pos.2 hU.1
    have h7 := r90_le (by positivity) ha
    rw [hUm] at h7 hs
    have : 0 ≤ C₁ * √m' := by positivity
    linarith

end ReyesMath.GC134
