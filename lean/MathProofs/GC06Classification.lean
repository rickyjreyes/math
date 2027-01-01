import MathProofs.GC16AllMass
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Complete classifications for GC06, GC16, GC19, GC49 and GC53

Everything below concerns the exact energy
`E(u) = ∫ |(Δ + k²)u|² - (β/2)|u|⁴ + (γ/3)|u|⁶` on `H²(ℝ²; ℂ)` with `β, γ > 0`, all real `k`
and all masses `m > 0`.

* `strict_binding_masses` (GC16): the set of strictly subadditive masses is `(0, ∞)`.
* `attained_iff`, `compact_masses` (GC06, GC19): the infimum is attained, and every minimizing
  sequence is relatively compact modulo translations, at exactly the masses `(0, ∞)`.
* `no_convergent_subsequence_iff` (GC06): a minimizing sequence has no `H²`-convergent
  subsequence if and only if its mass leaves every fixed ball.  Loss of compactness is therefore
  exactly escape to spatial infinity by translation; `escaping_minimizing_sequence` shows that it
  does occur, at every mass.
* `parameter_classification` (GC53): on the positive orthant the attainment set and the set
  stability set are everything, and the set of loss of compactness modulo translations is empty.
* `Imin_normal_form` (GC53): the explicit dimensionless reduction to `(k γ^{1/4} β^{-1/2}, m γ^{1/2})`.
-/

open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace
namespace ReyesMath.GC06Classification
open Sobolev Sobolev.H2 StrictBinding OrbitalStability GC16AllMass

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

/-! ### GC16: the set of strictly subadditive masses -/

/-- **GC16.** The masses at which strict subadditivity holds at every split are exactly `(0, ∞)`. -/
theorem strict_binding_masses (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) :
    {m : ℝ | 0 < m ∧ ∀ a, 0 < a → a < m → Imin β γ k m < Imin β γ k a + Imin β γ k (m - a)} =
      Ioi 0 :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ ha ham => strict_binding_all hβ hγ k h ha ham⟩⟩

/-! ### GC19, GC49: compactness modulo translations -/

/-- `u` is a minimizing sequence for `I(m)`. -/
def IsMinimizing (β γ k m : ℝ) (u : ℕ → H2 2) : Prop :=
  (∀ n, M (u n) = m) ∧ Tendsto (fun n => energy β γ k (u n)) atTop (𝓝 (Imin β γ k m))

/-- Relative compactness in `H²` modulo translations: every subsequence has a further subsequence
which converges in `H²` after translations. -/
def PrecompactModTranslations (u : ℕ → H2 2) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℕ → R2, ∃ U : H2 2,
    Tendsto (fun n => distH2 (translate (y n) (u (ψ (φ n)))) U) atTop (𝓝 0)

theorem IsMinimizing.comp {m : ℝ} {u : ℕ → H2 2} (hu : IsMinimizing β γ k m u) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : IsMinimizing β γ k m (u ∘ ψ) :=
  ⟨fun n => hu.1 (ψ n), hu.2.comp hψ.tendsto_atTop⟩

/-- **GC49.** Every fixed-mass minimizing sequence is relatively compact modulo translations; no
counterexample exists. -/
theorem minimizing_precompact (hβ : 0 < β) (hγ : 0 < γ) {m : ℝ} (hm : 0 < m) {u : ℕ → H2 2}
    (hu : IsMinimizing β γ k m u) : PrecompactModTranslations u := fun _ hψ => by
  obtain ⟨φ, hφ, y, U, -, -, h⟩ := compactness_all hβ hγ k hm (hu.comp hψ).1 (hu.comp hψ).2
  exact ⟨φ, hφ, y, U, h⟩

/-- **GC19.** The masses at which every minimizing sequence is precompact in `H²` modulo
translations are exactly `(0, ∞)`: there is no critical mass and no dichotomizing sequence. -/
theorem compact_masses (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) :
    {m : ℝ | 0 < m ∧ ∀ u, IsMinimizing β γ k m u → PrecompactModTranslations u} = Ioi 0 :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ hu => minimizing_precompact hβ hγ h hu⟩⟩

/-! ### GC06: loss of compactness is escape by translation -/

theorem tendsto_transL2 {ι : Type*} {l : Filter ι} {y : ι → R2} {a : R2} (hy : Tendsto y l (𝓝 a))
    (f : L2 2) : Tendsto (fun n => transL2 (y n) f) l (𝓝 (transL2 a f)) := by
  have hg : Tendsto (fun n => (⟨fun x : R2 => x + y n, by fun_prop⟩ : C(R2, R2))) l
      (𝓝 ⟨fun x : R2 => x + a, by fun_prop⟩) := by
    have hc : Continuous fun b : R2 => (⟨fun x : R2 => x + b, by fun_prop⟩ : C(R2, R2)) :=
      ContinuousMap.continuous_of_continuous_uncurry _ (by
        change Continuous fun p : R2 × R2 => p.2 + p.1
        fun_prop)
    exact (hc.tendsto a).comp hy
  exact Filter.Tendsto.compMeasurePreservingLp (f := fun _ => f) tendsto_const_nhds hg
    (fun n => mp_add_right (y n)) (mp_add_right a) (by simp)

theorem tendsto_distH2_translate {ι : Type*} {l : Filter ι} {y : ι → R2} {a : R2}
    (hy : Tendsto y l (𝓝 a)) (U : H2 2) :
    Tendsto (fun n => distH2 (translate (y n) U) (translate a U)) l (𝓝 0) := by
  have h : ∀ f : L2 2, Tendsto (fun n => ‖transL2 (y n) f - transL2 a f‖) l (𝓝 0) := fun f =>
    tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_transL2 hy f)
  have := ((h U.val).add (tendsto_finset_sum Finset.univ fun i _ => h (U.grad i))).add (h U.lap)
  simpa [distH2, H2.translate] using this

/-- The mass in a set. -/
noncomputable def massIn (s : Set R2) (f : L2 2) : ℝ := ∫ x in s, ‖f x‖ ^ 2

theorem massIn_nonneg (s : Set R2) (f : L2 2) : 0 ≤ massIn s f :=
  integral_nonneg fun _ => by positivity

theorem massIn_le (s : Set R2) (f g : L2 2) : massIn s f ≤ 2 * massIn s g + 2 * ‖f - g‖ ^ 2 := by
  have hf := integrable_sq_L2 f
  have hg := integrable_sq_L2 g
  have hd := integrable_sq_L2 (f - g)
  have h1 : massIn s f ≤ ∫ x in s, (2 * ‖g x‖ ^ 2 + 2 * ‖(f - g) x‖ ^ 2) := by
    refine integral_mono_ae hf.integrableOn
      ((hg.const_mul 2).add (hd.const_mul 2)).integrableOn ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub f g)] with x hx
    have : f x = g x + (f - g) x := by rw [hx]; simp
    have h2 : ‖f x‖ ≤ ‖g x‖ + ‖(f - g) x‖ := by
      calc ‖f x‖ = ‖g x + (f - g) x‖ := by rw [← this]
        _ ≤ _ := norm_add_le _ _
    nlinarith [norm_nonneg (f x), sq_nonneg (‖g x‖ - ‖(f - g) x‖)]
  have h2 : ∫ x in s, (2 * ‖g x‖ ^ 2 + 2 * ‖(f - g) x‖ ^ 2) =
      2 * massIn s g + 2 * ∫ x in s, ‖(f - g) x‖ ^ 2 := by
    rw [integral_add (hg.const_mul 2).integrableOn (hd.const_mul 2).integrableOn,
      integral_const_mul, integral_const_mul, massIn]
  have h3 : ∫ x in s, ‖(f - g) x‖ ^ 2 ≤ ‖f - g‖ ^ 2 := by
    rw [normSq_eq_integral]
    exact setIntegral_le_integral hd (Eventually.of_forall fun _ => by positivity)
  linarith

theorem massIn_ball_translate (y : R2) (f : L2 2) (R : ℝ) :
    massIn (Metric.ball (-y) R) (transL2 y f) = massIn (Metric.ball 0 R) f := by
  have h : massIn (Metric.ball (-y) R) (transL2 y f) =
      ∫ x in Metric.ball (-y) R, ‖f (x + y)‖ ^ 2 := by
    refine setIntegral_congr_ae Metric.isOpen_ball.measurableSet ?_
    filter_upwards [coeFn_transL2 y f] with x hx _
    rw [hx]
  have hpre : (fun x : R2 => x + y) ⁻¹' Metric.ball 0 R = Metric.ball (-y) R := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  rw [h, ← hpre, massIn]
  exact (mp_add_right y).setIntegral_preimage_emb
    (MeasurableEquiv.addRight y).measurableEmbedding (fun x => ‖f x‖ ^ 2) _

/-- The mass in balls of fixed radius with centres tending to infinity vanishes. -/
theorem massIn_escape {c : ℕ → R2} (hc : Tendsto (fun n => ‖c n‖) atTop atTop) (f : L2 2) (R : ℝ) :
    Tendsto (fun n => massIn (Metric.ball (c n) R) f) atTop (𝓝 0) := by
  have h : ∀ n, massIn (Metric.ball (c n) R) f =
      ∫ x, (Metric.ball (c n) R).indicator (fun x => ‖f x‖ ^ 2) x := fun n =>
    (integral_indicator Metric.isOpen_ball.measurableSet).symm
  simp_rw [h]
  rw [show (0 : ℝ) = ∫ _x : R2, (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2) (fun n => ?_)
    (integrable_sq_L2 f) (fun n => ?_) ?_
  · exact (integrable_sq_L2 f).aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Metric.ball (c n) R
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [hc.eventually_ge_atTop (‖x‖ + R)] with n hn
    rw [indicator_of_notMem]
    intro hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have := norm_sub_norm_le (c n) x
    rw [norm_sub_rev] at this
    linarith

theorem norm_val_sub_le_distH2 (U V : H2 2) : ‖U.val - V.val‖ ≤ distH2 U V := by
  unfold distH2
  have : 0 ≤ ∑ i, ‖U.grad i - V.grad i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith [norm_nonneg (U.lap - V.lap)]

/-- **GC06, loss of compactness.**  A minimizing sequence has no `H²`-convergent subsequence if
and only if its mass leaves every fixed ball. -/
theorem no_convergent_subsequence_iff (hβ : 0 < β) (hγ : 0 < γ) {m : ℝ} (hm : 0 < m)
    {u : ℕ → H2 2} (hu : IsMinimizing β γ k m u) :
    (¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : H2 2,
        Tendsto (fun n => distH2 (u (φ n)) U) atTop (𝓝 0)) ↔
      ∀ R : ℝ, Tendsto (fun n => massIn (Metric.ball 0 R) (u n).val) atTop (𝓝 0) := by
  constructor
  · intro hno R
    by_contra hR
    apply hno
    obtain ⟨ε, hε, hfr⟩ : ∃ ε > 0, ∃ᶠ n in atTop, ε ≤ massIn (Metric.ball 0 R) (u n).val := by
      rw [Metric.tendsto_atTop] at hR
      push_neg at hR
      obtain ⟨ε, hε, h⟩ := hR
      refine ⟨ε, hε, frequently_atTop.2 fun N => ?_⟩
      obtain ⟨n, hn, h1⟩ := h N
      refine ⟨n, hn, ?_⟩
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (massIn_nonneg _ _)] at h1
    obtain ⟨ψ, hψ, hψε⟩ := extraction_of_frequently_atTop hfr
    obtain ⟨φ, hφ, y, U, -, -, hU⟩ :=
      compactness_all hβ hγ k hm (hu.comp hψ).1 (hu.comp hψ).2
    have hy : ¬ Tendsto (fun n => ‖y n‖) atTop atTop := by
      intro hy
      have h1 : Tendsto (fun n => 2 * massIn (Metric.ball (-(y n)) R) U.val +
          2 * distH2 (translate (y n) (u (ψ (φ n)))) U ^ 2) atTop (𝓝 0) := by
        have h2 := (massIn_escape (c := fun n => -(y n)) (by simpa using hy) U.val R).const_mul 2
        have h3 := (hU.pow 2).const_mul 2
        simpa using h2.add h3
      have h4 : ∀ n, ε ≤ 2 * massIn (Metric.ball (-(y n)) R) U.val +
          2 * distH2 (translate (y n) (u (ψ (φ n)))) U ^ 2 := by
        intro n
        have h5 := massIn_le (Metric.ball (-(y n)) R) (translate (y n) (u (ψ (φ n)))).val U.val
        have h6 : massIn (Metric.ball (-(y n)) R) (translate (y n) (u (ψ (φ n)))).val =
            massIn (Metric.ball 0 R) (u (ψ (φ n))).val := massIn_ball_translate _ _ _
        have h7 := norm_val_sub_le_distH2 (translate (y n) (u (ψ (φ n)))) U
        have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
        have h9 := hψε (φ n)
        linarith
      exact absurd (ge_of_tendsto' h1 h4) (not_le.2 hε)
    obtain ⟨C, hC⟩ : ∃ C, ∃ᶠ n in atTop, y n ∈ Metric.closedBall (0 : R2) C := by
      rw [tendsto_atTop] at hy
      push_neg at hy
      obtain ⟨C, hC⟩ := hy
      refine ⟨C, fun h => hC ?_⟩
      filter_upwards [h] with n hn
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hn
      exact hn.le
    obtain ⟨a, -, θ, hθ, ha⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hC
    refine ⟨ψ ∘ φ ∘ θ, hψ.comp (hφ.comp hθ), translate (-a) U, ?_⟩
    have h1 : Tendsto (fun n => distH2 (translate (y (θ n)) (u (ψ (φ (θ n))))) U +
        distH2 (translate (-(y (θ n))) U) (translate (-a) U)) atTop (𝓝 0) := by
      have h2 := hU.comp hθ.tendsto_atTop
      have h3 := tendsto_distH2_translate (y := fun n => -(y (θ n))) (a := -a) ha.neg U
      simpa using h2.add h3
    refine squeeze_zero (fun n => distH2_nonneg _ _) (fun n => ?_) h1
    calc distH2 (u (ψ (φ (θ n)))) (translate (-a) U)
        ≤ distH2 (u (ψ (φ (θ n)))) (translate (-(y (θ n))) U) +
          distH2 (translate (-(y (θ n))) U) (translate (-a) U) := distH2_triangle _ _ _
      _ = _ := by
          rw [← distH2_translate (y (θ n)) (u (ψ (φ (θ n)))), translate_translate_neg]
  · rintro hR ⟨φ, hφ, U, hU⟩
    have hMU : M U = m := by
      have h1 : Tendsto (fun n => ‖(u (φ n)).val - U.val‖) atTop (𝓝 0) :=
        squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_val_sub_le_distH2 _ _) hU
      have h2 : Tendsto (fun n => ‖(u (φ n)).val‖ ^ 2) atTop (𝓝 (‖U.val‖ ^ 2)) :=
        ((tendsto_iff_norm_sub_tendsto_zero.2 h1).norm).pow 2
      have h3 : ∀ n, ‖(u (φ n)).val‖ ^ 2 = m := fun n => hu.1 (φ n)
      simp_rw [h3] at h2
      exact (tendsto_nhds_unique h2 tendsto_const_nhds)
    have h0 : ∀ R : ℝ, massIn (Metric.ball 0 R) U.val = 0 := by
      intro R
      refine le_antisymm ?_ (massIn_nonneg _ _)
      have h1 : Tendsto (fun n => 2 * massIn (Metric.ball 0 R) (u (φ n)).val +
          2 * distH2 (u (φ n)) U ^ 2) atTop (𝓝 0) := by
        have h2 := ((hR R).comp hφ.tendsto_atTop).const_mul 2
        have h3 := (hU.pow 2).const_mul 2
        simpa using h2.add h3
      refine ge_of_tendsto' h1 fun n => ?_
      have h4 := massIn_le (Metric.ball 0 R) U.val (u (φ n)).val
      rw [norm_sub_rev] at h4
      have h5 := pow_le_pow_left₀ (norm_nonneg _) (norm_val_sub_le_distH2 (u (φ n)) U) 2
      linarith
    have h1 : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure R2), x ∈ Metric.ball (0 : R2) n → ‖U.val x‖ ^ 2 = 0 := by
      intro n
      have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun x => by positivity) (integrable_sq_L2 U.val).integrableOn).1 (h0 n)
      exact (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 h2
    have h2 : M U = 0 := by
      rw [M_eq_integral]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_all_iff.2 h1] with x hx
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact hx n (by simpa using hn)
    linarith

/-- **GC06, loss of compactness occurs.**  At every mass there is a minimizing sequence without any
`H²`-convergent subsequence: translates of one minimizer. -/
theorem escaping_minimizing_sequence (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ u : ℕ → H2 2, IsMinimizing β γ k m u ∧
      ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : H2 2,
        Tendsto (fun n => distH2 (u (φ n)) U) atTop (𝓝 0) := by
  obtain ⟨U, hM, hE⟩ := minimizer_exists_all hβ hγ k hm
  obtain ⟨e, he⟩ : ∃ e : R2, ‖e‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hu : IsMinimizing β γ k m fun n : ℕ => translate ((n : ℝ) • e) U :=
    ⟨fun n => by rw [M_translate, hM], by simp_rw [energy_translate, hE]; exact tendsto_const_nhds⟩
  refine ⟨_, hu, (no_convergent_subsequence_iff hβ hγ hm hu).2 fun R => ?_⟩
  have h1 : ∀ n : ℕ, massIn (Metric.ball 0 R) (translate ((n : ℝ) • e) U).val =
      massIn (Metric.ball ((n : ℝ) • e) R) U.val := by
    intro n
    have h := massIn_ball_translate (-((n : ℝ) • e)) (translate ((n : ℝ) • e) U).val R
    rw [neg_neg] at h
    rw [← h]
    congr 1
    have h2 := transL2_transL2_neg (-((n : ℝ) • e)) U.val
    rw [neg_neg] at h2
    exact h2
  simp_rw [h1]
  refine massIn_escape ?_ _ _
  simp_rw [norm_smul, he, mul_one, Real.norm_natCast]
  exact tendsto_natCast_atTop_atTop

/-- **GC06, attainment.** The masses with an attained infimum are exactly `(0, ∞)`. -/
theorem attained_masses (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) :
    {m : ℝ | 0 < m ∧ ∃ U : H2 2, M U = m ∧ ∀ V : H2 2, M V = m →
      energy β γ k U ≤ energy β γ k V} = Ioi 0 := by
  refine Set.ext fun m => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨U, hM, hE⟩ := minimizer_exists_all hβ hγ k h
  exact ⟨U, hM, fun V hV => hE ▸ Imin_le_energy hγ hV⟩

/-! ### GC53: parameter classification and dimensionless reduction -/

/-- The parameter tuples `(k, β, γ, m)` with all entries positive. -/
def Params : Set (ℝ × ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2}

/-- (i) the infimum is attained. -/
def Attained (p : ℝ × ℝ × ℝ × ℝ) : Prop :=
  ∃ U : H2 2, M U = p.2.2.2 ∧ energy p.2.1 p.2.2.1 p.1 U = Imin p.2.1 p.2.2.1 p.1 p.2.2.2

/-- (ii) the whole minimizer set is nonempty and orbitally stable for the flow. -/
def SetStable (p : ℝ × ℝ × ℝ × ℝ) : Prop :=
  (Gset p.2.1 p.2.2.1 p.1 p.2.2.2).Nonempty ∧
  ∀ ε > 0, ∃ δ > 0, ∀ u : ℝ → H2 2, IsSolution p.2.1 p.2.2.1 p.1 u →
    distX (u 0) (Gset p.2.1 p.2.2.1 p.1 p.2.2.2) < δ →
    BddAbove (Set.range fun t => distX (u t) (Gset p.2.1 p.2.2.1 p.1 p.2.2.2)) ∧
    ⨆ t, distX (u t) (Gset p.2.1 p.2.2.1 p.1 p.2.2.2) < ε

/-- (iii) compactness modulo translations is lost along some minimizing sequence. -/
def LossOfCompactness (p : ℝ × ℝ × ℝ × ℝ) : Prop :=
  ∃ u, IsMinimizing p.2.1 p.2.2.1 p.1 p.2.2.2 u ∧ ¬ PrecompactModTranslations u

/-- **GC53, classification.** Attainment and orbital stability of the minimizer set hold on the
whole positive orthant, and loss of compactness modulo translations occurs nowhere on it. -/
theorem parameter_classification :
    {p ∈ Params | Attained p} = Params ∧ {p ∈ Params | SetStable p} = Params ∧
      {p ∈ Params | LossOfCompactness p} = ∅ := by
  refine ⟨Set.ext fun p => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩,
    Set.ext fun p => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩, Set.eq_empty_iff_forall_notMem.2 ?_⟩
  · exact minimizer_exists_all h.2.1 h.2.2.1 p.1 h.2.2.2
  · refine ⟨?_, fun ε hε => set_stability_all h.2.1 h.2.2.1 p.1 h.2.2.2 hε⟩
    obtain ⟨U, hU⟩ := minimizer_exists_all h.2.1 h.2.2.1 p.1 h.2.2.2
    exact ⟨U, hU⟩
  · rintro p ⟨h, u, hu, hn⟩
    exact hn (minimizing_precompact h.2.1 h.2.2.1 h.2.2.2 hu)

/-- **GC53, no threshold.** Whatever statistic `Θ` is proposed, two admissible tuples never have
different outcomes: no scalar threshold (single or multiple) separates the three behaviours. -/
theorem outcomes_constant {p q : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ Params) (hq : q ∈ Params) :
    (Attained p ↔ Attained q) ∧ (SetStable p ↔ SetStable q) ∧
      (LossOfCompactness p ↔ LossOfCompactness q) := by
  obtain ⟨h1, h2, h3⟩ := parameter_classification
  have a : ∀ r ∈ Params, Attained r := fun r hr => (h1.symm ▸ hr : r ∈ {p ∈ Params | Attained p}).2
  have b : ∀ r ∈ Params, SetStable r := fun r hr => (h2.symm ▸ hr : r ∈ {p ∈ Params | SetStable p}).2
  have c : ∀ r ∈ Params, ¬ LossOfCompactness r := fun r hr h =>
    Set.eq_empty_iff_forall_notMem.1 h3 r ⟨hr, h⟩
  exact ⟨iff_of_true (a p hp) (a q hq), iff_of_true (b p hp) (b q hq),
    iff_of_false (c p hp) (c q hq)⟩

/-- The two-parameter scaling `w = A λ u(λ ·)`. -/
theorem energy_scaled {A lam : ℝ} (hlam : 0 < lam) (U : H2 2) :
    energy β γ k (smul (A : ℂ) (dil hlam U)) =
      A ^ 2 * lam ^ 4 * energy (β * A ^ 2 / lam ^ 2) (γ * A ^ 4) (k / lam) U := by
  have hA : ‖(A : ℂ)‖ ^ 2 = A ^ 2 := by simp
  have hA4 : ‖(A : ℂ)‖ ^ 4 = A ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hA]; ring
  have hA6 : ‖(A : ℂ)‖ ^ 6 = A ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hA]; ring
  have he : ∀ (b g κ : ℝ) (V : H2 2), energy b g κ V = T κ V - b / 2 * Q V + g / 3 * S V :=
    fun _ _ _ _ => rfl
  rw [he, he, T_smul, Q_smul, S_smul, T_eq, T_eq, M_dil, K_dil, D_dil, Q_dil, S_dil, hA, hA4, hA6]
  have := hlam.ne'
  field_simp

theorem Imin_scaled_le (hβ : 0 < β) (hγ : 0 < γ) {A lam : ℝ} (hA : 0 < A) (hlam : 0 < lam) (k : ℝ)
    {μ : ℝ} (hμ : 0 < μ) : Imin β γ k (A ^ 2 * μ) ≤
      A ^ 2 * lam ^ 4 * Imin (β * A ^ 2 / lam ^ 2) (γ * A ^ 4) (k / lam) μ := by
  obtain ⟨U, hM, hE⟩ := minimizer_exists_all (β := β * A ^ 2 / lam ^ 2) (γ := γ * A ^ 4)
    (by positivity) (by positivity) (k / lam) hμ
  rw [← hE, ← energy_scaled hlam]
  refine Imin_le_energy hγ ?_
  rw [M_smul, M_dil, hM]
  simp

/-- **GC53, scaling covariance of the infimum.** -/
theorem Imin_scaled (hβ : 0 < β) (hγ : 0 < γ) {A lam : ℝ} (hA : 0 < A) (hlam : 0 < lam) (k : ℝ)
    {μ : ℝ} (hμ : 0 < μ) : Imin β γ k (A ^ 2 * μ) =
      A ^ 2 * lam ^ 4 * Imin (β * A ^ 2 / lam ^ 2) (γ * A ^ 4) (k / lam) μ := by
  refine le_antisymm (Imin_scaled_le hβ hγ hA hlam k hμ) ?_
  have hA' := hA.ne'
  have hl' := hlam.ne'
  have h := Imin_scaled_le (β := β * A ^ 2 / lam ^ 2) (γ := γ * A ^ 4) (by positivity)
    (by positivity) (A := A⁻¹) (lam := lam⁻¹) (by positivity) (by positivity) (k / lam)
    (μ := A ^ 2 * μ) (by positivity)
  have e1 : A⁻¹ ^ 2 * (A ^ 2 * μ) = μ := by field_simp
  have e2 : β * A ^ 2 / lam ^ 2 * A⁻¹ ^ 2 / lam⁻¹ ^ 2 = β := by field_simp
  have e3 : γ * A ^ 4 * A⁻¹ ^ 4 = γ := by field_simp
  have e4 : k / lam / lam⁻¹ = k := by field_simp
  rw [e1, e2, e3, e4] at h
  calc A ^ 2 * lam ^ 4 * Imin (β * A ^ 2 / lam ^ 2) (γ * A ^ 4) (k / lam) μ
      ≤ A ^ 2 * lam ^ 4 * (A⁻¹ ^ 2 * lam⁻¹ ^ 4 * Imin β γ k (A ^ 2 * μ)) := by gcongr
    _ = Imin β γ k (A ^ 2 * μ) := by field_simp

/-- **GC53, explicit dimensionless reduction.**
`I_{k,β,γ}(m) = β² γ^{-3/2} I_{κ,1,1}(μ)` with `κ = k (√γ/β)^{1/2}` and `μ = m √γ`. -/
theorem Imin_normal_form (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) {m : ℝ} (hm : 0 < m) :
    Imin β γ k m = β ^ 2 / (γ * Real.sqrt γ) *
      Imin 1 1 (k * Real.sqrt (Real.sqrt γ / β)) (m * Real.sqrt γ) := by
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hs2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  obtain ⟨A, hA⟩ : ∃ A, A = Real.sqrt (1 / Real.sqrt γ) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Real.sqrt (β / Real.sqrt γ) := ⟨_, rfl⟩
  have hA0 : 0 < A := hA ▸ Real.sqrt_pos.2 (by positivity)
  have hl0 : 0 < l := hl ▸ Real.sqrt_pos.2 (by positivity)
  have hA2 : A ^ 2 = 1 / Real.sqrt γ := by rw [hA]; exact Real.sq_sqrt (by positivity)
  have hl2 : l ^ 2 = β / Real.sqrt γ := by rw [hl]; exact Real.sq_sqrt (by positivity)
  have h := Imin_scaled hβ hγ hA0 hl0 k (μ := m * Real.sqrt γ) (by positivity)
  have e1 : A ^ 2 * (m * Real.sqrt γ) = m := by rw [hA2]; field_simp
  have e2 : β * A ^ 2 / l ^ 2 = 1 := by rw [hA2, hl2]; field_simp
  have e3 : γ * A ^ 4 = 1 := by
    rw [show A ^ 4 = (A ^ 2) ^ 2 by ring, hA2, div_pow, hs2]; field_simp
  have e4 : k / l = k * Real.sqrt (Real.sqrt γ / β) := by
    rw [hl, div_eq_mul_inv, ← Real.sqrt_inv, inv_div]
  have e5 : A ^ 2 * l ^ 4 = β ^ 2 / (γ * Real.sqrt γ) := by
    rw [show l ^ 4 = (l ^ 2) ^ 2 by ring, hA2, hl2, div_pow, hs2]; field_simp
  rw [e1, e2, e3, e4, e5] at h
  exact h

end ReyesMath.GC06Classification
