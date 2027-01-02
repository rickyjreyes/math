import MathProofs.GC134Bound

/-!
# GC134: the local bound is uniform in the mass
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC134
open Sobolev Sobolev.H2 StrictBinding GC47 GC18 GC37 GC16EulerLagrange GC06SpectralMerging

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {k : ℝ}

theorem BI_translate (y : R2) (v : L2 2) (R : ℝ) :
    BI R (transL2 y v) = ∫ x in Metric.closedBall y R, ‖v x‖ ^ 2 := by
  have h1 : BI R (transL2 y v) = ∫ x in Metric.closedBall (0 : R2) R, ‖v (x + y)‖ ^ 2 := by
    refine setIntegral_congr_ae Metric.isClosed_closedBall.measurableSet ?_
    filter_upwards [coeFn_transL2 y v] with x hx _
    rw [hx]
  have h2 : Metric.closedBall (0 : R2) R = (fun x => x + y) ⁻¹' Metric.closedBall y R := by
    ext x; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [h1, h2]
  exact (measurePreserving_add_right volume y).setIntegral_preimage_emb (measurableEmbedding_addRight y)
    (fun x => ‖v x‖ ^ 2) (Metric.closedBall y R)

theorem F_translate (y : R2) (U : H2 2) (R : ℝ) : F R (translate y U) =
    (∫ x in Metric.closedBall y R, ‖U.lap x‖ ^ 2) + ∫ x in Metric.closedBall y R, ‖U.val x‖ ^ 2 :=
  congrArg₂ (· + ·) (BI_translate y U.lap R) (BI_translate y U.val R)

theorem setIntegral_cover {f : R2 → ℝ} (hf : Integrable f) (h0 : ∀ x, 0 ≤ f x) {s : Set R2} (t : Finset R2) {r : ℝ}
    (h : s ⊆ ⋃ c ∈ t, Metric.closedBall c r) (hs : MeasurableSet s) :
    ∫ x in s, f x ≤ ∑ c ∈ t, ∫ x in Metric.closedBall c r, f x := by
  have h1 : ∫ x in s, f x ≤ ∫ x, ∑ c ∈ t, (Metric.closedBall c r).indicator f x := by
    rw [← integral_indicator hs]
    refine integral_mono (hf.indicator hs) (integrable_finset_sum _ fun c _ =>
      hf.indicator Metric.isClosed_closedBall.measurableSet) fun x => ?_
    by_cases hx : x ∈ s
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (h hx)
      rw [indicator_of_mem hx]
      refine le_trans ?_ (Finset.single_le_sum (fun c _ => indicator_nonneg (fun x _ => h0 x) x) hc)
      rw [indicator_of_mem hxc]
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg fun c _ => indicator_nonneg (fun x _ => h0 x) x
  refine h1.trans (le_of_eq ?_)
  rw [integral_finset_sum _ fun c _ => hf.indicator Metric.isClosed_closedBall.measurableSet]
  exact Finset.sum_congr rfl fun c _ => integral_indicator Metric.isClosed_closedBall.measurableSet

/-- The ball of radius `6r` is covered by `N` balls of radius `r`, with `N` independent of `r`. -/
theorem exists_cover : ∃ t : Finset R2, ∀ (y : R2) (r : ℝ), 0 < r →
    Metric.closedBall y (6 * r) ⊆ ⋃ c ∈ t, Metric.closedBall (y + r • c) r := by
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : R2) 6).elim_nhds_subcover (fun c => Metric.closedBall c 1)
    fun c _ => Metric.closedBall_mem_nhds c one_pos
  refine ⟨t, fun y r hr x hx => ?_⟩
  have h1 : r⁻¹ • (x - y) ∈ Metric.closedBall (0 : R2) 6 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    linarith
  obtain ⟨c, hc, h2⟩ := mem_iUnion₂.1 (ht h1)
  refine mem_iUnion₂.2 ⟨c, hc, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at h2 ⊢
  have e : x - (y + r • c) = r • (r⁻¹ • (x - y) - c) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
  rw [e, norm_smul, Real.norm_of_nonneg hr.le]
  nlinarith

theorem F_cover : ∃ N : ℝ, 0 < N ∧ ∀ (r Φ : ℝ) (U : H2 2), 0 < r → (∀ y, F r (translate y U) ≤ Φ) →
    ∀ y, F (6 * r) (translate y U) ≤ N * Φ := by
  obtain ⟨t, ht⟩ := exists_cover
  refine ⟨t.card + 1, by positivity, fun r Φ U hr h y => ?_⟩
  have hinj : Function.Injective fun c : R2 => y + r • c := fun a b hab =>
    smul_right_injective R2 hr.ne' (add_left_cancel hab)
  classical
  have hc : Metric.closedBall y (6 * r) ⊆ ⋃ c ∈ t.image fun c : R2 => y + r • c, Metric.closedBall c r := by
    intro x hx
    obtain ⟨c, hc, h2⟩ := mem_iUnion₂.1 (ht y r hr hx)
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hc, h2⟩
  have hΦ : 0 ≤ Φ := (F_nonneg _ _).trans (h 0)
  rw [F_translate]
  have h1 := setIntegral_cover (int_sq U.lap) (fun _ => sq_nonneg _) _ hc Metric.isClosed_closedBall.measurableSet
  have h2 := setIntegral_cover (int_sq U.val) (fun _ => sq_nonneg _) _ hc Metric.isClosed_closedBall.measurableSet
  refine (add_le_add h1 h2).trans ?_
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_card_nsmul _ _ Φ fun c _ => ?_).trans ?_
  · rw [← F_translate]; exact h c
  · rw [nsmul_eq_mul, Finset.card_image_of_injective _ hinj]
    nlinarith

theorem F_le_DM (R : ℝ) (U : H2 2) : F R U ≤ D U + M U := by
  have h : ∀ v : L2 2, BI R v ≤ ‖v‖ ^ 2 := fun v => by
    rw [normSq_eq_integral]; exact setIntegral_le_integral (int_sq v) (Eventually.of_forall fun _ => sq_nonneg _)
  exact add_le_add (h _) (h _)

/-- **Uniform local bound.** The local `H²` size of a minimizer is bounded by a constant that depends only on `k`. -/
theorem local_bound (k : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ U : H2 2, IsMinimizer 1 1 k U → ∀ y, F 6 (translate y U) ≤ C := by
  obtain ⟨C, hC, hstep⟩ := step k
  obtain ⟨N, hN, hcov⟩ := F_cover
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * C * N + 5)
  have hp : (0 : ℝ) < n + 1 := by positivity
  refine ⟨2 * (C * ((n : ℝ) + 1) ^ 2), by positivity, fun U hU y => ?_⟩
  have hbdd : BddAbove (range fun y => F (n + 1) (translate y U)) := ⟨D U + M U, by
    rintro _ ⟨y, rfl⟩
    have := F_le_DM (n + 1) (translate y U)
    rwa [D_translate, M_translate] at this⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = ⨆ y, F (n + 1) (translate y U) := ⟨_, rfl⟩
  have h1 : ∀ y, F (n + 1) (translate y U) ≤ Φ := fun y => hΦ ▸ le_ciSup hbdd y
  have hΦ0 : 0 ≤ Φ := (F_nonneg _ _).trans (h1 0)
  have h2 := hcov (n + 1) Φ U hp h1
  have h3 : Φ ≤ C * ((n : ℝ) + 1) ^ 2 + C / (n + 1) * (N * Φ) := by
    conv_lhs => rw [hΦ]
    refine ciSup_le fun y => (hstep n _ (isMinimizer_translate hU y)).trans ?_
    gcongr; exact h2 y
  have h4 : C / (n + 1) * (N * Φ) ≤ 1 / 2 * Φ := by
    have : C / (n + 1) * (N * Φ) = C * N / (n + 1) * Φ := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ hΦ0
    rw [div_le_iff₀ hp]; linarith
  have h5 : (6 : ℝ) ≤ n + 1 := by
    have : 0 ≤ 2 * C * N := by positivity
    linarith
  exact ((F_mono h5 _).trans (h1 y)).trans (by linarith)

end ReyesMath.GC134
