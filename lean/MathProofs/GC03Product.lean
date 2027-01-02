import MathProofs.GC03Weak

/-!
# A product rule for weakly continuous trajectories

If `y` and `z` are weakly continuous curves in a Hilbert space that satisfy
`d/dt ⟪η, y⟫ = R(t)[η]` and `d/dt ⟪η, z⟫ = Q(t)[η]` in integrated form for all `η` in a set `𝒦`
containing both curves, and if `R(t)` and `Q(t)` are continuous along the curves, then
`⟪z, y⟫` obeys the product rule.  The proof uses partitions and dominated convergence; no
strong continuity is needed.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace ReyesMath.GC03

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The right endpoint of the partition interval containing `τ`. -/
def ce (h τ : ℝ) : ℝ := (⌈τ / h⌉₊ : ℝ) * h

theorem ce_eq {h τ : ℝ} (hh : 0 < h) {k : ℕ} (hτ : τ ∈ Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h)) :
    ce h τ = ((k + 1 : ℕ) : ℝ) * h := by
  rw [ce]; congr 2
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
  refine ⟨?_, by rw [div_le_iff₀ hh]; exact hτ.2⟩
  rw [lt_div_iff₀ hh]; simpa using hτ.1

theorem ce_bounds {h τ : ℝ} (hh : 0 < h) (hτ : 0 ≤ τ) : τ ≤ ce h τ ∧ ce h τ ≤ τ + h := by
  have h1 := Nat.le_ceil (τ / h)
  have h2 := (Nat.ceil_lt_add_one (div_nonneg hτ hh.le)).le
  rw [div_le_iff₀ hh] at h1
  refine ⟨h1, ?_⟩
  calc ce h τ ≤ (τ / h + 1) * h := mul_le_mul_of_nonneg_right h2 hh.le
    _ = τ + h := by field_simp

theorem product_rule {𝒦 : Set H} {y z : ℝ → H} {R Q : ℝ → H → ℂ} {T B : ℝ} (hT : 0 < T)
    (hy : ∀ t ∈ Icc 0 T, y t ∈ 𝒦) (hz : ∀ t ∈ Icc 0 T, z t ∈ 𝒦)
    (hRi : ∀ η ∈ 𝒦, IntervalIntegrable (fun τ => R τ η) volume 0 T)
    (hR : ∀ η ∈ 𝒦, ∀ t ∈ Icc 0 T, inner ℂ η (y t) - inner ℂ η (y 0) = ∫ τ in (0 : ℝ)..t, R τ η)
    (hQi : ∀ η ∈ 𝒦, IntervalIntegrable (fun τ => Q τ η) volume 0 T)
    (hQ : ∀ η ∈ 𝒦, ∀ t ∈ Icc 0 T, inner ℂ η (z t) - inner ℂ η (z 0) = ∫ τ in (0 : ℝ)..t, Q τ η)
    (bR : ∀ τ ∈ Icc 0 T, ∀ η ∈ 𝒦, ‖R τ η‖ ≤ B) (bQ : ∀ τ ∈ Icc 0 T, ∀ η ∈ 𝒦, ‖Q τ η‖ ≤ B)
    (cR : ∀ τ ∈ Icc 0 T, Tendsto (fun t => R τ (z t)) (𝓝[Icc 0 T] τ) (𝓝 (R τ (z τ))))
    (cQ : ∀ τ ∈ Icc 0 T, Tendsto (fun t => Q τ (y t)) (𝓝[Icc 0 T] τ) (𝓝 (Q τ (y τ)))) :
    inner ℂ (z T) (y T) - inner ℂ (z 0) (y 0) =
      ∫ τ in (0 : ℝ)..T, (R τ (z τ) + conj (Q τ (y τ))) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ → ℂ, F = fun n τ =>
    R τ (z (ce (T / (n + 1 : ℕ)) τ)) +
      conj (Q τ (y (ce (T / (n + 1 : ℕ)) τ - T / (n + 1 : ℕ)))) := ⟨_, rfl⟩
  have hsub : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → ∀ {g : ℝ → ℂ},
      IntervalIntegrable g volume 0 T → IntervalIntegrable g volume a b := fun ha hb g hg =>
    hg.mono_set ((uIcc_subset_Icc ha hb).trans (by rw [uIcc_of_le hT.le]))
  have hinc : ∀ η ∈ 𝒦, ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T,
      inner ℂ η (y b) - inner ℂ η (y a) = ∫ τ in a..b, R τ η := by
    intro η hη a ha b hb
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    rw [← intervalIntegral.integral_interval_sub_left (hsub h0 hb (hRi η hη))
      (hsub h0 ha (hRi η hη)), ← hR η hη a ha, ← hR η hη b hb]
    ring
  have hincz : ∀ η ∈ 𝒦, ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T,
      inner ℂ η (z b) - inner ℂ η (z a) = ∫ τ in a..b, Q τ η := by
    intro η hη a ha b hb
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    rw [← intervalIntegral.integral_interval_sub_left (hsub h0 hb (hQi η hη))
      (hsub h0 ha (hQi η hη)), ← hQ η hη a ha, ← hQ η hη b hb]
    ring
  -- the partition identity
  have hpart : ∀ n : ℕ, IntervalIntegrable (F n) volume 0 T ∧
      inner ℂ (z T) (y T) - inner ℂ (z 0) (y 0) = ∫ τ in (0 : ℝ)..T, F n τ := by
    intro n
    obtain ⟨h, hh⟩ : ∃ h, h = T / (n + 1 : ℕ) := ⟨_, rfl⟩
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hh0 : 0 < h := by rw [hh]; positivity
    have hnh : ((n + 1 : ℕ) : ℝ) * h = T := by rw [hh]; field_simp
    have hmem : ∀ k ≤ n + 1, (k : ℝ) * h ∈ Icc 0 T := by
      intro k hk
      refine ⟨by positivity, ?_⟩
      rw [← hnh]; gcongr
    have hpc : ∀ k < n + 1, EqOn (F n) (fun τ => R τ (z (((k + 1 : ℕ) : ℝ) * h)) +
        conj (Q τ (y ((k : ℝ) * h)))) (Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h)) := by
      intro k hk τ hτ
      rw [hF]; simp only
      rw [← hh, ce_eq hh0 hτ]
      congr 4
      push_cast; ring
    have hle : ∀ k : ℕ, (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := fun k => by
      gcongr; exact Nat.le_succ k
    have hconj : ∀ {a b : ℝ} {g : ℝ → ℂ}, IntervalIntegrable g volume a b →
        IntervalIntegrable (fun τ => conj (g τ)) volume a b := fun {a b g} hg => by
      refine ⟨?_, ?_⟩
      · exact (Complex.conjCLE.toContinuousLinearMap).integrable_comp hg.1
      · exact (Complex.conjCLE.toContinuousLinearMap).integrable_comp hg.2
    have hii : ∀ k < n + 1, IntervalIntegrable (fun τ => R τ (z (((k + 1 : ℕ) : ℝ) * h)) +
        conj (Q τ (y ((k : ℝ) * h)))) volume ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) := by
      intro k hk
      have a1 := hmem k hk.le
      have a2 := hmem (k + 1) hk
      exact (hsub a1 a2 (hRi _ (hz _ a2))).add (hconj (hsub a1 a2 (hQi _ (hy _ a1))))
    have hint : ∀ k < n + 1,
        IntervalIntegrable (F n) volume ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) := by
      intro k hk
      refine (hii k hk).congr ?_
      rw [uIoc_of_le (hle k)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ using (hpc k hk hτ).symm
    have hF0 : IntervalIntegrable (F n) volume 0 T := by
      have := IntervalIntegrable.trans_iterate (a := fun k : ℕ => (k : ℝ) * h) (n := n + 1) hint
      simpa only [Nat.cast_zero, zero_mul, hnh] using this
    refine ⟨hF0, ?_⟩
    have h1 := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) * h) (n := n + 1) hint
    simp only [Nat.cast_zero, zero_mul, hnh] at h1
    rw [← h1]
    have h2 := Finset.sum_range_sub (fun k : ℕ => inner ℂ (z ((k : ℝ) * h)) (y ((k : ℝ) * h))) (n + 1)
    simp only [Nat.cast_zero, zero_mul, hnh] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    have a1 := hmem k hk'.le
    have a2 := hmem (k + 1) hk'
    have h3 : ∫ τ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), F n τ =
        ∫ τ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h),
          (R τ (z (((k + 1 : ℕ) : ℝ) * h)) + conj (Q τ (y ((k : ℝ) * h)))) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
      rw [uIoc_of_le (hle k)] at hτ
      exact hpc k hk' hτ
    rw [h3, intervalIntegral.integral_add (hsub a1 a2 (hRi _ (hz _ a2)))
      (hconj (hsub a1 a2 (hQi _ (hy _ a1)))), ← hinc _ (hz _ a2) _ a1 _ a2]
    have h4 : ∫ τ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), conj (Q τ (y ((k : ℝ) * h))) =
        conj (∫ τ in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), Q τ (y ((k : ℝ) * h))) := by
      have := (Complex.conjCLE.toContinuousLinearMap).intervalIntegral_comp_comm
        (hsub a1 a2 (hQi _ (hy _ a1)))
      exact this
    rw [h4, ← hincz _ (hy _ a1) _ a1 _ a2, map_sub, inner_conj_symm, inner_conj_symm]
    ring
  -- the limit
  have hlim : Tendsto (fun n => ∫ τ in (0 : ℝ)..T, F n τ) atTop
      (𝓝 (∫ τ in (0 : ℝ)..T, (R τ (z τ) + conj (Q τ (y τ))))) := by
    have hhn : Tendsto (fun n : ℕ => T / (n + 1 : ℕ)) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)
      exact this
    have hmem : ∀ (n : ℕ) (τ : ℝ), τ ∈ Ioc 0 T →
        ce (T / (n + 1 : ℕ)) τ ∈ Icc 0 T ∧
          ce (T / (n + 1 : ℕ)) τ - T / (n + 1 : ℕ) ∈ Icc 0 T := by
      intro n τ hτ
      have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hh0 : 0 < T / (n + 1 : ℕ) := by positivity
      obtain ⟨b1, b2⟩ := ce_bounds hh0 hτ.1.le
      have b3 : ce (T / (n + 1 : ℕ)) τ ≤ T := by
        have : (⌈τ / (T / (n + 1 : ℕ))⌉₊ : ℝ) ≤ (n + 1 : ℕ) := by
          have h5 : ⌈τ / (T / (n + 1 : ℕ))⌉₊ ≤ n + 1 := by
            rw [Nat.ceil_le, div_div_eq_mul_div, div_le_iff₀ hT, mul_comm]
            exact mul_le_mul_of_nonneg_left hτ.2 hn.le
          exact_mod_cast h5
        calc ce (T / (n + 1 : ℕ)) τ ≤ ((n + 1 : ℕ) : ℝ) * (T / (n + 1 : ℕ)) :=
              mul_le_mul_of_nonneg_right this hh0.le
          _ = T := by field_simp
      have b4 : T / (n + 1 : ℕ) ≤ ce (T / (n + 1 : ℕ)) τ := by
        have h6 : 1 ≤ ⌈τ / (T / (n + 1 : ℕ))⌉₊ := Nat.one_le_ceil_iff.2 (div_pos hτ.1 hh0)
        calc T / (n + 1 : ℕ) = 1 * (T / (n + 1 : ℕ)) := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h6) hh0.le
      exact ⟨⟨hτ.1.le.trans b1, b3⟩, sub_nonneg.2 b4, by linarith⟩
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B + B)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      intervalIntegrable_const (Eventually.of_forall fun τ hτ => ?_)
    · rw [uIoc_of_le hT.le]; exact (hpart n).1.1.aestronglyMeasurable
    · refine Eventually.of_forall fun τ hτ => ?_
      rw [uIoc_of_le hT.le] at hτ
      obtain ⟨m1, m2⟩ := hmem n τ hτ
      have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2⟩
      rw [hF]
      refine (norm_add_le _ _).trans (add_le_add (bR τ hτ' _ (hz _ m1)) ?_)
      rw [RCLike.norm_conj]; exact bQ τ hτ' _ (hy _ m2)
    · rw [uIoc_of_le hT.le] at hτ
      have hτ' : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2⟩
      have c1 : Tendsto (fun n : ℕ => ce (T / (n + 1 : ℕ)) τ) atTop (𝓝 τ) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by have := (tendsto_const_nhds (x := τ)).add hhn; rwa [add_zero] at this)
          (fun n => ?_) (fun n => ?_)
        · exact (ce_bounds (by positivity) hτ.1.le).1
        · exact (ce_bounds (by positivity) hτ.1.le).2
      have c2 : Tendsto (fun n : ℕ => ce (T / (n + 1 : ℕ)) τ - T / (n + 1 : ℕ)) atTop (𝓝 τ) := by
        simpa using c1.sub hhn
      have d1 := (cR τ hτ').comp (tendsto_nhdsWithin_iff.2
        ⟨c1, Eventually.of_forall fun n => (hmem n τ hτ).1⟩)
      have d2 := (cQ τ hτ').comp (tendsto_nhdsWithin_iff.2
        ⟨c2, Eventually.of_forall fun n => (hmem n τ hτ).2⟩)
      rw [hF]
      exact d1.add ((Complex.continuous_conj.tendsto _).comp d2)
  have hconst : Tendsto (fun n => ∫ τ in (0 : ℝ)..T, F n τ) atTop
      (𝓝 (inner ℂ (z T) (y T) - inner ℂ (z 0) (y 0))) := by
    refine tendsto_const_nhds.congr fun n => (hpart n).2
  exact tendsto_nhds_unique hconst hlim

end ReyesMath.GC03
