import MathProofs.FourierLeakageWellPosed

/-!
# GC13: no universal bound controls interband transfer

For the cubic–quintic fourth-order Schrödinger equation on `𝕋^d` (`d ≥ 1`, `γ ≠ 0`) and every
finite nonempty band `B`, no function `F` with `F(T, M, 0) = 0` bounds the energy transferred into
`B` in terms of the time, the size of the datum and the initial energy in `B`.
-/

open Filter Topology Set
namespace ReyesMath.GC13
open FourierLeakage

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- Energy in the band `B`. -/
noncomputable def bandEnergy (B : Finset (Fin d → ℤ)) (f : Rd → ℂ) : ℝ := ∑ n ∈ B, ‖coeff f n‖ ^ 2

/-- The `H²(𝕋^d)` norm in Fourier coordinates. -/
noncomputable def normH2 (f : Rd → ℂ) : ℝ := Real.sqrt (∑' n, (1 + nsq n) ^ 2 * ‖coeff f n‖ ^ 2)

/-- For every nonempty finite band there is a classical solution with no initial energy in the band
and positive energy in the band at all small nonzero times. -/
theorem exists_transfer [NeZero d] {κ β γ : ℝ} (hγ : γ ≠ 0) {B : Finset (Fin d → ℤ)}
    (hB : B.Nonempty) : ∃ τ > 0, ∃ u : ℝ → Rd → ℂ, IsClassicalSolution κ β γ τ u ∧
      bandEnergy B (u 0) = 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < bandEnergy B (u t) := by
  obtain ⟨r, hr⟩ := hB
  obtain ⟨K, hK⟩ := (B.image fun b => |b 0 - r 0|).exists_le
  obtain ⟨v, hv⟩ : ∃ v : Fin d → ℤ, v = Pi.single 0 (|K| + 1) := ⟨_, rfl⟩
  have hv0 : v 0 = |K| + 1 := by rw [hv]; simp
  have hK0 : 0 ≤ |K| := abs_nonneg K
  have hKle : K ≤ |K| := le_abs_self K
  obtain ⟨p, hp⟩ : ∃ p, p = r - 2 • v := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = r - 3 • v := ⟨_, rfl⟩
  have hp0 : p 0 = r 0 - 2 * (|K| + 1) := by rw [hp]; simp [hv0]
  have hq0 : q 0 = r 0 - 3 * (|K| + 1) := by rw [hq]; simp [hv0]
  have hmem : ∀ b ∈ B, |b 0 - r 0| ≤ K := fun b hb => hK _ (Finset.mem_image_of_mem _ hb)
  have hpB : p ∉ B := fun h => by
    have := (abs_le.1 (hmem p h)).1
    omega
  have hqB : q ∉ B := fun h => by
    have := (abs_le.1 (hmem q h)).1
    omega
  have hlt : toLex q < toLex p := by
    refine Pi.toLex_strictMono (Pi.lt_def.2 ⟨fun j => ?_, 0, by rw [hp0, hq0]; linarith⟩)
    have hvj : 0 ≤ v j := by
      rw [hv]
      rcases eq_or_ne j 0 with rfl | hj
      · simp; linarith
      · simp [Pi.single_eq_of_ne hj]
    rw [hp, hq]
    have e2 : (2 • v) j = 2 * v j := by simp
    have e3 : (3 • v) j = 3 * v j := by simp
    rw [Pi.sub_apply, Pi.sub_apply, e2, e3]
    linarith
  have hpq : p ≠ q := fun h => (ne_of_gt hlt) (congrArg toLex h)
  have hT2 : 2 ≤ ({p, q} : Finset (Fin d → ℤ)).card := by rw [Finset.card_pair hpq]
  have hrpq : 3 • p - 2 • q = r := by rw [hp, hq]; module
  have hrT : r ∉ ({p, q} : Finset (Fin d → ℤ)) := by
    intro hm
    rcases Finset.mem_insert.1 hm with h | h
    · exact hpB (h ▸ hr)
    · exact hqB (Finset.mem_singleton.1 h ▸ hr)
  obtain ⟨τ, hτ, u, hu, hu0⟩ := exists_classical_solution κ β γ {p, q} (twoMode p q 1 1)
  have hcore := leakage_core hu hu0 hrT
  have hleak : leakFreq {p, q} (Finset.card_pos.1 (by omega)) = r := by
    rw [leakFreq, lexMax_pair hlt, lexMin_pair hlt, hrpq]
  have hN := coeff_nonlin_leak hT2 (twoMode p q 1 1) β γ
  rw [hleak, lexMax_pair hlt, lexMin_pair hlt] at hN
  simp only [twoMode, if_neg (Ne.symm hpq)] at hN
  rw [hN] at hcore
  refine ⟨τ, hτ, u, hu, ?_, ?_⟩
  · refine Finset.sum_eq_zero fun n hn => ?_
    rw [hu0, coeff_trig, if_neg]
    · simp
    · intro hm
      rcases Finset.mem_insert.1 hm with h | h
      · exact hpB (h ▸ hn)
      · exact hqB (Finset.mem_singleton.1 h ▸ hn)
  · filter_upwards [eventually_ne_zero_of_hasDerivAt hcore.2 hcore.1 (by simp [hγ])] with t ht
    refine Finset.sum_pos' (fun n _ => sq_nonneg _) ⟨r, hr, ?_⟩
    have := norm_pos_iff.2 ht
    positivity

/-- **GC13 (refuted).** For every pair of disjoint finite bands `A`, `B` with `B` nonempty there is
no function `F` with `F(T, M, 0) = 0` such that
`sup_{0 ≤ t ≤ T} Σ_{n∈B} |û_n(t)|² ≤ F(T, ‖u₀‖_{H²}, Σ_{n∈B} |û_n(0)|²)` for all solutions; the
`H²` norm may even be replaced by any other functional `N` of the datum. -/
theorem no_universal_bound [NeZero d] {κ β γ : ℝ} (hγ : γ ≠ 0) (A B : Finset (Fin d → ℤ))
    (_hAB : Disjoint A B) (hB : B.Nonempty) (N : (Rd → ℂ) → ℝ) :
    ¬ ∃ F : ℝ → ℝ → ℝ → ℝ, (∀ T M, F T M 0 = 0) ∧
      ∀ (τ : ℝ) (u : ℝ → Rd → ℂ), IsClassicalSolution κ β γ τ u → ∀ T, 0 ≤ T → T < τ →
        ∀ t ∈ Icc 0 T, bandEnergy B (u t) ≤ F T (N (u 0)) (bandEnergy B (u 0)) := by
  rintro ⟨F, hF0, hF⟩
  obtain ⟨τ, hτ, u, hu, h0, hpos⟩ := exists_transfer (κ := κ) (β := β) hγ hB
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < bandEnergy B (u t) :=
    hpos.filter_mono (nhdsWithin_mono _ fun t (ht : (0 : ℝ) < t) => ne_of_gt ht)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (τ / 2) := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  have := hF τ u hu (τ / 2) (by positivity) (by linarith) t ⟨ht2.1.le, ht2.2.le⟩
  rw [h0, hF0] at this
  linarith

/-- GC13 on `𝕋²` with the `H²` norm. -/
theorem no_universal_bound_T2 {κ β γ : ℝ} (hγ : γ ≠ 0) (A B : Finset (Fin 2 → ℤ))
    (hAB : Disjoint A B) (hB : B.Nonempty) :
    ¬ ∃ F : ℝ → ℝ → ℝ → ℝ, (∀ T M, F T M 0 = 0) ∧
      ∀ (τ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ), IsClassicalSolution κ β γ τ u →
        ∀ T, 0 ≤ T → T < τ → ∀ t ∈ Icc 0 T,
          bandEnergy B (u t) ≤ F T (normH2 (u 0)) (bandEnergy B (u 0)) :=
  no_universal_bound hγ A B hAB hB normH2

end ReyesMath.GC13
