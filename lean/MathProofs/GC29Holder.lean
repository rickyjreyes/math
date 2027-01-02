import MathProofs.GC27Minimal

/-!
# GC29: Hölder stability of the clipped spectral map

Coordinate 16 does not enter the observations.  Over a small closed ball of an eleven-dimensional
coordinate slice, where the observations are bi-Lipschitz, the compact sets
`slab g r = {p₀ + v + g(‖v‖) e₁₆ : ‖v‖ ≤ r}` are identifiable for every `g`, and the stability of the
reconstruction is that of `g`.

* `gc29_holder`: for every `α ∈ (0, 1]` there is a compact identifiable set on which the best
  Hölder exponent is exactly `α`.
* `gc29_none`: there is a compact identifiable set on which no Hölder estimate holds.

Identifiability of a compact set therefore never implies a Hölder estimate by itself, and no exponent
is excluded.  The case `α = 1` is the one of a
regular set, on which the inverse is Lipschitz.
-/

open Set Filter Topology
noncomputable section
namespace ReyesMath.GC29

open V18Forward GC26 GC27

/-- Observation space coordinates of the slice. -/
abbrev Slice := Fin 11 → ℝ

/-- The inclusion of the slice directions. -/
def incl : Slice →L[ℝ] Params :=
  ContinuousLinearMap.pi fun k => ∑ j, if selectedColumn j = k then
    (ContinuousLinearMap.proj j : Slice →L[ℝ] ℝ) else 0

theorem incl_selected (v : Slice) (j : Fin 11) : incl v (selectedColumn j) = v j := by
  simp only [incl, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [if_neg fun h => hi (selectedColumn_injective h)]
    rfl
  · simp

theorem incl_other {k : Fin 31} (hk : ∀ j, selectedColumn j ≠ k) (v : Slice) : incl v k = 0 := by
  simp only [incl, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [if_neg (hk j)]; rfl

theorem not_selected_16 : ∀ j, selectedColumn j ≠ 16 := by decide

theorem not_selected_extra : ∀ i j, selectedColumn j ≠ extraColumn i := by decide

theorem norm_incl (v : Slice) : ‖incl v‖ = ‖v‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun k => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
  · by_cases h : ∃ j, selectedColumn j = k
    · obtain ⟨j, rfl⟩ := h
      rw [incl_selected]; exact norm_le_pi_norm v j
    · push_neg at h
      rw [incl_other h, norm_zero]; exact norm_nonneg _
  · rw [← incl_selected v j]; exact norm_le_pi_norm (incl v) _

/-- The point of the slab over `v`. -/
def point (p₀ : Params) (g : ℝ → ℝ) (v : Slice) : Params :=
  Function.update (p₀ + incl v) 16 (g ‖v‖)

/-- The graph of `g(‖v‖)` in the invisible direction over the ball of radius `r`. -/
def slab (p₀ : Params) (g : ℝ → ℝ) (r : ℝ) : Set Params := point p₀ g '' Metric.closedBall 0 r

theorem observed_point (p₀ : Params) (g : ℝ → ℝ) (v : Slice) :
    observed (point p₀ g v) = observed (p₀ + incl v) := observed_update_quarkAmp _ _

theorem dist_point (p₀ : Params) (g : ℝ → ℝ) (v w : Slice) :
    ‖point p₀ g v - point p₀ g w‖ = max ‖v - w‖ |g ‖v‖ - g ‖w‖| := by
  have h0 : ∀ k, k ≠ 16 → (point p₀ g v - point p₀ g w) k = incl (v - w) k := fun k hk => by
    simp [point, Function.update_of_ne hk]
  have h1 : (point p₀ g v - point p₀ g w) 16 = g ‖v‖ - g ‖w‖ := by simp [point]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun k => ?_)
    (max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_) ?_)
  · by_cases hk : k = 16
    · rw [hk, h1]; exact le_max_right _ _
    · rw [h0 k hk]
      exact (norm_le_pi_norm _ k).trans (by rw [norm_incl]; exact le_max_left _ _)
  · rw [← incl_selected (v - w) j, ← h0 _ (not_selected_16 j)]
    exact norm_le_pi_norm _ _
  · rw [← h1]; exact norm_le_pi_norm (point p₀ g v - point p₀ g w) 16

theorem isCompact_slab (p₀ : Params) {g : ℝ → ℝ} {r : ℝ} (hg : ContinuousOn g (Icc 0 r)) :
    IsCompact (slab p₀ g r) := by
  refine (isCompact_closedBall _ _).image_of_continuousOn ?_
  have h1 : ContinuousOn (fun v : Slice => g ‖v‖) (Metric.closedBall 0 r) :=
    hg.comp continuous_norm.continuousOn fun v hv => ⟨norm_nonneg _, by simpa using hv⟩
  have h2 : ContinuousOn (fun v : Slice => p₀ + incl v) (Metric.closedBall 0 r) := by fun_prop
  refine continuousOn_pi.2 fun k => ?_
  by_cases hk : k = 16
  · subst hk
    refine h1.congr fun v _ => ?_
    simp [point]
  · refine ((continuous_apply k).comp_continuousOn h2).congr fun v _ => ?_
    simp [point, Function.update_of_ne hk]

/-- The observations have full rank in the slice directions at a published parameter vector. -/
theorem exists_base : ∃ p₀ : Params, ContDiffAt ℝ 1 observed p₀ ∧
    Function.Injective ((fderiv ℝ observed p₀).comp incl) := by
  have hex : ∃ p₀ : Params, ContDiffAt ℝ 1 observed p₀ ∧ ContDiffAt ℝ 1 augmented p₀ ∧
      Function.Injective (fderiv ℝ augmented p₀) :=
    ⟨frozen 0 5, contDiffAt_observed_frozen 0 le_rfl, contDiffAt_augmented 0 le_rfl,
      augmented_fderiv_injective 0 le_rfl⟩
  obtain ⟨p₀, hc, hca, hinj⟩ := hex
  have hdaug := (hca.differentiableAt le_rfl).hasFDerivAt
  have hdobs := (hc.differentiableAt le_rfl).hasFDerivAt
  refine ⟨p₀, hc, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hcomp : ∀ (i : Fin 11 ⊕ Fin 20) (T : Params →L[ℝ] ℝ),
      HasFDerivAt (fun p => augmented p i) T p₀ → T (incl v) = 0 →
        fderiv ℝ augmented p₀ (incl v) i = 0 := by
    intro i T hT h0
    rw [hT.unique ((hasFDerivAt_pi'.1 hdaug) i)] at h0
    exact h0
  have h1 : fderiv ℝ augmented p₀ (incl v) = 0 := by
    funext i
    rcases i with i | i
    · exact hcomp _ ((ContinuousLinearMap.proj i).comp (fderiv ℝ observed p₀))
        ((hasFDerivAt_pi'.1 hdobs) i) (congrFun hv i)
    · exact hcomp _ (ContinuousLinearMap.proj (extraColumn i)) (hasFDerivAt_apply _ p₀)
        (incl_other (not_selected_extra i) v)
  have h5 : incl v = 0 := hinj (h1.trans (map_zero _).symm)
  rw [← norm_eq_zero, ← norm_incl, h5, norm_zero]

/-- A `C¹` map whose derivative is injective on the slice directions is bi-Lipschitz on a small ball
of the slice. -/
theorem biLipschitz_general {F : Params → Fin 11 → ℝ} {p₀ : Params} (hc : ContDiffAt ℝ 1 F p₀)
    (hinj : Function.Injective ((fderiv ℝ F p₀).comp incl)) : ∃ r c L : ℝ, 0 < r ∧ r < 1 ∧ 0 < c ∧
    0 < L ∧ ∀ v ∈ Metric.closedBall (0 : Slice) r, ∀ w ∈ Metric.closedBall (0 : Slice) r,
      c * ‖v - w‖ ≤ ‖F (p₀ + incl v) - F (p₀ + incl w)‖ ∧
      ‖F (p₀ + incl v) - F (p₀ + incl w)‖ ≤ L * ‖v - w‖ := by
  obtain ⟨A, hA⟩ : ∃ A : Slice →L[ℝ] (Fin 11 → ℝ), A = (fderiv ℝ F p₀).comp incl := ⟨_, rfl⟩
  have hAinj : Function.Injective A := hA ▸ hinj
  obtain ⟨K, hK, hAL⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hAinj)
  have hKr : (0 : ℝ) < K := hK
  have hs : HasStrictFDerivAt (fun v : Slice => F (p₀ + incl v)) A 0 := by
    have h1 : HasStrictFDerivAt (fun v : Slice => p₀ + incl v) incl 0 :=
      incl.hasStrictFDerivAt.const_add p₀
    have h2 : HasStrictFDerivAt F (fderiv ℝ F p₀) (p₀ + incl 0) := by
      rw [map_zero, add_zero]; exact hc.hasStrictFDerivAt le_rfl
    rw [hA]
    exact h2.comp 0 h1
  obtain ⟨G, hG⟩ : ∃ G : Slice → Fin 11 → ℝ, G = fun v => F (p₀ + incl v) := ⟨_, rfl⟩
  have hGv : ∀ v, F (p₀ + incl v) = G v := fun v => (congrFun hG v).symm
  rw [← hG] at hs
  simp only [hGv]
  have hlo := hs.isLittleO.def (c := 1 / (2 * K)) (by positivity)
  rw [nhds_prod_eq] at hlo
  obtain ⟨U, hU, h⟩ := Filter.mem_prod_self_iff.1 hlo
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hr0 : 0 < min (ρ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  refine ⟨min (ρ / 2) (1 / 2), 1 / (2 * K), ‖A‖ + 1 / (2 * K), hr0,
    (min_le_right _ _).trans_lt (by norm_num), by positivity, by positivity, fun v hv w hw => ?_⟩
  have hsub : Metric.closedBall (0 : Slice) (min (ρ / 2) (1 / 2)) ⊆ U :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))).trans hball
  have h1 : ‖G v - G w - A (v - w)‖ ≤
      1 / (2 * K) * ‖v - w‖ := h (mk_mem_prod (hsub hv) (hsub hw))
  have h2 : ‖v - w‖ ≤ K * ‖A (v - w)‖ := by
    have := hAL.le_mul_dist v w
    rw [dist_eq_norm, dist_eq_norm] at this
    rw [map_sub]; exact this
  have h3 : 1 / K * ‖v - w‖ ≤ ‖A (v - w)‖ := by
    rw [one_div, inv_mul_le_iff₀ hKr]; exact h2
  have h4 := norm_sub_norm_le (A (v - w)) (G v - G w)
  rw [norm_sub_rev (A (v - w)) (G v - G w)] at h4
  have h5 := norm_sub_norm_le (G v - G w) (A (v - w))
  have h6 : 1 / K * ‖v - w‖ = 2 * (1 / (2 * K) * ‖v - w‖) := by field_simp
  have h7 := A.le_opNorm (v - w)
  constructor
  · linarith
  · rw [add_mul]; linarith

/-- On a small ball of the slice the observations are bi-Lipschitz. -/
theorem exists_biLipschitz : ∃ (p₀ : Params) (r c L : ℝ), 0 < r ∧ r < 1 ∧ 0 < c ∧ 0 < L ∧
    ∀ v ∈ Metric.closedBall (0 : Slice) r, ∀ w ∈ Metric.closedBall (0 : Slice) r,
      c * ‖v - w‖ ≤ ‖observed (p₀ + incl v) - observed (p₀ + incl w)‖ ∧
      ‖observed (p₀ + incl v) - observed (p₀ + incl w)‖ ≤ L * ‖v - w‖ := by
  obtain ⟨p₀, hc, hinj⟩ := exists_base
  exact ⟨p₀, biLipschitz_general hc hinj⟩

/-- The Hölder estimate `‖θ - θ'‖ ≤ C ‖F θ - F θ'‖^α` on `K`. -/
def Holder (K : Set Params) (C α : ℝ) : Prop :=
  ∀ p ∈ K, ∀ q ∈ K, ‖p - q‖ ≤ C * ‖observed p - observed q‖ ^ α

theorem injOn_slab {p₀ : Params} {r c : ℝ} (hc : 0 < c) (g : ℝ → ℝ)
    (h : ∀ v ∈ Metric.closedBall (0 : Slice) r, ∀ w ∈ Metric.closedBall (0 : Slice) r,
      c * ‖v - w‖ ≤ ‖observed (p₀ + incl v) - observed (p₀ + incl w)‖) :
    InjOn observed (slab p₀ g r) := by
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ he
  rw [observed_point, observed_point] at he
  have h1 := h v hv w hw
  rw [he, sub_self, norm_zero] at h1
  have h2 : ‖v - w‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (v - w)]) (norm_nonneg _)
  rw [sub_eq_zero.1 (norm_eq_zero.1 h2)]

/-- A Hölder estimate on a slab forces `g(s) ≤ C' s^α` near `0`. -/
theorem holder_growth {p₀ : Params} {r L : ℝ} (hr : 0 < r) (hL : 0 < L) {g : ℝ → ℝ}
    (h : ∀ v ∈ Metric.closedBall (0 : Slice) r, ∀ w ∈ Metric.closedBall (0 : Slice) r,
      ‖observed (p₀ + incl v) - observed (p₀ + incl w)‖ ≤ L * ‖v - w‖) {C α : ℝ} (hα : 0 < α)
    (hH : Holder (slab p₀ g r) C α) {s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    max s |g s - g 0| ≤ |C| * L ^ α * s ^ α := by
  obtain ⟨v, hv⟩ : ∃ v : Slice, ‖v‖ = s := by
    refine ⟨fun _ => s, ?_⟩
    rw [pi_norm_const, Real.norm_eq_abs, abs_of_nonneg hs]
  have hvb : v ∈ Metric.closedBall (0 : Slice) r := by simpa [hv] using hsr
  have h0b : (0 : Slice) ∈ Metric.closedBall (0 : Slice) r := by simpa using hr.le
  have h1 := hH _ ⟨v, hvb, rfl⟩ _ ⟨0, h0b, rfl⟩
  rw [dist_point, observed_point, observed_point, sub_zero, hv, norm_zero] at h1
  have h2 := h v hvb 0 h0b
  rw [sub_zero, hv] at h2
  calc max s |g s - g 0| ≤ _ := h1
    _ ≤ |C| * (L * s) ^ α := by
        refine mul_le_mul (le_abs_self C) (Real.rpow_le_rpow (norm_nonneg _) h2 hα.le)
          (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg C)
    _ = _ := by rw [Real.mul_rpow hL.le hs, mul_assoc]

theorem not_le_rpow {C a : ℝ} {b : ℝ} (hab : a < b) {r : ℝ} (hr : 0 < r)
    (h : ∀ s, 0 < s → s ≤ r → s ^ a ≤ C * s ^ b) : False := by
  have h1 : Tendsto (fun s : ℝ => C * s ^ (b - a)) (𝓝[>] 0) (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have := (Real.continuousAt_rpow_const (0 : ℝ) (b - a) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, (1 : ℝ) ≤ C * s ^ (b - a) := by
    filter_upwards [Ioc_mem_nhdsGT hr] with s hs
    have hs0 : 0 < s ^ a := Real.rpow_pos_of_pos hs.1 _
    have h3 := h s hs.1 hs.2
    rw [Real.rpow_sub hs.1, ← mul_div_assoc, le_div_iff₀ hs0, one_mul]
    exact h3
  have h3 := ge_of_tendsto h1 h2
  rw [mul_zero] at h3
  linarith

/-- **Every exponent occurs.** For each `α ∈ (0, 1]` there is a compact set on which the clipped
spectral map is injective, satisfies the Hölder estimate with exponent `α`, and satisfies none with a
larger exponent. -/
theorem gc29_holder {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) : ∃ K : Set Params, IsCompact K ∧
    InjOn observed K ∧ (∃ C > 0, Holder K C α) ∧ ∀ α' > α, ∀ C, ¬ Holder K C α' := by
  obtain ⟨p₀, r, c, L, hr, hr1, hc, hL, h⟩ := exists_biLipschitz
  have hg : Continuous fun s : ℝ => |s| ^ α := continuous_abs.rpow_const fun _ => Or.inr hα.le
  refine ⟨slab p₀ (fun s => |s| ^ α) r, isCompact_slab p₀ hg.continuousOn,
    injOn_slab hc _ fun v hv w hw => (h v hv w hw).1, ⟨(1 / c * 1) ^ α * 2 ^ (1 : ℝ), by positivity,
      ?_⟩, fun α' hα' C hH => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [dist_point, observed_point, observed_point]
    obtain ⟨D, hD⟩ : ∃ D, D = ‖observed (p₀ + incl v) - observed (p₀ + incl w)‖ := ⟨_, rfl⟩
    have h1 := (h v hv w hw).1
    rw [← hD] at h1 ⊢
    have hv1 : ‖v‖ ≤ r := by simpa using hv
    have hw1 : ‖w‖ ≤ r := by simpa using hw
    have hD0 : 0 ≤ D := by rw [hD]; exact norm_nonneg _
    have hvw2 : ‖v - w‖ ≤ 2 := (norm_sub_le v w).trans (by linarith)
    have hpow : ‖v - w‖ ^ α ≤ (1 / c * 1) ^ α * D ^ α := by
      rw [mul_one, ← Real.mul_rpow (by positivity) hD0]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hα.le
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]; linarith
    have hlin : ‖v - w‖ ≤ 2 * ‖v - w‖ ^ α := by
      have h3 : ‖v - w‖ / 2 ≤ (‖v - w‖ / 2) ^ α := by
        rcases (norm_nonneg (v - w)).lt_or_eq with hp | hp
        · have := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < ‖v - w‖ / 2)
            (by linarith) hα1
          rwa [Real.rpow_one] at this
        · rw [← hp]; simp [Real.zero_rpow hα.ne']
      have h4 : (‖v - w‖ / 2) ^ α ≤ ‖v - w‖ ^ α :=
        Real.rpow_le_rpow (by positivity) (by linarith [norm_nonneg (v - w)]) hα.le
      linarith
    have hgd : |(|‖v‖| ^ α - |‖w‖| ^ α)| ≤ ‖v - w‖ ^ α := by
      rw [abs_norm, abs_norm]
      have key : ∀ a b : Slice, ‖a‖ ^ α ≤ ‖b‖ ^ α + ‖a - b‖ ^ α := fun a b => by
        refine (Real.rpow_le_rpow (norm_nonneg a) (?_ : ‖a‖ ≤ ‖b‖ + ‖a - b‖) hα.le).trans
          (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hα.le hα1)
        linarith [norm_sub_norm_le a b]
      rw [abs_le]
      have h5 := key v w
      have h6 := key w v
      rw [norm_sub_rev w v] at h6
      constructor <;> linarith
    have hnn : 0 ≤ ‖v - w‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    calc max ‖v - w‖ _ ≤ 2 * ‖v - w‖ ^ α := max_le hlin (by linarith)
      _ ≤ 2 * ((1 / c * 1) ^ α * D ^ α) := by gcongr
      _ = _ := by rw [Real.rpow_one]; ring
  · refine not_le_rpow hα' hr (C := |C| * L ^ α') fun s hs hsr => ?_
    have h1 := holder_growth hr hL (fun v hv w hw => (h v hv w hw).2) (hα.trans hα') hH hs.le hsr
    have h2 := (le_max_right _ _).trans h1
    simp only [abs_zero, Real.zero_rpow hα.ne', sub_zero, abs_of_pos hs] at h2
    rwa [abs_of_nonneg (Real.rpow_nonneg hs.le _)] at h2

/-- **No uniform estimate in general.** There is a compact set on which the clipped spectral map is
injective but satisfies no Hölder estimate. -/
theorem gc29_none : ∃ K : Set Params, IsCompact K ∧ InjOn observed K ∧
    ∀ α > 0, ∀ C, ¬ Holder K C α := by
  obtain ⟨p₀, r, c, L, hr, hr1, hc, hL, h⟩ := exists_biLipschitz
  have hlog : Tendsto (fun s : ℝ => (Real.log s)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have hg : ContinuousOn (fun s : ℝ => (Real.log s)⁻¹) (Icc 0 r) := by
    intro s hs
    rcases hs.1.lt_or_eq with hs0 | hs0
    · refine ((Real.continuousAt_log hs0.ne').inv₀ ?_).continuousWithinAt
      exact (Real.log_neg hs0 (hs.2.trans_lt hr1)).ne
    · subst hs0
      have h1 : ContinuousWithinAt (fun s : ℝ => (Real.log s)⁻¹) (Ioi 0) 0 := by
        have : (Real.log (0 : ℝ))⁻¹ = 0 := by simp
        rw [ContinuousWithinAt, this]
        exact hlog
      exact (continuousWithinAt_insert_self.2 h1).mono fun x hx => by
        rcases hx.1.lt_or_eq with h | h
        · exact Or.inr h
        · exact Or.inl h.symm
  refine ⟨slab p₀ (fun s => (Real.log s)⁻¹) r, isCompact_slab p₀ hg,
    injOn_slab hc _ fun v hv w hw => (h v hv w hw).1, fun α hα C hH => ?_⟩
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, (1 : ℝ) ≤ |C| * L ^ α * -(Real.log s * s ^ α) := by
    filter_upwards [Ioc_mem_nhdsGT hr] with s hs
    have h2 := (le_max_right _ _).trans
      (holder_growth hr hL (fun v hv w hw => (h v hv w hw).2) hα hH hs.1.le hs.2)
    have hneg := Real.log_neg hs.1 (hs.2.trans_lt hr1)
    simp only [Real.log_zero, inv_zero, sub_zero, abs_inv, abs_of_neg hneg] at h2
    rw [inv_le_iff_one_le_mul₀ (by linarith)] at h2
    linarith
  have h2 : Tendsto (fun s : ℝ => |C| * L ^ α * -(Real.log s * s ^ α)) (𝓝[>] 0)
      (𝓝 (|C| * L ^ α * -0)) := ((tendsto_log_mul_rpow_nhdsGT_zero hα).neg).const_mul _
  have h3 := ge_of_tendsto h2 h1
  rw [neg_zero, mul_zero] at h3
  linarith

/-- **GC29.** -/
theorem gc29 : (∀ α : ℝ, 0 < α → α ≤ 1 → ∃ K : Set Params, IsCompact K ∧ InjOn observed K ∧
      (∃ C > 0, Holder K C α) ∧ ∀ α' > α, ∀ C, ¬ Holder K C α') ∧
    ∃ K : Set Params, IsCompact K ∧ InjOn observed K ∧ ∀ α > 0, ∀ C, ¬ Holder K C α :=
  ⟨fun _ h h1 => gc29_holder h h1, gc29_none⟩

end ReyesMath.GC29
