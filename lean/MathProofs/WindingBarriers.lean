import Mathlib

/- Algebra uses integrated moments, with all analytic hypotheses made explicit.
The topology section works on a compact bad sublevel and a connected time domain. -/
namespace ReyesMath.WindingBarriers

theorem mass_bound (D μ μc β V M T P : ℝ)
    (hV : 0 < V) (hb : 0 < β) (hs : μc * M ≤ T)
    (hc : M^2 ≤ V * P) (hD : D = 2 * (μ*M - T - β*P)) :
    D ≤ 2*(μ-μc)*M - 2*β/V*M^2 := by
  rw [hD]
  have h : M^2/V ≤ P := (div_le_iff₀ hV).2 (by simpa [mul_comm] using hc)
  have hh := mul_le_mul_of_nonneg_left h hb.le
  rw [show 2*β/V*M^2 = 2*(β*(M^2/V)) by ring]
  linarith

theorem excess (T P M V μ μc β r : ℝ) (h : μ = μc + β*r) :
    T - μ*M + β/2*P + V*β*r^2/2 =
      T - μc*M + β/2*(P-2*r*M+V*r^2) := by
  rw [h]
  ring

theorem ground_bound (T P M V μ μc β r : ℝ) (h : μ = μc + β*r)
    (hb : 0 < β) (hs : μc*M ≤ T) (hp : 0 ≤ P-2*r*M+V*r^2) :
    -(V*β*r^2/2) ≤ T - μ*M + β/2*P := by
  have hq := mul_nonneg (half_pos hb).le hp
  linarith [excess T P M V μ μc β r h]

theorem two_mode (a b : ℝ) :
    ((a^2+b^2-1)^2 + 2*a^2*b^2)/2 =
    (a^4+b^4+4*a^2*b^2-2*a^2-2*b^2+1)/2 := by ring

theorem segment (s : ℝ) :
    (((1-s)^2+s^2-1)^2+2*(1-s)^2*s^2)/2 = 3*(s*(1-s))^2 := by ring

theorem peak (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    3*(s*(1-s))^2 ≤ 3/16 := by
  have ha : 0 ≤ s*(1-s) := mul_nonneg h0 (sub_nonneg.mpr h1)
  have hb : s*(1-s) ≤ 1/4 := by nlinarith [sq_nonneg (s-1/2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (add_nonneg ha (by norm_num : (0:ℝ) ≤ 1/4))]

theorem saddle (a : ℝ) :
    1/6 ≤ ((2*a^2-1)^2+2*a^4)/2 := by
  nlinarith [sq_nonneg (3*a^2-1)]

theorem optimized (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1/4) :
    x/(1+2*x) ≤ 1/6 := by
  apply (div_le_iff₀ (by linarith : 0 < 1+2*x)).2
  linarith

theorem compact_gap {X : Type*} [TopologicalSpace X] (S : Set X) (E : X → ℝ)
    (hc : IsCompact S) (hn : S.Nonempty) (he : ContinuousOn E S)
    (hp : ∀ x ∈ S, 0 < E x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, c ≤ E x := by
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn hn he
  exact ⟨E z, hp z hz, fun x hx => hm hx⟩

theorem descent_exclusion {X I : Type*} (A : I → X) (E : X → ℝ) (bad : Set X)
    (c : ℝ) (t₀ : I) (hgap : ∀ x ∈ bad, c ≤ E x) (h0 : E (A t₀) < c)
    (hd : ∀ t, E (A t) ≤ E (A t₀)) : ∀ t, A t ∉ bad := by
  intro t ht
  exact (not_le.mpr (lt_of_le_of_lt (hd t) h0)) (hgap _ ht)

theorem protected_label {X I : Type*} [TopologicalSpace I] [PreconnectedSpace I]
    (A : I → X) (E : X → ℝ) (bad : Set X) (label : X → ℤ)
    (c : ℝ) (t₀ : I) (hgap : ∀ x ∈ bad, c ≤ E x) (h0 : E (A t₀) < c)
    (hd : ∀ t, E (A t) ≤ E (A t₀))
    (hl : (∀ t, A t ∉ bad) → Continuous (fun t => label (A t))) :
    ∀ t, label (A t) = label (A t₀) := by
  have h := hl (descent_exclusion A E bad c t₀ hgap h0 hd)
  let U : Set I := (fun t => label (A t)) ⁻¹' {label (A t₀)}
  have ho : IsOpen U := (isOpen_discrete _).preimage h
  have hc : IsClosed U := isClosed_singleton.preimage h
  intro t
  by_contra ht
  have hu : (Set.univ : Set I) ⊆ U ∪ Uᶜ := by simp
  obtain ⟨y, _, hy, hny⟩ := isPreconnected_univ U Uᶜ ho hc.isOpen_compl hu
    ⟨t₀, Set.mem_univ _, rfl⟩ ⟨t, Set.mem_univ _, ht⟩
  exact hny hy

theorem defect_scaling (K G P t : ℝ) (hK : 0 ≤ K) (hG : 0 ≤ G) (hP : 0 ≤ P)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : t*K+t^3*P ≤ K+P+G := by
  have ht3 : t^3 ≤ 1 := pow_le_one₀ ht ht1
  nlinarith [mul_le_mul_of_nonneg_right ht1 hK, mul_le_mul_of_nonneg_right ht3 hP]

end ReyesMath.WindingBarriers
#print axioms ReyesMath.WindingBarriers.mass_bound
#print axioms ReyesMath.WindingBarriers.excess
#print axioms ReyesMath.WindingBarriers.ground_bound
#print axioms ReyesMath.WindingBarriers.two_mode
#print axioms ReyesMath.WindingBarriers.segment
#print axioms ReyesMath.WindingBarriers.peak
#print axioms ReyesMath.WindingBarriers.saddle
#print axioms ReyesMath.WindingBarriers.optimized
#print axioms ReyesMath.WindingBarriers.compact_gap
#print axioms ReyesMath.WindingBarriers.descent_exclusion
#print axioms ReyesMath.WindingBarriers.protected_label
#print axioms ReyesMath.WindingBarriers.defect_scaling
