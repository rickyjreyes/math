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

/-- A spectral deviation bound for a projected zero. D is the size of the
difference set, e bounds each intensity coefficient error and k bounds the tail. -/
theorem projected_cost (D e k f : ℝ) (hd : 0 < D) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hf : 0 ≤ f) (hu : 1 ≤ D*e*Real.sqrt f + k*f) :
    1 ≤ (D*e + k + 1)^2 * f := by
  have hs := Real.sq_sqrt hf
  have hn := Real.sqrt_nonneg f
  have hde := mul_nonneg hd.le he
  have h1 : 1 ≤ (D*e+k+1)*Real.sqrt f := by
    by_cases h : Real.sqrt f ≤ 1
    · have h2 : f ≤ Real.sqrt f := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 hk]
    · nlinarith [mul_nonneg hde hn, mul_nonneg hk hn]
  calc
    1 ≤ ((D*e+k+1)*Real.sqrt f)^2 := by nlinarith
    _ = _ := by rw [mul_pow, hs]

/-- Equality of projected intensities is forced along every continuous reversal. -/
theorem crossing (x y : ℝ → ℝ) (hx : Continuous x) (hy : Continuous y)
    (ha : x 0 ≤ y 0) (hb : y 1 ≤ x 1) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, x t = y t := by
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    (hx.sub hy).continuousOn (show (0:ℝ) ∈ Set.Icc (x 0-y 0) (x 1-y 1) from
      ⟨sub_nonpos.mpr ha,sub_nonneg.mpr hb⟩)
  exact ⟨t,ht,sub_eq_zero.mp he⟩

/-- At a balanced crossing a is the common modulus, u,v the real components
of the two third harmonics after rephasing. The rest of the spectrum and the
quartic convex remainder are dropped before this algebraic estimate. -/
theorem crossing_cost (a u v : ℝ) (ha : a^2 ≤ 1) :
    33/200 ≤ 1/6 + 3*(a^2-1/3)^2 + 63*(u^2+v^2) + 2*a^3*(u+v) := by
  have h : 0 ≤ (1-a^2)*(a^2-1/3)^2 :=
    mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg _)
  have h1 : 33/200 ≤ 1/6 + 3*(a^2-1/3)^2 - 2*a^6/63 := by
    nlinarith [sq_nonneg (a^2-1/3), sq_nonneg (a^2-1/3-1/189)]
  nlinarith [sq_nonneg (63*u+a^3), sq_nonneg (63*v+a^3)]

/-- A dyadic block bound for the critical and supercritical dimensions.
The analytic estimate is E_N ≤ C times the mean squared block cost. -/
theorem block_bound (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hn : 0 < N) :
    (∑ j ∈ Finset.range N, ((2:ℝ)^j)^4/((2:ℝ)^j)^d) / (N:ℝ)^2 ≤ 1/(N:ℝ) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hs : (∑ j ∈ Finset.range N, ((2:ℝ)^j)^4/((2:ℝ)^j)^d) ≤ (N:ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range N, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        apply (div_le_iff₀ (by positivity : 0 < ((2:ℝ)^j)^d)).2
        rw [one_mul]
        exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hd
      _ = (N:ℝ) := by simp
  rw [div_le_div_iff₀ (by positivity) hn']
  nlinarith [mul_le_mul_of_nonneg_right hs hn'.le]

/-- The coefficient list is ordered as (i,j,k,integer numerator). -/
def coeffs : List (ℤ × ℤ × ℤ × ℤ) := [
  (-3, 0, 0, -33),
  (-2, -1, 0, -12),
  (-2, 0, -1, -12),
  (-2, 0, 0, -103),
  (-2, 0, 1, -12),
  (-2, 1, 0, -12),
  (-1, -1, -1, -9),
  (-1, -1, 0, -36),
  (-1, -1, 1, -9),
  (-1, 0, -1, -36),
  (-1, 0, 0, -4837),
  (-1, 0, 1, -36),
  (-1, 1, -1, -9),
  (-1, 1, 0, -36),
  (-1, 1, 1, -9),
  (0, -1, -1, -11),
  (0, -1, 0, -65),
  (0, -1, 1, -11),
  (0, 0, -1, -65),
  (0, 0, 0, -858),
  (0, 0, 1, -65),
  (0, 1, -1, -11),
  (0, 1, 0, -65),
  (0, 1, 1, -11),
  (1, -1, -1, -9),
  (1, -1, 0, -36),
  (1, -1, 1, -9),
  (1, 0, -1, -36),
  (1, 0, 0, 6652),
  (1, 0, 1, -36),
  (1, 1, -1, -9),
  (1, 1, 0, -36),
  (1, 1, 1, -9),
  (2, -1, 0, -12),
  (2, 0, -1, -12),
  (2, 0, 0, -85),
  (2, 0, 1, -12),
  (2, 1, 0, -12),
  (3, 0, 0, 24)]

def base : ℤ := 10^20
def packPoly (s : ℤ) : ℤ := (coeffs.map fun (i,j,k,c) =>
  c * base ^ (81 + s*(i+13*j+65*k)).toNat).sum
def center : ℤ :=
  (((packPoly 1 * packPoly (-1) - 10^8 * base^162)^2 + base^324 / 2) /
    base^324) % base
def kinetic : ℤ := (coeffs.map fun (i,j,k,c) => (i^2+4*j^2+4*k^2-1)^2*c^2).sum

set_option maxHeartbeats 4000000 in
theorem witness_data :
    (coeffs.map fun (_,_,_,c) => c).sum = 0 ∧
    ((coeffs.map fun (_,_,_,c) => |c|).sum ^ 2 + 10^8)^2 < base / 2 ∧
    (2*10^8*kinetic + center)*625000000000000 =
      103074208695053*(2*10^16) ∧
    (103074208695053:ℤ)*200 < 33*625000000000000 := by
  decide +kernel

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
#print axioms ReyesMath.WindingBarriers.projected_cost
#print axioms ReyesMath.WindingBarriers.crossing
#print axioms ReyesMath.WindingBarriers.crossing_cost
#print axioms ReyesMath.WindingBarriers.block_bound
#print axioms ReyesMath.WindingBarriers.witness_data
