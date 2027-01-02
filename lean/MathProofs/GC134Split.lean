import MathProofs.GC134Cut

/-!
# GC134: the splitting inequality
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ReyesMath.GC134
open Sobolev Sobolev.H2 StrictBinding GC47 GC18 GC37

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- The transition region: the strip `s ≤ x_i ≤ s + 1` inside a ball, and the outside of the ball. -/
def Bset (i : Fin 2) (s : ℝ) (n : ℕ) : Set R2 := {x | s ≤ x i ∧ x i ≤ s + 1 ∧ ‖x‖ ≤ n + 1} ∪ {x | (n : ℝ) + 1 ≤ ‖x‖}

theorem continuous_coord (i : Fin 2) : Continuous fun x : R2 => x i := (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).continuous

theorem isClosed_core (i : Fin 2) (s : ℝ) (n : ℕ) : IsClosed {x : R2 | s ≤ x i ∧ x i ≤ s + 1 ∧ ‖x‖ ≤ n + 1} :=
  (isClosed_le continuous_const (continuous_coord i)).inter
    ((isClosed_le (continuous_coord i) continuous_const).inter (isClosed_le continuous_norm continuous_const))

theorem isClosed_tail (n : ℕ) : IsClosed {x : R2 | (n : ℝ) + 1 ≤ ‖x‖} := isClosed_le continuous_const continuous_norm

theorem isClosed_Bset (i : Fin 2) (s : ℝ) (n : ℕ) : IsClosed (Bset i s n) := (isClosed_core i s n).union (isClosed_tail n)

theorem notMem_Bset {i : Fin 2} {s : ℝ} {n : ℕ} {x : R2} (h : x ∉ Bset i s n) : ‖x‖ < n + 1 ∧ (x i < s ∨ s + 1 < x i) := by
  have h1 : ‖x‖ < n + 1 := not_le.1 fun hx => h (Or.inr hx)
  refine ⟨h1, ?_⟩
  by_contra hc
  push_neg at hc
  exact h (Or.inl ⟨hc.1, hc.2, h1.le⟩)

theorem profL_left {t : ℝ} (h : t ≤ 0) : profL.a t = 1 := by
  show 1 - Real.smoothTransition t = 1; rw [Real.smoothTransition.zero_of_nonpos h, sub_zero]
theorem profL_right {t : ℝ} (h : 1 ≤ t) : profL.a t = 0 := by
  show 1 - Real.smoothTransition t = 0; rw [Real.smoothTransition.one_of_one_le h, sub_self]
theorem profR_left {t : ℝ} (h : t ≤ 0) : profR.a t = 0 := Real.smoothTransition.zero_of_nonpos h
theorem profR_right {t : ℝ} (h : 1 ≤ t) : profR.a t = 1 := Real.smoothTransition.one_of_one_le h

theorem strip_apply (p : Prof) (i : Fin 2) (s : ℝ) (n : ℕ) (x : R2) : (strip p i s n).f x = p.a (x i - s) * (chi n).f x := rfl

theorem strip_const {p : Prof} {c₀ c₁ : ℝ} (h0 : ∀ t ≤ 0, p.a t = c₀) (h1 : ∀ t, 1 ≤ t → p.a t = c₁) {i : Fin 2} {s : ℝ} {n : ℕ}
    {x : R2} (h : x ∉ Bset i s n) : ∃ c, (strip p i s n).f =ᶠ[𝓝 x] fun _ => c := by
  obtain ⟨hx, hi⟩ := notMem_Bset h
  have e1 : ∀ᶠ y in 𝓝 x, ‖y‖ < n + 1 := (isOpen_lt continuous_norm continuous_const).mem_nhds hx
  rcases hi with hi | hi
  · refine ⟨c₀, ?_⟩
    filter_upwards [e1, (isOpen_lt (continuous_coord i) continuous_const).mem_nhds hi] with y h2 h3
    have h3' : y i < s := h3
    rw [strip_apply, h0 _ (by linarith), chi_eq_one h2.le, mul_one]
  · refine ⟨c₁, ?_⟩
    filter_upwards [e1, (isOpen_lt continuous_const (continuous_coord i)).mem_nhds hi] with y h2 h3
    have h3' : s + 1 < y i := h3
    rw [strip_apply, h1 _ (by linarith), chi_eq_one h2.le, mul_one]

/-- The local size of `U` in the strip `s - 1 ≤ x_i ≤ s + 2`. -/
def X (i : Fin 2) (s : ℝ) (U : H2 2) : ℝ := SI {x | s - 1 ≤ x i ∧ x i ≤ s + 2} U.lap + SI {x | s - 1 ≤ x i ∧ x i ≤ s + 2} U.val

theorem core_subset (i : Fin 2) (s : ℝ) (n : ℕ) :
    {x : R2 | s ≤ x i ∧ x i ≤ s + 1 ∧ ‖x‖ ≤ n + 1} ⊆ {x | s - 1 ≤ x i ∧ x i ≤ s + 2} := fun x hx => by
  obtain ⟨h1, h2, -⟩ := hx
  exact ⟨by linarith, by linarith⟩

/-- The commutator with a strip cutoff. -/
theorem comm_strip {p : Prof} {c₀ c₁ : ℝ} (h0 : ∀ t ≤ 0, p.a t = c₀) (h1 : ∀ t, 1 ≤ t → p.a t = c₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : H2 2) (i : Fin 2) (s : ℝ) (n : ℕ),
      SI {x | (n : ℝ) + 1 ≤ ‖x‖} (U.grad 0) + SI {x | (n : ℝ) + 1 ≤ ‖x‖} (U.grad 1) + SI {x | (n : ℝ) + 1 ≤ ‖x‖} U.val ≤ 1 →
      ‖comm (strip p i s n) U‖ ^ 2 ≤ C * (X i s U + 1) := by
  obtain ⟨C₁, hC₁, hb⟩ := strip_bounds p
  obtain ⟨C₂, hC₂, hm⟩ := strip_bounds profM
  refine ⟨20 * C₁ ^ 2 * (52 * C₂ ^ 2 + 1), by positivity, fun U i s n htail => ?_⟩
  obtain ⟨b0, b1, b2⟩ := hb i s n
  obtain ⟨m0, m1, m2⟩ := hm i s (n + 1)
  have hA : IsClosed {x : R2 | s - 1 ≤ x i ∧ x i ≤ s + 2} :=
    (isClosed_le continuous_const (continuous_coord i)).inter (isClosed_le (continuous_coord i) continuous_const)
  have hK := grad_set U (strip profM i s (n + 1)) hA hC₂ m0 m1 m2 fun x hx => by
    rw [mem_setOf_eq, not_and_or, not_le, not_le] at hx
    rw [strip_apply, profM_zero (by rcases hx with h | h; exacts [Or.inl (by linarith), Or.inr (by linarith)]), zero_mul]
  have hco := comm_sq_le U (strip p i s n) (isClosed_Bset i s n).measurableSet b1 b2 fun x hx j => by
    obtain ⟨c, hc⟩ := strip_const h0 h1 hx
    exact pd_zero_of_const hc j
  obtain ⟨V, hV⟩ : ∃ V, V = (strip profM i s (n + 1)).mulH U := ⟨_, rfl⟩
  have e : (((n + 1 : ℕ) : ℝ) + 1) = n + 2 := by push_cast; ring
  have hcore : ∀ j, SI {x | s ≤ x i ∧ x i ≤ s + 1 ∧ ‖x‖ ≤ n + 1} (U.grad j) ≤ ‖V.grad j‖ ^ 2 := fun j => by
    have hcm := (isClosed_core i s n).measurableSet
    rw [normSq_eq_integral, SI, ← integral_indicator hcm]
    refine integral_mono_ae ((int_sq _).indicator hcm) (int_sq _) ?_
    rw [hV, mulH_grad]
    filter_upwards [(strip profM i s (n + 1)).coeFn_mul (U.grad j), ((strip profM i s (n + 1)).pd j).coeFn_mul U.val,
      Lp.coeFn_add ((strip profM i s (n + 1)).mul (U.grad j)) (((strip profM i s (n + 1)).pd j).mul U.val)] with x h3 h4 h5
    by_cases hx : x ∈ {x : R2 | s ≤ x i ∧ x i ≤ s + 1 ∧ ‖x‖ ≤ n + 1}
    · rw [indicator_of_mem hx, h5, Pi.add_apply, h3, h4]
      obtain ⟨hx1, hx2, hx3⟩ := hx
      have hloc : (strip profM i s (n + 1)).f =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_coord i)).mem_nhds (by linarith : s - 1 / 2 < x i),
          (isOpen_lt (continuous_coord i) continuous_const).mem_nhds (by linarith : x i < s + 3 / 2),
          (isOpen_lt continuous_norm continuous_const).mem_nhds (by linarith : ‖x‖ < n + 2)] with y y1 y2 y3
        have y1' : s - 1 / 2 < y i := y1
        have y2' : y i < s + 3 / 2 := y2
        rw [strip_apply, profM_one (by linarith) (by linarith), chi_eq_one (by rw [e]; exact le_of_lt y3), one_mul]
      rw [hloc.self_of_nhds, (pd_zero_of_const hloc j).1]; simp
    · rw [indicator_of_notMem hx]; positivity
  have hKV : K V = ‖V.grad 0‖ ^ 2 + ‖V.grad 1‖ ^ 2 := by rw [K, Fin.sum_univ_two]
  rw [← hV, hKV] at hK
  have hX0 := SI_nonneg {x : R2 | s - 1 ≤ x i ∧ x i ≤ s + 2} U.lap
  have hu : ∀ v : L2 2, SI (Bset i s n) v ≤ SI {x | s ≤ x i ∧ x i ≤ s + 1 ∧ ‖x‖ ≤ n + 1} v + SI {x | (n : ℝ) + 1 ≤ ‖x‖} v := fun v =>
    SI_union_le (isClosed_tail n).measurableSet (isClosed_core i s n).measurableSet v
  have h3 : SI {x | s ≤ x i ∧ x i ≤ s + 1 ∧ ‖x‖ ≤ n + 1} U.val ≤ X i s U := by
    have : SI {x | s ≤ x i ∧ x i ≤ s + 1 ∧ ‖x‖ ≤ n + 1} U.val ≤ SI {x | s - 1 ≤ x i ∧ x i ≤ s + 2} U.val :=
      SI_mono (core_subset i s n) _
    unfold X; linarith
  have h4 : SI (Bset i s n) (U.grad 0) + SI (Bset i s n) (U.grad 1) + SI (Bset i s n) U.val ≤
      (52 * C₂ ^ 2 + 1) * (X i s U + 1) := by
    have k0 := (hu (U.grad 0)).trans (add_le_add_right (hcore 0) _)
    have k1 := (hu (U.grad 1)).trans (add_le_add_right (hcore 1) _)
    have k2 := hu U.val
    have k3 : 26 * C₂ ^ 2 * (SI {x | s - 1 ≤ x i ∧ x i ≤ s + 2} U.lap + SI {x | s - 1 ≤ x i ∧ x i ≤ s + 2} U.val) =
      26 * C₂ ^ 2 * X i s U := rfl
    rw [k3] at hK
    have hXn : 0 ≤ X i s U := add_nonneg (SI_nonneg _ _) (SI_nonneg _ _)
    have k4 : 0 ≤ C₂ ^ 2 * X i s U := by positivity
    have k5 : 0 ≤ C₂ ^ 2 := by positivity
    nlinarith
  calc _ ≤ _ := hco
    _ ≤ 20 * C₁ ^ 2 * ((52 * C₂ ^ 2 + 1) * (X i s U + 1)) := by gcongr
    _ = _ := by ring

/-- Two cutoffs that sum to at most `1` do not increase `L²` mass. -/
theorem mul_sq_add_le (g h : TestFun 2) (hg : ∀ x, 0 ≤ g.f x) (hh : ∀ x, 0 ≤ h.f x) (hs : ∀ x, g.f x + h.f x ≤ 1) (v : L2 2) :
    ‖g.mul v‖ ^ 2 + ‖h.mul v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [normSq_eq_integral, normSq_eq_integral, normSq_eq_integral, ← integral_add (int_sq _) (int_sq _)]
  refine integral_mono_ae ((int_sq _).add (int_sq _)) (int_sq _) ?_
  filter_upwards [g.coeFn_mul v, h.coeFn_mul v] with x h1 h2
  rw [h1, h2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hg x),
    Real.norm_of_nonneg (hh x)]
  have h3 := hs x
  have h4 := hg x
  have h5 := hh x
  have h6 : g.f x ^ 2 + h.f x ^ 2 ≤ 1 := by nlinarith
  calc (g.f x * ‖v x‖) ^ 2 + (h.f x * ‖v x‖) ^ 2 = (g.f x ^ 2 + h.f x ^ 2) * ‖v x‖ ^ 2 := by ring
    _ ≤ 1 * ‖v x‖ ^ 2 := by gcongr
    _ = _ := one_mul _

/-- **Splitting inequality.** -/
theorem split (L : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℝ) (U : H2 2), (∀ᵐ x, ‖U.val x‖ ^ 2 ≤ L) → ∀ (i : Fin 2) (s δ : ℝ), 0 < δ → δ ≤ 1 →
    ∃ V W : H2 2, (T k V + P V) + (T k W + P W) ≤ (1 + δ) * T k U + P U + C / δ * (X i s U + 1) ∧ M V + M W ≤ M U ∧
      SI {x | x i ≤ s} U.val - 1 ≤ M V ∧ SI {x | s + 1 ≤ x i} U.val - 1 ≤ M W := by
  obtain ⟨Cl, hCl, hl⟩ := comm_strip (p := profL) (fun t => profL_left) fun t => profL_right
  obtain ⟨Cr, hCr, hr⟩ := comm_strip (p := profR) (fun t => profR_left) fun t => profR_right
  refine ⟨2 * (Cl + Cr) + 2 * ((√L) ^ 4 + 1), by positivity, fun k U hL i s δ hδ hδ1 => ?_⟩
  have ht := ((tendsto_tail (U.grad 0)).add (tendsto_tail (U.grad 1))).add (tendsto_tail U.val)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) + 0 + 0 < 1))).exists
  obtain ⟨g, hg⟩ : ∃ g, g = strip profL i s n := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = strip profR i s n := ⟨_, rfl⟩
  have hg0 : ∀ x, 0 ≤ g.f x := fun x => by rw [hg]; exact mul_nonneg (profL.nonneg _) (chi_nonneg n x)
  have hh0 : ∀ x, 0 ≤ h.f x := fun x => by rw [hh]; exact mul_nonneg (profR.nonneg _) (chi_nonneg n x)
  have hgh : ∀ x, g.f x + h.f x = (chi n).f x := fun x => by
    rw [hg, hh, strip_apply, strip_apply, ← add_mul]
    have : profL.a (x i - s) + profR.a (x i - s) = 1 := by
      show 1 - Real.smoothTransition _ + Real.smoothTransition _ = 1; ring
    rw [this, one_mul]
  have hgh1 : ∀ x, g.f x + h.f x ≤ 1 := fun x => by rw [hgh]; exact chi_le_one n x
  have hX0 : 0 ≤ X i s U := add_nonneg (SI_nonneg _ _) (SI_nonneg _ _)
  have cg := hl U i s n hn.le
  have ch := hr U i s n hn.le
  rw [← hg] at cg
  rw [← hh] at ch
  have tg := T_cut_le U g k hδ
  have th := T_cut_le U h k hδ
  have hTsum := mul_sq_add_le g h hg0 hh0 hgh1 (LU k U)
  rw [← T_eq_LU] at hTsum
  have tailval : SI {x | (n : ℝ) + 1 ≤ ‖x‖} U.val ≤ 1 := by
    have h1 := SI_nonneg {x | (n : ℝ) + 1 ≤ ‖x‖} (U.grad 0)
    have h2 := SI_nonneg {x | (n : ℝ) + 1 ≤ ‖x‖} (U.grad 1)
    linarith
  -- the potential
  have hB : SI (Bset i s n) U.val ≤ X i s U + 1 := by
    have h1 : SI (Bset i s n) U.val ≤ _ := SI_union_le (isClosed_tail n).measurableSet (isClosed_core i s n).measurableSet _
    have h2 : SI {x | s ≤ x i ∧ x i ≤ s + 1 ∧ ‖x‖ ≤ n + 1} U.val ≤ SI {x | s - 1 ≤ x i ∧ x i ≤ s + 2} U.val :=
      SI_mono (core_subset i s n) _
    have h3 := SI_nonneg {x | s - 1 ≤ x i ∧ x i ≤ s + 2} U.lap
    unfold X; linarith
  have hP : P (g.mulH U) + P (h.mulH U) ≤ P U + 2 * ((√L) ^ 4 + 1) * SI (Bset i s n) U.val := by
    have hBm := (isClosed_Bset i s n).measurableSet
    unfold P SI
    rw [← integral_add (integrable_potU _) (integrable_potU _), ← integral_const_mul, ← integral_indicator hBm,
      ← integral_add (integrable_potU U) (((int_sq U.val).const_mul _).indicator hBm)]
    refine integral_mono_ae ((integrable_potU _).add (integrable_potU _))
      ((integrable_potU U).add (((int_sq U.val).const_mul _).indicator hBm)) ?_
    rw [mulH_val, mulH_val]
    filter_upwards [g.coeFn_mul U.val, h.coeFn_mul U.val, hL] with x h1 h2 h3
    rw [h1, h2]
    have hK : ‖U.val x‖ ≤ √L := Real.le_sqrt_of_sq_le h3
    by_cases hx : x ∈ Bset i s n
    · rw [indicator_of_mem hx]
      have key : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → pot ((c : ℂ) * U.val x) ≤ ((√L) ^ 4 + 1) * ‖U.val x‖ ^ 2 := fun c hc hc1 => by
        have h4 : ‖(c : ℂ) * U.val x‖ ≤ ‖U.val x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
          exact mul_le_of_le_one_left (norm_nonneg _) hc1
        refine (pot_le (h4.trans hK)).trans ?_
        gcongr
      have k1 := key (g.f x) (hg0 x) (by linarith [hh0 x, hgh1 x])
      have k2 := key (h.f x) (hh0 x) (by linarith [hg0 x, hgh1 x])
      have k3 := pot_nonneg (U.val x)
      linarith
    · rw [indicator_of_notMem hx, add_zero]
      obtain ⟨hx1, hx2⟩ := notMem_Bset hx
      have c1 : (chi n : TestFun 2).f x = 1 := chi_eq_one hx1.le
      have p0 : pot (0 : ℂ) = 0 := by simp [pot]
      rcases hx2 with hx2 | hx2
      · have g1 : g.f x = 1 := by rw [hg, strip_apply, profL_left (by linarith), c1, one_mul]
        have g2 : h.f x = 0 := by rw [hh, strip_apply, profR_left (by linarith), zero_mul]
        rw [g1, g2]; simp [p0]
      · have g1 : g.f x = 0 := by rw [hg, strip_apply, profL_right (by linarith), zero_mul]
        have g2 : h.f x = 1 := by rw [hh, strip_apply, profR_right (by linarith), c1, one_mul]
        rw [g1, g2]; simp [p0]
  refine ⟨g.mulH U, h.mulH U, ?_, ?_, ?_, ?_⟩
  · have h1 : (1 + 1 / δ) * ‖comm g U‖ ^ 2 ≤ 2 / δ * (Cl * (X i s U + 1)) := by
      have : 1 + 1 / δ ≤ 2 / δ := by rw [show (2 : ℝ) / δ = 1 / δ + 1 / δ by ring]; linarith [(one_le_div hδ).2 hδ1]
      exact mul_le_mul this cg (sq_nonneg _) (by positivity)
    have h2 : (1 + 1 / δ) * ‖comm h U‖ ^ 2 ≤ 2 / δ * (Cr * (X i s U + 1)) := by
      have : 1 + 1 / δ ≤ 2 / δ := by rw [show (2 : ℝ) / δ = 1 / δ + 1 / δ by ring]; linarith [(one_le_div hδ).2 hδ1]
      exact mul_le_mul this ch (sq_nonneg _) (by positivity)
    have h3 : (1 + δ) * (‖g.mul (LU k U)‖ ^ 2 + ‖h.mul (LU k U)‖ ^ 2) ≤ (1 + δ) * T k U := by gcongr
    have h4 : 2 * ((√L) ^ 4 + 1) * SI (Bset i s n) U.val ≤ 2 * ((√L) ^ 4 + 1) / δ * (X i s U + 1) := by
      have : 2 * ((√L) ^ 4 + 1) ≤ 2 * ((√L) ^ 4 + 1) / δ := by rw [le_div_iff₀ hδ]; exact mul_le_of_le_one_right (by positivity) hδ1
      exact mul_le_mul this hB (SI_nonneg _ _) (by positivity)
    have h5 : (2 * (Cl + Cr) + 2 * ((√L) ^ 4 + 1)) / δ * (X i s U + 1) = 2 / δ * (Cl * (X i s U + 1)) + 2 / δ * (Cr * (X i s U + 1)) +
        2 * ((√L) ^ 4 + 1) / δ * (X i s U + 1) := by ring
    rw [h5]
    linarith
  · exact mul_sq_add_le g h hg0 hh0 hgh1 U.val
  · have h1 : SI {x | x i ≤ s} U.val ≤ SI ({x | x i ≤ s ∧ ‖x‖ ≤ n + 1} ∪ {x | (n : ℝ) + 1 ≤ ‖x‖}) U.val := SI_mono (fun x hx => by
      rcases le_total ‖x‖ (n + 1) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h) _
    have hm : MeasurableSet {x : R2 | x i ≤ s ∧ ‖x‖ ≤ n + 1} := ((isClosed_le (continuous_coord i) continuous_const).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
    have h2 := SI_union_le (isClosed_tail n).measurableSet hm U.val
    have h3 : SI {x | x i ≤ s ∧ ‖x‖ ≤ n + 1} U.val ≤ M (g.mulH U) := by
      rw [M, mulH_val, normSq_eq_integral, SI, ← integral_indicator hm]
      refine integral_mono_ae ((int_sq _).indicator hm) (int_sq _) ?_
      filter_upwards [g.coeFn_mul U.val] with x hx
      by_cases hxs : x ∈ {x : R2 | x i ≤ s ∧ ‖x‖ ≤ n + 1}
      · have h4 : x i ≤ s := hxs.1
        rw [indicator_of_mem hxs, hx, hg, strip_apply, profL_left (by linarith), chi_eq_one hxs.2]; simp
      · rw [indicator_of_notMem hxs]; positivity
    linarith
  · have h1 : SI {x | s + 1 ≤ x i} U.val ≤ SI ({x | s + 1 ≤ x i ∧ ‖x‖ ≤ n + 1} ∪ {x | (n : ℝ) + 1 ≤ ‖x‖}) U.val := SI_mono (fun x hx => by
      rcases le_total ‖x‖ (n + 1) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h) _
    have hm : MeasurableSet {x : R2 | s + 1 ≤ x i ∧ ‖x‖ ≤ n + 1} := ((isClosed_le continuous_const (continuous_coord i)).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
    have h2 := SI_union_le (isClosed_tail n).measurableSet hm U.val
    have h3 : SI {x | s + 1 ≤ x i ∧ ‖x‖ ≤ n + 1} U.val ≤ M (h.mulH U) := by
      rw [M, mulH_val, normSq_eq_integral, SI, ← integral_indicator hm]
      refine integral_mono_ae ((int_sq _).indicator hm) (int_sq _) ?_
      filter_upwards [h.coeFn_mul U.val] with x hx
      by_cases hxs : x ∈ {x : R2 | s + 1 ≤ x i ∧ ‖x‖ ≤ n + 1}
      · have h4 : s + 1 ≤ x i := hxs.1
        rw [indicator_of_mem hxs, hx, hh, strip_apply, profR_right (by linarith), chi_eq_one hxs.2]; simp
      · rw [indicator_of_notMem hxs]; positivity
    linarith

end ReyesMath.GC134
