import MathProofs.GC134Cells
import MathProofs.GC134Asymptotics

/-!
# GC134: almost all the mass lies in boundedly many squares of side `5√m`

`mass_cells`: for every `ε > 0` there are `N`, `η > 0` and `m₀` such that for every minimizer of mass `m ≥ m₀` there are at
most `N` squares of side `5√m`, each carrying at least `η m`, that together carry at least `(1 - ε) m`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
noncomputable section
namespace ReyesMath.GC134
open Sobolev Sobolev.H2 StrictBinding GC47 GC18 GC37

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- The half-open square with index `i` in the grid of side `l`. -/
def cell (l : ℝ) (i : ℤ × ℤ) : Set (ℝ × ℝ) := Ico (i.1 * l) (i.1 * l + l) ×ˢ Ico (i.2 * l) (i.2 * l + l)

theorem measurableSet_cell (l : ℝ) (i : ℤ × ℤ) : MeasurableSet (cell l i) := measurableSet_Ico.prod measurableSet_Ico

theorem mem_Ico_iff_floor {l : ℝ} (hl : 0 < l) (t : ℝ) (n : ℤ) : t ∈ Ico (n * l) (n * l + l) ↔ ⌊t / l⌋ = n := by
  rw [Int.floor_eq_iff, mem_Ico, le_div_iff₀ hl, div_lt_iff₀ hl, add_mul, one_mul]

theorem mem_cell_iff {l : ℝ} (hl : 0 < l) (x : ℝ × ℝ) (i : ℤ × ℤ) : x ∈ cell l i ↔ (⌊x.1 / l⌋, ⌊x.2 / l⌋) = i := by
  rw [cell, mem_prod, mem_Ico_iff_floor hl, mem_Ico_iff_floor hl, Prod.ext_iff]

theorem cell_disjoint {l : ℝ} (hl : 0 < l) (T : Finset (ℤ × ℤ)) : (T : Set (ℤ × ℤ)).Pairwise fun i j => Disjoint (cell l i) (cell l j) := by
  intro i _ j _ hij
  refine Set.disjoint_left.2 fun x hi hj => hij ?_
  rw [← (mem_cell_iff hl x i).1 hi, (mem_cell_iff hl x j).1 hj]

theorem exists_finite_cells {l : ℝ} (hl : 0 < l) {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    ∃ T : Finset (ℤ × ℤ), S ⊆ ⋃ i ∈ T, cell l i := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge (R / l + 1)
  refine ⟨Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n, fun x hx => mem_iUnion₂.2 ⟨(⌊x.1 / l⌋, ⌊x.2 / l⌋), ?_, ?_⟩⟩
  · have h1 := hR hx
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have key : ∀ t : ℝ, |t| ≤ R → ⌊t / l⌋ ∈ Finset.Icc (-(n : ℤ)) n := fun t ht => by
      obtain ⟨h2, h3⟩ := abs_le.1 ht
      have h4 : t / l ≤ R / l := by gcongr
      have h5 : -(R / l) ≤ t / l := by rw [← neg_div]; gcongr
      rw [Finset.mem_Icc]
      constructor
      · refine Int.le_floor.2 ?_; push_cast; linarith
      · have h6 := Int.floor_le (t / l)
        have : ((⌊t / l⌋ : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    exact Finset.mem_product.2 ⟨key _ h1.1, key _ h1.2⟩
  · exact (mem_cell_iff hl _ _).2 rfl

theorem sum_cells_le {l : ℝ} (hl : 0 < l) (T : Finset (ℤ × ℤ)) {f : ℝ × ℝ → ℝ} (hf : Integrable f) (h0 : ∀ x, 0 ≤ f x) :
    ∑ i ∈ T, ∫ x in cell l i, f x ≤ ∫ x, f x := by
  rw [← integral_biUnion_finset T (fun i _ => measurableSet_cell l i) (cell_disjoint hl T) fun i _ => hf.integrableOn]
  exact setIntegral_le_integral hf (Eventually.of_forall h0)

/-- Grid decomposition of `S = {|G|² ≥ 3/8}`. -/
theorem grid {G : ℝ × ℝ → ℂ} (hG : Continuous G) (hSc : IsCompact {x | 3 / 8 ≤ ‖G x‖ ^ 2}) {L ρ l τ : ℝ}
    (hL : ∀ x, ‖G x‖ ^ 2 ≤ L) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hH1 : ∀ a s t, |s - t| ≤ 1 → ‖G (a, s) - G (a, t)‖ ^ 2 ≤ L * |s - t|)
    (hH2 : ∀ a s t, |s - t| ≤ 1 → ‖G (s, a) - G (t, a)‖ ^ 2 ≤ L * |s - t|) (hρL : 1024 * L ^ 2 * ρ ≤ 1)
    (hl : 2 * ρ ≤ l) (hS : volume.real {x | 3 / 8 ≤ ‖G x‖ ^ 2} ≤ l ^ 2 / 4) (hτ : 0 ≤ τ)
    (hi : Integrable fun x => pot (G x)) : ∃ H : Finset (ℤ × ℤ),
      (∀ i ∈ H, τ ≤ volume.real ({x | 3 / 8 ≤ ‖G x‖ ^ 2} ∩ cell l i)) ∧
      volume.real ({x | 3 / 8 ≤ ‖G x‖ ^ 2} \ ⋃ i ∈ H, cell l i) ≤ √τ * (192 / ρ) * ∫ x, pot (G x) := by
  have hl0 : 0 < l := by linarith
  obtain ⟨S, hSdef⟩ : ∃ S, S = {x | 3 / 8 ≤ ‖G x‖ ^ 2} := ⟨_, rfl⟩
  have key : ∀ i : ℤ × ℤ, √(volume.real (S ∩ cell l i)) ≤ 192 / ρ * ∫ x in cell l i, pot (G x) := fun i => by
    have h1 := cell_cost (p := i.1 * l) (q := i.2 * l) hG hL hρ hρ1 hH1 hH2 hρL hl
      ((measureReal_mono inter_subset_left hSc.measure_lt_top.ne).trans hS)
    have h2 : cell l i =ᵐ[volume] Icc (i.1 * l) (i.1 * l + l) ×ˢ Icc (i.2 * l) (i.2 * l + l) := by
      rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc
    rw [← setIntegral_congr_set h2, ← hSdef] at h1
    have h3 : volume.real (S ∩ cell l i) ≤ volume.real (S ∩ Icc (i.1 * l) (i.1 * l + l) ×ˢ Icc (i.2 * l) (i.2 * l + l)) := by
      refine measureReal_mono (inter_subset_inter_right _ (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)) ?_
      exact ne_top_of_le_ne_top (hSdef ▸ hSc.measure_lt_top.ne) (measure_mono inter_subset_left)
    exact Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity) (integral_nonneg fun _ => pot_nonneg _), h3.trans h1⟩
  rw [← hSdef] at hSc ⊢
  obtain ⟨T, hT⟩ := exists_finite_cells hl0 hSc
  classical
  refine ⟨T.filter fun i => τ ≤ volume.real (S ∩ cell l i), fun i hi => (Finset.mem_filter.1 hi).2, ?_⟩
  obtain ⟨Lt, hLt⟩ : ∃ Lt, Lt = T.filter fun i => ¬ τ ≤ volume.real (S ∩ cell l i) := ⟨_, rfl⟩
  have hsub : S \ ⋃ i ∈ T.filter (fun i => τ ≤ volume.real (S ∩ cell l i)), cell l i ⊆ ⋃ i ∈ Lt, S ∩ cell l i := by
    rintro x ⟨hxS, hxn⟩
    obtain ⟨i, hiT, hxi⟩ := mem_iUnion₂.1 (hT hxS)
    refine mem_iUnion₂.2 ⟨i, ?_, hxS, hxi⟩
    rw [hLt, Finset.mem_filter]
    exact ⟨hiT, fun h => hxn (mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hiT, h⟩, hxi⟩)⟩
  have hfin : ∀ i, volume (S ∩ cell l i) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top hSc.measure_lt_top.ne (measure_mono inter_subset_left)
  calc volume.real _ ≤ volume.real (⋃ i ∈ Lt, S ∩ cell l i) :=
        measureReal_mono hsub (ne_top_of_le_ne_top hSc.measure_lt_top.ne (measure_mono (iUnion₂_subset fun i _ => inter_subset_left)))
    _ ≤ ∑ i ∈ Lt, volume.real (S ∩ cell l i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Lt, √τ * (192 / ρ * ∫ x in cell l i, pot (G x)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [hLt, Finset.mem_filter, not_le] at hi
        obtain ⟨v, hv⟩ : ∃ v, v = volume.real (S ∩ cell l i) := ⟨_, rfl⟩
        have hv0 : 0 ≤ v := by rw [hv]; exact measureReal_nonneg
        have h1 := key i
        have h2 := hi.2
        rw [← hv] at h1 h2 ⊢
        calc v = √v * √v := (Real.mul_self_sqrt hv0).symm
          _ ≤ √τ * (192 / ρ * ∫ x in cell l i, pot (G x)) := mul_le_mul (Real.sqrt_le_sqrt h2.le) h1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = √τ * (192 / ρ) * ∑ i ∈ Lt, ∫ x in cell l i, pot (G x) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (sum_cells_le hl0 Lt hi fun _ => pot_nonneg _) (by positivity)

/-! ### From Schwartz functions to minimizers -/

/-- The data needed to apply `grid` to `φ ∘ J`. -/
theorem schwartz_setup (Λ : ℝ) : ∃ L ρ : ℝ, 1 ≤ L ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 1024 * L ^ 2 * ρ ≤ 1 ∧ ∀ φ : SchwartzMap R2 ℂ,
    (∀ y, F 6 (translate y (ofSchwartz φ)) ≤ Λ) → Continuous (fun x => φ (J x)) ∧
      IsCompact {x | 3 / 8 ≤ ‖φ (J x)‖ ^ 2} ∧ (∀ x, ‖φ (J x)‖ ^ 2 ≤ L) ∧
      (∀ a s t, |s - t| ≤ 1 → ‖φ (J (a, s)) - φ (J (a, t))‖ ^ 2 ≤ L * |s - t|) ∧
      (∀ a s t, |s - t| ≤ 1 → ‖φ (J (s, a)) - φ (J (t, a))‖ ^ 2 ≤ L * |s - t|) ∧
      Integrable (fun x => ‖φ (J x)‖ ^ 2) ∧ Integrable (fun x => pot (φ (J x))) := by
  obtain ⟨C₀, hC₀, hloc⟩ := schwartz_local
  obtain ⟨L, hLdef⟩ : ∃ L, L = C₀ * |Λ| + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hLdef]; have : 0 ≤ C₀ * |Λ| := by positivity
                         linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = 1 / (1024 * L ^ 2) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρL : 1024 * L ^ 2 * ρ ≤ 1 := by rw [hρdef]; field_simp; exact le_rfl
  have hρ1 : ρ ≤ 1 := by rw [hρdef, div_le_one (by positivity)]; nlinarith
  refine ⟨L, ρ, hL1, hρ, hρ1, hρL, fun φ hφ => ?_⟩
  obtain ⟨h1, h2⟩ := hloc φ Λ hφ
  have hΛL : C₀ * Λ ≤ L := by
    rw [hLdef]; have := mul_le_mul_of_nonneg_left (le_abs_self Λ) (by linarith : 0 ≤ C₀); linarith
  have hsup : ∀ x, ‖φ x‖ ^ 2 ≤ L := fun x => (h1 x).trans hΛL
  have hhol : ∀ x y : ℝ × ℝ, ∀ d : ℝ, ‖J (x - y)‖ = |d| → |d| ≤ 1 → ‖φ (J x) - φ (J y)‖ ^ 2 ≤ L * |d| := fun x y d hd h => by
    have := (h2 (J y) (J x) (by rw [J_sub, hd]; exact h)).trans (mul_le_mul_of_nonneg_right hΛL (norm_nonneg _))
    rwa [J_sub, hd] at this
  have hi2 : Integrable fun x => ‖φ x‖ ^ 2 := integrable_normSq φ
  have hip : Integrable fun x => pot (φ x) := integrable_pot φ.continuous.aestronglyMeasurable (K := √L)
    (Eventually.of_forall fun x => Real.le_sqrt_of_sq_le (hsup x)) hi2
  have hGc : Continuous fun x => φ (J x) := φ.continuous.comp continuous_J
  have hG0 : Tendsto (fun x => φ (J x)) (cocompact _) (𝓝 0) := (φ.toZeroAtInfty.zero_at_infty').comp tendsto_J
  have hGip : Integrable fun x => pot (φ (J x)) := J_mp.integrable_comp_of_integrable hip
  have hJ1 : ∀ d : ℝ, ‖J (0, d)‖ = |d| := fun d => by
    rw [← abs_of_nonneg (norm_nonneg (J (0, d)))]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by rw [norm_J]; simp)
  have hJ2 : ∀ d : ℝ, ‖J (d, 0)‖ = |d| := fun d => by
    rw [← abs_of_nonneg (norm_nonneg (J (d, 0)))]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by rw [norm_J]; simp)
  have H1 : ∀ a s t, |s - t| ≤ 1 → ‖φ (J (a, s)) - φ (J (a, t))‖ ^ 2 ≤ L * |s - t| := fun a s t h =>
    hhol (a, s) (a, t) (s - t) (by rw [← hJ1]; congr 2; ext <;> simp) h
  have H2 : ∀ a s t, |s - t| ≤ 1 → ‖φ (J (s, a)) - φ (J (t, a))‖ ^ 2 ≤ L * |s - t| := fun a s t h =>
    hhol (s, a) (t, a) (s - t) (by rw [← hJ2]; congr 2; ext <;> simp) h
  exact ⟨hGc, (proj_cost hGc hG0 (fun x => hsup _) hρ hρ1 H1 hρL hGip).1, fun x => hsup _, H1, H2,
    J_mp.integrable_comp_of_integrable hi2, hGip⟩

/-- Grid decomposition of the mass of a Schwartz function. -/
theorem schwartz_cells (Λ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ φ : SchwartzMap R2 ℂ, (∀ y, F 6 (translate y (ofSchwartz φ)) ≤ Λ) →
    ∀ l τ : ℝ, 2 ≤ l → 16 * ∫ x, ‖φ x‖ ^ 2 ≤ l ^ 2 → 0 ≤ τ → ∃ H : Finset (ℤ × ℤ),
      (∀ i ∈ H, 3 / 8 * τ ≤ ∫ x in cell l i, ‖φ (J x)‖ ^ 2) ∧
      ∫ x in (⋃ i ∈ H, cell l i)ᶜ, ‖φ (J x)‖ ^ 2 ≤ C * (√τ + 1) * ∫ x, pot (φ x) := by
  obtain ⟨L, ρ, hL1, hρ, hρ1, hρL, h⟩ := schwartz_setup Λ
  refine ⟨L * (192 / ρ) + 22, by positivity, fun φ hφ l τ hl hM hτ => ?_⟩
  obtain ⟨hGc, hSc, hGL, H1, H2, i2, ip⟩ := h φ hφ
  have hl0 : 0 < l := by linarith
  have eM : ∫ x, ‖φ (J x)‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 := J_mp.integral_comp J_emb fun x => ‖φ x‖ ^ 2
  have eP : ∫ x, pot (φ (J x)) = ∫ x, pot (φ x) := J_mp.integral_comp J_emb fun x => pot (φ x)
  have hmassS : ∀ B : Set (ℝ × ℝ), MeasurableSet B → B ⊆ {x | 3 / 8 ≤ ‖φ (J x)‖ ^ 2} →
      3 / 8 * volume.real B ≤ ∫ x in B, ‖φ (J x)‖ ^ 2 := fun B hB hBS => by
    have hfin : volume B ≠ ⊤ := ne_top_of_le_ne_top hSc.measure_lt_top.ne (measure_mono hBS)
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const hfin) i2.integrableOn hB fun x hx => hBS hx
  have hvol : volume.real {x | 3 / 8 ≤ ‖φ (J x)‖ ^ 2} ≤ l ^ 2 / 4 := by
    have h1 := (hmassS _ hSc.measurableSet subset_rfl).trans
      (setIntegral_le_integral i2 (Eventually.of_forall fun _ => sq_nonneg _))
    rw [eM] at h1
    linarith [sq_nonneg l]
  obtain ⟨H, hH1, hH2⟩ := grid hGc hSc hGL hρ hρ1 H1 H2 hρL (by linarith) hvol hτ ip
  refine ⟨H, fun i hi => ?_, ?_⟩
  · have h1 := hmassS _ (hSc.measurableSet.inter (measurableSet_cell l i)) inter_subset_left
    have h2 : ∫ x in {x | 3 / 8 ≤ ‖φ (J x)‖ ^ 2} ∩ cell l i, ‖φ (J x)‖ ^ 2 ≤ ∫ x in cell l i, ‖φ (J x)‖ ^ 2 :=
      setIntegral_mono_set i2.integrableOn (Eventually.of_forall fun _ => sq_nonneg _) inter_subset_right.eventuallyLE
    have h3 := hH1 i hi
    linarith
  · obtain ⟨W, hW⟩ : ∃ W, W = ⋃ i ∈ H, cell l i := ⟨_, rfl⟩
    have hWm : MeasurableSet W := by rw [hW]; exact H.measurableSet_biUnion fun i _ => measurableSet_cell l i
    obtain ⟨S, hS⟩ : ∃ S, S = {x | 3 / 8 ≤ ‖φ (J x)‖ ^ 2} := ⟨_, rfl⟩
    rw [← hW] at hH2 ⊢
    rw [← hS] at hH2 hSc
    have hD : MeasurableSet (S \ W) := hSc.measurableSet.diff hWm
    have hDfin : volume (S \ W) ≠ ⊤ := ne_top_of_le_ne_top hSc.measure_lt_top.ne (measure_mono diff_subset)
    have j1 : Integrable fun x => (S \ W).indicator (fun _ => L) x := (integrableOn_const hDfin).integrable_indicator hD
    have j2 : ∫ x, (S \ W).indicator (fun _ => L) x = L * volume.real (S \ W) := by
      rw [integral_indicator hD, setIntegral_const, smul_eq_mul, mul_comm]
    have h1 : ∫ x in Wᶜ, ‖φ (J x)‖ ^ 2 ≤ L * volume.real (S \ W) + 22 * ∫ x, pot (φ (J x)) := by
      rw [← j2, ← integral_const_mul, ← integral_add j1 (ip.const_mul _), ← integral_indicator hWm.compl]
      refine integral_mono (i2.indicator hWm.compl) (j1.add (ip.const_mul _)) fun x => ?_
      simp only [Pi.add_apply]
      have hp := pot_nonneg (φ (J x))
      by_cases hx : x ∈ Wᶜ
      · rw [indicator_of_mem hx]
        by_cases hxS : x ∈ S
        · rw [indicator_of_mem (show x ∈ S \ W from ⟨hxS, hx⟩)]; linarith [hGL x]
        · rw [indicator_of_notMem fun h => hxS h.1]
          rw [hS, mem_setOf_eq, not_le] at hxS
          obtain ⟨s, hs⟩ : ∃ s, s = ‖φ (J x)‖ ^ 2 := ⟨_, rfl⟩
          have hs0 : 0 ≤ s := by rw [hs]; positivity
          unfold pot
          rw [← hs] at hxS ⊢
          have : (3 / 8 : ℝ) ^ 2 ≤ (s - 3 / 4) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left this hs0]
      · rw [indicator_of_notMem hx]
        have : 0 ≤ (S \ W).indicator (fun _ => L) x := indicator_nonneg (fun _ _ => by linarith) _
        linarith
    rw [eP] at h1 hH2
    have hp0 : 0 ≤ ∫ x, pot (φ x) := integral_nonneg fun _ => pot_nonneg _
    have h2 : L * volume.real (S \ W) ≤ L * (√τ * (192 / ρ) * ∫ x, pot (φ x)) := by gcongr
    have hsτ := Real.sqrt_nonneg τ
    have h3 : 0 ≤ L * (192 / ρ) * ∫ x, pot (φ x) := by positivity
    have h4 : 0 ≤ √τ * ∫ x, pot (φ x) := by positivity
    linarith

/-- The mass of `U` in a subset of the coordinate plane. -/
def mas (U : H2 2) (B : Set (ℝ × ℝ)) : ℝ := ∫ x in B, ‖U.val (J x)‖ ^ 2

theorem integrable_mas (U : H2 2) : Integrable fun x => ‖U.val (J x)‖ ^ 2 :=
  J_mp.integrable_comp_of_integrable (integrable_sq_val U)

theorem mas_univ (U : H2 2) : ∫ x, ‖U.val (J x)‖ ^ 2 = M U := by
  rw [M, normSq_eq_integral]; exact J_mp.integral_comp J_emb fun x => ‖U.val x‖ ^ 2

/-- Grid decomposition of the mass of an `H²` function. -/
theorem H2_cells (Λ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ U : H2 2, (∀ y, F 6 (translate y U) ≤ Λ) →
    ∀ l τ : ℝ, 2 ≤ l → 16 * M U < l ^ 2 → 0 ≤ τ → ∃ H : Finset (ℤ × ℤ),
      (∀ i ∈ H, 3 / 8 * τ - 1 ≤ mas U (cell l i)) ∧ mas U (⋃ i ∈ H, cell l i)ᶜ ≤ C * (√τ + 1) * (P U + 1) + 1 := by
  obtain ⟨C, hC, h⟩ := schwartz_cells (2 * Λ + 2)
  refine ⟨C, hC, fun U hU l τ hl hM hτ => ?_⟩
  obtain ⟨φ, h0, h2, h3⟩ := exists_approx U
  have hMt : Tendsto (fun n => 16 * ∫ x, ‖φ n x‖ ^ 2) atTop (𝓝 (16 * M U)) :=
    ((h0.norm.pow 2).congr fun n => norm_toL2_sq (φ n)).const_mul 16
  have hm : MemLp (U.val : R2 → ℂ) 2 volume := Lp.memLp U.val
  have hL2 : Tendsto (fun n => ∫ x, ‖φ n x - U.val x‖ ^ 2) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => ‖toL2 (φ n) - U.val‖ ^ 2) atTop (𝓝 0) := by simpa using (h0.sub_const U.val).norm.pow 2
    refine h3.congr fun n => ?_
    rw [normSq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (toL2 (φ n)) U.val, coeFn_toL2 (φ n)] with x hx hx'
    rw [hx, Pi.sub_apply, hx']
  have hdiff := tendsto_sq_diff (fun n => (φ n).memLp 2) hm hL2
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := ((approx_local h0 h2 hU).and ((hMt.eventually (gt_mem_nhds hM)).and
    ((h3.eventually (gt_mem_nhds (lt_add_one (P U)))).and (hdiff.eventually (gt_mem_nhds one_pos))))).exists
  obtain ⟨H, hH1, hH2⟩ := h (φ n) hn1 l τ hl hn2.le hτ
  have i1 : Integrable fun x => ‖φ n (J x)‖ ^ 2 := J_mp.integrable_comp_of_integrable (integrable_normSq (φ n))
  have i2 := integrable_mas U
  have cmp : ∀ B : Set (ℝ × ℝ), |(∫ x in B, ‖φ n (J x)‖ ^ 2) - mas U B| ≤ 1 := fun B => by
    rw [mas, ← integral_sub i1.integrableOn i2.integrableOn]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (setIntegral_le_integral (i1.sub i2).abs (Eventually.of_forall fun _ => abs_nonneg _)).trans ?_
    exact (le_of_eq (J_mp.integral_comp J_emb fun x => |‖φ n x‖ ^ 2 - ‖U.val x‖ ^ 2|)).trans hn4.le
  refine ⟨H, fun i hi => ?_, ?_⟩
  · have h4 := (abs_le.1 (cmp (cell l i))).2
    linarith [hH1 i hi]
  · have h4 := (abs_le.1 (cmp (⋃ i ∈ H, cell l i)ᶜ)).1
    have hsτ := Real.sqrt_nonneg τ
    have h5 : C * (√τ + 1) * ∫ x, pot (φ n x) ≤ C * (√τ + 1) * (P U + 1) := by gcongr
    linarith

/-- **Concentration at every mass.** Up to the fraction `ε`, the mass of every large minimizer lies in at most `N` squares
of side `5√m`, each of which carries at least the fraction `η`. -/
theorem mass_cells (k : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (N : ℕ) (η m₀ : ℝ), 0 < η ∧ 12 ≤ m₀ ∧ ∀ U : H2 2, IsMinimizer 1 1 k U →
    m₀ ≤ M U → ∃ H : Finset (ℤ × ℤ), H.card ≤ N ∧ (∀ i ∈ H, η * M U ≤ mas U (cell (5 * √(M U)) i)) ∧
      mas U (⋃ i ∈ H, cell (5 * √(M U)) i)ᶜ ≤ ε * M U := by
  obtain ⟨Λ, hΛ, hloc⟩ := local_bound k
  obtain ⟨C, hC, h⟩ := H2_cells Λ
  obtain ⟨c, C₁, hc, hC₁, hex⟩ := excess_bounds k
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ε / (4 * C * (C₁ + 1)) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = 4 * (C * (C₁ + 1) + 1) / ε := ⟨_, rfl⟩
  have hm₁0 : 0 < m₁ := by rw [hm₁]; positivity
  refine ⟨⌈4 / σ ^ 2⌉₊, σ ^ 2 / 4, 12 + m₁ ^ 2 + 8 / σ ^ 2, by positivity, by
    have : 0 ≤ m₁ ^ 2 + 8 / σ ^ 2 := by positivity
    linarith, fun U hU hM => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = √(M U) := ⟨_, rfl⟩
  have hM12 : 12 ≤ M U := by
    have : 0 ≤ m₁ ^ 2 + 8 / σ ^ 2 := by positivity
    linarith
  have hm2 : m ^ 2 = M U := by rw [hm]; exact Real.sq_sqrt (by linarith)
  have hm0 : 0 ≤ m := by rw [hm]; exact Real.sqrt_nonneg _
  have hm3 : 3 ≤ m := by nlinarith
  have hm4 : m₁ ≤ m := by
    have : 0 ≤ 12 + 8 / σ ^ 2 := by positivity
    exact le_of_sq_le_sq (by linarith) hm0
  have hP := (hex U hU hM12).2
  have hT := T_nonneg k U
  have hP0 := P_nonneg U
  rw [← hm] at hP ⊢
  obtain ⟨H, h1, h2⟩ := h U (hloc U hU) (5 * m) (σ ^ 2 * m ^ 2) (by linarith) (by nlinarith) (by positivity)
  have hη : ∀ i ∈ H, σ ^ 2 / 4 * M U ≤ mas U (cell (5 * m) i) := fun i hi => by
    refine le_trans ?_ (h1 i hi)
    have h3 : 8 ≤ σ ^ 2 * m ^ 2 := by
      have h4 : 0 ≤ 12 + m₁ ^ 2 := by positivity
      have h5 : 8 / σ ^ 2 ≤ m ^ 2 := by rw [hm2]; linarith
      rwa [div_le_iff₀ (by positivity), mul_comm] at h5
    rw [← hm2]; linarith
  refine ⟨H, ?_, hη, h2.trans ?_⟩
  · have h3 : (H.card : ℝ) * (σ ^ 2 / 4 * M U) ≤ M U := by
      rw [← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum H _ _ hη).trans ?_
      refine (sum_cells_le (by linarith) H (integrable_mas U) fun _ => sq_nonneg _).trans (le_of_eq (mas_univ U))
    have h4 : (H.card : ℝ) ≤ 4 / σ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h5 : ((H.card : ℝ) * σ ^ 2) * M U ≤ 4 * M U := by linarith
      exact le_of_mul_le_mul_right h5 (by linarith)
    exact_mod_cast h4.trans (Nat.le_ceil _)
  · have e1 : √(σ ^ 2 * m ^ 2) = σ * m := by rw [← mul_pow]; exact Real.sqrt_sq (by positivity)
    rw [e1, ← hm2]
    have h3 : P U + 1 ≤ (C₁ + 1) * m := by nlinarith
    have h4 : C * (σ * m + 1) * (P U + 1) ≤ C * (σ * m + 1) * ((C₁ + 1) * m) := by gcongr
    have h5 : C * (σ * m) * ((C₁ + 1) * m) = ε / 4 * m ^ 2 := by rw [hσ]; field_simp
    have h6 : (C * (C₁ + 1) + 1) * m ≤ ε / 4 * m ^ 2 := by
      have h7 : m₁ * m ≤ m * m := by gcongr
      have h8 : C * (C₁ + 1) + 1 = ε / 4 * m₁ := by rw [hm₁]; field_simp
      rw [h8]
      nlinarith
    have h9 : 0 ≤ ε * m ^ 2 := by positivity
    nlinarith

end ReyesMath.GC134
