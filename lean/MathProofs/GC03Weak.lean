import MathProofs.GC03Commutator

/-!
# Weak energy solutions of the mixed-power polyharmonic equation

`WeakSol p δ β γ r s T u` states that `u` is a weak energy solution on `[0,T]` of
`i u_t = δ (-Δ)^p u - β |u|^{r-1} u + γ |u|^{s-1} u`: the energy space, the mass and energy
inequalities, and the equation tested with every element of the energy space.  No uniqueness,
strong continuity or conservation law is assumed.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The nonlinearity `γ|z|^{s-1}z - β|z|^{r-1}z`. -/
def Fnl (β γ r s : ℝ) (z : ℂ) : ℂ := ((γ * ‖z‖ ^ (s - 1) - β * ‖z‖ ^ (r - 1) : ℝ) : ℂ) * z

/-- The pairing of the nonlinearity with a test function. -/
def pr (β γ r s : ℝ) (u η : L2 d) : ℂ := ∫ x, Fnl β γ r s (u x) * conj (η x)

/-- The right-hand side of the equation, tested with `η`. -/
def rhs (p : ℕ) (δ β γ r s : ℝ) (u η : L2 d) : ℂ :=
  -I * ((δ : ℂ) * form p u η + pr β γ r s u η)

/-- The energy. -/
def energy (p : ℕ) (δ β γ r s : ℝ) (u : L2 d) : ℝ :=
  δ / 2 * Kin p u - β / (r + 1) * Pw (r + 1) u + γ / (s + 1) * Pw (s + 1) u

/-- Weak energy solutions on `[0,T]`. -/
structure WeakSol (p : ℕ) (δ β γ r s T : ℝ) (u : ℝ → L2 d) : Prop where
  mem : ∀ t ∈ Icc 0 T, InX p s (u t)
  mass : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ ‖u 0‖
  energy : ∀ t ∈ Icc 0 T, energy p δ β γ r s (u t) ≤ energy p δ β γ r s (u 0)
  int : ∀ η, InX p s η → IntervalIntegrable (fun t => rhs p δ β γ r s (u t) η) volume 0 T
  weak : ∀ η, InX p s η → ∀ t ∈ Icc 0 T,
    inner ℂ η (u t) - inner ℂ η (u 0) = ∫ τ in (0 : ℝ)..t, rhs p δ β γ r s (u τ) η

theorem WeakSol.restrict {p : ℕ} {δ β γ r s T T' : ℝ} {u : ℝ → L2 d}
    (h : WeakSol p δ β γ r s T u) (h0 : 0 ≤ T') (hT : T' ≤ T) : WeakSol p δ β γ r s T' u where
  mem t ht := h.mem t ⟨ht.1, ht.2.trans hT⟩
  mass t ht := h.mass t ⟨ht.1, ht.2.trans hT⟩
  energy t ht := h.energy t ⟨ht.1, ht.2.trans hT⟩
  int η hη := (h.int η hη).mono_set (by
    rw [uIcc_of_le h0, uIcc_of_le (h0.trans hT)]; exact Icc_subset_Icc_right hT)
  weak η hη t ht := h.weak η hη t ⟨ht.1, ht.2.trans hT⟩

/-- Bounded sets of the energy space. -/
def Bd (p : ℕ) (s B : ℝ) : Set (L2 d) :=
  {η | InX p s η ∧ ‖η‖ ≤ B ∧ Kin p η ≤ B ∧ Pw (s + 1) η ≤ B}

/-! ### Integrability and bounds of the pairings -/

theorem norm_Fnl_le (β γ r s : ℝ) (z : ℂ) :
    ‖Fnl β γ r s z‖ ≤ (|γ| * ‖z‖ ^ (s - 1) + |β| * ‖z‖ ^ (r - 1)) * ‖z‖ := by
  rw [Fnl, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (le_of_eq ?_)) (norm_nonneg _)
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]

theorem pow_pred_mul {q x : ℝ} (hq : 1 < q) (hx : 0 ≤ x) : x ^ (q - 1) * x = x ^ q := by
  have := Real.rpow_add_of_nonneg hx (by linarith : 0 ≤ q - 1) zero_le_one
  rw [Real.rpow_one, sub_add_cancel] at this; exact this.symm

theorem norm_Fnl_mul_le {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (z w : ℂ) :
    ‖Fnl β γ r s z * conj w‖ ≤ (|γ| + |β|) *
      (‖z‖ ^ 2 + ‖w‖ ^ 2 + ‖z‖ ^ (s + 1) + ‖w‖ ^ (s + 1)) := by
  have hz := norm_nonneg z
  have hw := norm_nonneg w
  rw [norm_mul, RCLike.norm_conj]
  have h1 := mix_pow (by linarith : 0 < s) hz hw one_pos
  have h2 := mix_pow (by linarith : 0 < r) hz hw one_pos
  rw [Real.one_rpow, one_mul, one_mul] at h1 h2
  have h3 := mid_pow hr hrs hz
  have h4 := mid_pow hr hrs hw
  have h5 := Real.rpow_nonneg hz (s + 1)
  have h6 := Real.rpow_nonneg hw (s + 1)
  calc _ ≤ (|γ| * ‖z‖ ^ (s - 1) + |β| * ‖z‖ ^ (r - 1)) * ‖z‖ * ‖w‖ :=
        mul_le_mul_of_nonneg_right (norm_Fnl_le β γ r s z) hw
    _ = |γ| * (‖z‖ ^ s * ‖w‖) + |β| * (‖z‖ ^ r * ‖w‖) := by
        rw [← pow_pred_mul (by linarith : 1 < s) hz, ← pow_pred_mul hr hz]; ring
    _ ≤ |γ| * (‖z‖ ^ 2 + ‖w‖ ^ 2 + ‖z‖ ^ (s + 1) + ‖w‖ ^ (s + 1)) +
        |β| * (‖z‖ ^ 2 + ‖w‖ ^ 2 + ‖z‖ ^ (s + 1) + ‖w‖ ^ (s + 1)) := by
        gcongr
        · nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖]
        · linarith
    _ = _ := by ring

theorem continuous_Fnl {β γ r s : ℝ} (hr : 1 < r) (hs : 1 < s) : Continuous (Fnl β γ r s) := by
  unfold Fnl
  refine (Complex.continuous_ofReal.comp ?_).mul continuous_id
  exact (continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr (by linarith))).sub
    (continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr (by linarith)))

theorem pr_int {p : ℕ} {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) {u η : L2 d} (hu : InX p s u)
    (hη : InX p s η) : Integrable fun x => Fnl β γ r s (u x) * conj (η x) := by
  refine ((((integrable_norm_sq_L2 u).add (integrable_norm_sq_L2 η)).add hu.pow).add
    hη.pow |>.const_mul (|γ| + |β|)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((continuous_Fnl hr (hr.trans hrs)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable η))
  · exact norm_Fnl_mul_le hr hrs _ _

theorem norm_pr_le {p : ℕ} {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) {u η : L2 d}
    (hu : InX p s u) (hη : InX p s η) : ‖pr β γ r s u η‖ ≤
      (|γ| + |β|) * (‖u‖ ^ 2 + ‖η‖ ^ 2 + Pw (s + 1) u + Pw (s + 1) η) := by
  have h1 : Integrable fun x => ‖u x‖ ^ 2 + ‖η x‖ ^ 2 :=
    (integrable_norm_sq_L2 u).add (integrable_norm_sq_L2 η)
  have h2 : Integrable fun x => ‖u x‖ ^ 2 + ‖η x‖ ^ 2 + ‖u x‖ ^ (s + 1) := h1.add hu.pow
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (pr_int hr hrs hu hη).norm
    ((h2.add hη.pow).const_mul (|γ| + |β|)) fun x => norm_Fnl_mul_le hr hrs _ _).trans
      (le_of_eq ?_))
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add h2 hη.pow, integral_add h1 hu.pow,
    integral_add (integrable_norm_sq_L2 u) (integrable_norm_sq_L2 η), ← SpectralConc.norm_sq_L2,
    ← SpectralConc.norm_sq_L2]
  rfl

theorem norm_form_mul (p : ℕ) (u η : L2 d) (ξ : Rd) :
    ‖((freq ξ ^ (2 * p) : ℝ) : ℂ) * (fourierL2 u ξ * conj (fourierL2 η ξ))‖ =
      freq ξ ^ (2 * p) * (‖fourierL2 u ξ‖ * ‖fourierL2 η ξ‖) := by
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (freq_nonneg _) _)]

theorem aesm_form (p : ℕ) (u η : L2 d) : AEStronglyMeasurable (fun ξ =>
    ((freq ξ ^ (2 * p) : ℝ) : ℂ) * (fourierL2 u ξ * conj (fourierL2 η ξ))) volume :=
  (Complex.continuous_ofReal.comp (continuous_freq.pow _)).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable _).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)))

theorem form_int {p : ℕ} {s : ℝ} {u η : L2 d} (hu : InX p s u) (hη : InX p s η) :
    Integrable fun ξ => ((freq ξ ^ (2 * p) : ℝ) : ℂ) * (fourierL2 u ξ * conj (fourierL2 η ξ)) := by
  refine (hu.kin.add hη.kin).mono' (aesm_form p u η) (Eventually.of_forall fun ξ => ?_)
  rw [norm_form_mul, Pi.add_apply, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (freq_nonneg _) _)
  nlinarith [sq_nonneg (‖fourierL2 u ξ‖ - ‖fourierL2 η ξ‖), sq_nonneg ‖fourierL2 u ξ‖,
    sq_nonneg ‖fourierL2 η ξ‖]

theorem norm_form_le {p : ℕ} {s : ℝ} {u η : L2 d} (hu : InX p s u) (hη : InX p s η) :
    ‖form p u η‖ ≤ Kin p u + Kin p η := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [Kin, Kin, ← integral_add hu.kin hη.kin]
  refine integral_mono (form_int hu hη).norm (hu.kin.add hη.kin) fun ξ => ?_
  simp only
  rw [norm_form_mul, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (freq_nonneg _) _)
  nlinarith [sq_nonneg (‖fourierL2 u ξ‖ - ‖fourierL2 η ξ‖), sq_nonneg ‖fourierL2 u ξ‖,
    sq_nonneg ‖fourierL2 η ξ‖]

theorem rhs_bound {p : ℕ} {δ β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (B : ℝ) :
    ∃ C : ℝ, ∀ u ∈ Bd (d := d) p s B, ∀ η ∈ Bd (d := d) p s B, ‖rhs p δ β γ r s u η‖ ≤ C := by
  refine ⟨|δ| * (B + B) + (|γ| + |β|) * (B ^ 2 + B ^ 2 + B + B), fun u hu η hη => ?_⟩
  rw [rhs, norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_pr_le hr hrs hu.1 hη.1).trans ?_))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_form_le hu.1 hη.1).trans
      (add_le_add hu.2.2.1 hη.2.2.1)) (abs_nonneg _)
  · have h1 := pow_le_pow_left₀ (norm_nonneg _) hu.2.1 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hη.2.1 2
    have h3 := hu.2.2.2
    have h4 := hη.2.2.2
    gcongr

/-! ### Weak continuity of the pairings on bounded sets -/

theorem tail_small {a h : Rd → ℝ} (ha : Integrable a) (ha0 : ∀ x, 0 ≤ a x)
    (hh : AEStronglyMeasurable h volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ Integrable (fun x => if (n : ℝ) < h x then a x else 0) ∧
      ∫ x, (if (n : ℝ) < h x then a x else 0) ≤ ε := by
  have hm : ∀ n : ℕ, AEStronglyMeasurable (fun x => if (n : ℝ) < h x then a x else 0) volume := by
    intro n
    have h1 : NullMeasurableSet {x | (n : ℝ) < h x} volume :=
      nullMeasurableSet_lt aemeasurable_const hh.aemeasurable
    have h2 := (ha.aestronglyMeasurable.aemeasurable.indicator₀ h1).aestronglyMeasurable
    refine h2.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : (n : ℝ) < h x <;> simp [hx]
  have hb : ∀ (n : ℕ) x, ‖if (n : ℝ) < h x then a x else 0‖ ≤ a x := by
    intro n x
    by_cases hx : (n : ℝ) < h x
    · rw [if_pos hx, Real.norm_of_nonneg (ha0 x)]
    · rw [if_neg hx, norm_zero]; exact ha0 x
  have h3 : Tendsto (fun n : ℕ => ∫ x, (if (n : ℝ) < h x then a x else 0)) atTop (𝓝 0) := by
    have h4 := tendsto_integral_of_dominated_convergence (F := fun (n : ℕ) x =>
      if (n : ℝ) < h x then a x else 0) (f := fun _ => (0 : ℝ)) a hm ha
      (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (h x)
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [if_neg (not_lt.2 (hN.trans (by exact_mod_cast hn)))])
    simpa using h4
  obtain ⟨n, hn, hn1⟩ := ((h3.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
  exact ⟨n, hn1, ha.mono' (hm n) (Eventually.of_forall (hb n)), hn.le⟩

theorem form_approx {p : ℕ} {s : ℝ} {g : L2 d} (hg : InX p s g) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : L2 d, ∀ η ∈ Bd (d := d) p s B, ‖form p g η - inner ℂ η ζ‖ ≤ ε := by
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ⁻¹ * B ≤ ε / 2 := by
    refine ⟨2 * (|B| + 1) / ε, by positivity, ?_⟩
    rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [le_abs_self B, abs_nonneg B]
  obtain ⟨n, hn1, hni, hn⟩ := tail_small hg.kin (fun ξ => mul_nonneg
    (pow_nonneg (freq_nonneg ξ) _) (sq_nonneg _)) continuous_freq.aestronglyMeasurable
    (show 0 < ε / (2 * κ) by positivity)
  obtain ⟨m, hm⟩ : ∃ m : Rd → ℂ, m = fun ξ =>
    if (n : ℝ) < freq ξ then 0 else ((freq ξ ^ (2 * p) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hmm : AEStronglyMeasurable m volume := by
    rw [hm]
    exact (Measurable.ite (measurableSet_lt measurable_const continuous_freq.measurable)
      measurable_const (Complex.continuous_ofReal.comp
        (continuous_freq.pow _)).measurable).aestronglyMeasurable
  have hmb : ∀ ξ, ‖m ξ‖ ≤ (n : ℝ) ^ (2 * p) := by
    intro ξ
    rw [hm]; simp only
    split_ifs with h
    · rw [norm_zero]; positivity
    · rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (freq_nonneg _) _)]
      exact pow_le_pow_left₀ (freq_nonneg _) (not_lt.1 h) _
  refine ⟨fourierL2.symm (mulL2 m hmm hmb (fourierL2 g)), fun η hη => ?_⟩
  have h1 : inner ℂ η (fourierL2.symm (mulL2 m hmm hmb (fourierL2 g))) =
      ∫ ξ, m ξ * (fourierL2 g ξ * conj (fourierL2 η ξ)) := by
    rw [← fourierL2.inner_map_map, LinearIsometryEquiv.apply_symm_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulL2 hmm hmb (fourierL2 g)] with ξ hξ
    rw [hξ, RCLike.inner_apply]; ring
  have hb : ∀ ξ, ‖((freq ξ ^ (2 * p) : ℝ) : ℂ) * (fourierL2 g ξ * conj (fourierL2 η ξ)) -
      m ξ * (fourierL2 g ξ * conj (fourierL2 η ξ))‖ ≤
      κ * (if (n : ℝ) < freq ξ then freq ξ ^ (2 * p) * ‖fourierL2 g ξ‖ ^ 2 else 0) +
        κ⁻¹ * (freq ξ ^ (2 * p) * ‖fourierL2 η ξ‖ ^ 2) := by
    intro ξ
    have h0 : 0 ≤ freq ξ ^ (2 * p) := pow_nonneg (freq_nonneg _) _
    rw [hm]; simp only
    split_ifs with h
    · rw [zero_mul, sub_zero, norm_form_mul]
      have h2 : ‖fourierL2 g ξ‖ * ‖fourierL2 η ξ‖ ≤
          κ * ‖fourierL2 g ξ‖ ^ 2 + κ⁻¹ * ‖fourierL2 η ξ‖ ^ 2 := by
        have h3 : 0 ≤ κ⁻¹ * (κ * ‖fourierL2 g ξ‖ - ‖fourierL2 η ξ‖) ^ 2 := by positivity
        have h4 : κ⁻¹ * (κ * ‖fourierL2 g ξ‖ - ‖fourierL2 η ξ‖) ^ 2 =
            κ * ‖fourierL2 g ξ‖ ^ 2 + κ⁻¹ * ‖fourierL2 η ξ‖ ^ 2 -
              2 * (‖fourierL2 g ξ‖ * ‖fourierL2 η ξ‖) := by field_simp; ring
        nlinarith [mul_nonneg (norm_nonneg (fourierL2 g ξ)) (norm_nonneg (fourierL2 η ξ))]
      calc _ ≤ _ := mul_le_mul_of_nonneg_left h2 h0
        _ = _ := by ring
    · rw [sub_self, norm_zero, mul_zero, zero_add]; positivity
  have hmi : Integrable fun ξ => m ξ * (fourierL2 g ξ * conj (fourierL2 η ξ)) := by
    have h3 := L2.integrable_inner (𝕜 := ℂ) (fourierL2 η) (mulL2 m hmm hmb (fourierL2 g))
    refine h3.congr ?_
    filter_upwards [coeFn_mulL2 hmm hmb (fourierL2 g)] with ξ hξ
    rw [hξ, RCLike.inner_apply]; ring
  rw [h1, form, ← integral_sub (form_int hg hη.1) hmi]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((form_int hg hη.1).sub hmi).norm ((hni.const_mul κ).add (hη.1.kin.const_mul κ⁻¹)) hb).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add (hni.const_mul κ) (hη.1.kin.const_mul κ⁻¹), integral_const_mul, integral_const_mul]
  have h5 : κ * (ε / (2 * κ)) = ε / 2 := by field_simp
  have h6 := mul_le_mul_of_nonneg_left hn hκ0.le
  have h7 := mul_le_mul_of_nonneg_left hη.2.2.1 (inv_nonneg.2 hκ0.le)
  rw [Kin] at h7
  linarith

theorem pr_approx {p : ℕ} {β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) {g : L2 d} (hg : InX p s g)
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : L2 d, ∀ η ∈ Bd (d := d) p s B, ‖pr β γ r s g η - inner ℂ η ζ‖ ≤ ε := by
  have hs : 1 < s := hr.trans hrs
  obtain ⟨A, hA⟩ : ∃ A, A = |γ| + |β| + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ A * (κ ^ (-s) * B) ≤ ε / 2 := by
    have h1 : Tendsto (fun κ : ℝ => A * (κ ^ (-s) * B)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by linarith : 0 < s)).mul_const B).const_mul A
      simpa using this
    obtain ⟨κ, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (half_pos hε))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨κ, h3, h2.le⟩
  obtain ⟨n, hn1, hni, hn⟩ := tail_small hg.pow (fun x => Real.rpow_nonneg (norm_nonneg _) _)
    (Lp.aestronglyMeasurable g).norm (show 0 < ε / (2 * (A * κ)) by positivity)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨m, hm⟩ : ∃ m : Rd → ℂ, m = fun x => if (n : ℝ) < ‖g x‖ then 0 else
    ((γ * ‖g x‖ ^ (s - 1) - β * ‖g x‖ ^ (r - 1) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hmm : AEStronglyMeasurable m volume := by
    have h1 : Measurable fun t : ℝ => if (n : ℝ) < t then (0 : ℂ) else
        ((γ * t ^ (s - 1) - β * t ^ (r - 1) : ℝ) : ℂ) := by
      refine Measurable.ite measurableSet_Ioi measurable_const ?_
      exact Complex.measurable_ofReal.comp (((measurable_id.pow_const _).const_mul _).sub
        ((measurable_id.pow_const _).const_mul _))
    rw [hm]
    exact (h1.comp_aemeasurable (Lp.aestronglyMeasurable g).norm.aemeasurable).aestronglyMeasurable
  have hmb : ∀ x, ‖m x‖ ≤ |γ| * (n : ℝ) ^ (s - 1) + |β| * (n : ℝ) ^ (r - 1) := by
    intro x
    rw [hm]; simp only
    split_ifs with h
    · rw [norm_zero]; positivity
    · rw [Complex.norm_real, Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (g x)) _),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (g x)) _)]
      have h2 := Real.rpow_le_rpow (norm_nonneg (g x)) (not_lt.1 h) (by linarith : 0 ≤ s - 1)
      have h3 := Real.rpow_le_rpow (norm_nonneg (g x)) (not_lt.1 h) (by linarith : 0 ≤ r - 1)
      gcongr
  refine ⟨mulL2 m hmm hmb g, fun η hη => ?_⟩
  have h1 : inner ℂ η (mulL2 m hmm hmb g) = ∫ x, m x * g x * conj (η x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulL2 hmm hmb g] with x hx
    rw [hx, RCLike.inner_apply]
  have hmi : Integrable fun x => m x * g x * conj (η x) := by
    have h3 := L2.integrable_inner (𝕜 := ℂ) η (mulL2 m hmm hmb g)
    refine h3.congr ?_
    filter_upwards [coeFn_mulL2 hmm hmb g] with x hx
    rw [hx, RCLike.inner_apply]
  have hb : ∀ x, ‖Fnl β γ r s (g x) * conj (η x) - m x * g x * conj (η x)‖ ≤
      A * κ * (if (n : ℝ) < ‖g x‖ then ‖g x‖ ^ (s + 1) else 0) +
        A * κ ^ (-s) * ‖η x‖ ^ (s + 1) := by
    intro x
    have h0 : 0 ≤ κ ^ (-s) := Real.rpow_nonneg hκ0.le _
    have h00 : 0 ≤ ‖η x‖ ^ (s + 1) := Real.rpow_nonneg (norm_nonneg _) _
    rw [hm]; simp only
    split_ifs with h
    · rw [zero_mul, zero_mul, sub_zero, norm_mul, RCLike.norm_conj]
      have hg1 : 1 ≤ ‖g x‖ := hn1'.trans h.le
      have hg0 := norm_nonneg (g x)
      have h2 : ‖Fnl β γ r s (g x)‖ ≤ A * ‖g x‖ ^ s := by
        refine (norm_Fnl_le β γ r s _).trans ?_
        have h3 : ‖g x‖ ^ (r - 1) ≤ ‖g x‖ ^ (s - 1) :=
          Real.rpow_le_rpow_of_exponent_le hg1 (by linarith)
        have h4 : 0 ≤ ‖g x‖ ^ (s - 1) := Real.rpow_nonneg hg0 _
        rw [← pow_pred_mul hs hg0, ← mul_assoc, hA]
        refine mul_le_mul_of_nonneg_right ?_ hg0
        nlinarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg β)]
      have h5 := mix_pow (by linarith : 0 < s) hg0 (norm_nonneg (η x)) hκ0
      calc _ ≤ A * ‖g x‖ ^ s * ‖η x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = A * (‖g x‖ ^ s * ‖η x‖) := by ring
        _ ≤ A * (κ * ‖g x‖ ^ (s + 1) + κ ^ (-s) * ‖η x‖ ^ (s + 1)) := by gcongr
        _ = _ := by ring
    · rw [Fnl, sub_self, norm_zero, mul_zero, zero_add]; positivity
  rw [h1, pr, ← integral_sub (pr_int hr hrs hg hη.1) hmi]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((pr_int hr hrs hg hη.1).sub hmi).norm ((hni.const_mul (A * κ)).add
      (hη.1.pow.const_mul (A * κ ^ (-s)))) hb).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add (hni.const_mul (A * κ)) (hη.1.pow.const_mul (A * κ ^ (-s))), integral_const_mul,
    integral_const_mul]
  have h5 : A * κ * (ε / (2 * (A * κ))) = ε / 2 := by field_simp
  have h6 := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ A * κ)
  have h7 : A * κ ^ (-s) * Pw (s + 1) η ≤ A * κ ^ (-s) * B :=
    mul_le_mul_of_nonneg_left hη.2.2.2 (mul_nonneg hA0.le (Real.rpow_nonneg hκ0.le _))
  rw [Pw] at h7
  nlinarith [h7, h6, hκ]

/-- On bounded sets of the energy space the right-hand side is weakly continuous in the test
function. -/
theorem tendsto_rhs {p : ℕ} {δ β γ r s : ℝ} (hr : 1 < r) (hrs : r < s) {g : L2 d}
    (hg : InX p s g) {B : ℝ} {ι : Type*} {l : Filter ι} {z : ι → L2 d} {z₀ : L2 d}
    (hz : ∀ᶠ i in l, z i ∈ Bd (d := d) p s B) (hz₀ : z₀ ∈ Bd (d := d) p s B)
    (hw : ∀ ζ : L2 d, Tendsto (fun i => inner ℂ (z i) ζ) l (𝓝 (inner ℂ z₀ ζ))) :
    Tendsto (fun i => rhs p δ β γ r s g (z i)) l (𝓝 (rhs p δ β γ r s g z₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ζ₁, h1⟩ := form_approx hg B (show 0 < ε / (8 * (|δ| + 1)) by positivity)
  obtain ⟨ζ₂, h2⟩ := pr_approx (β := β) (γ := γ) hr hrs hg B (show 0 < ε / 8 by positivity)
  have hap : ∀ η ∈ Bd (d := d) p s B,
      ‖rhs p δ β γ r s g η - -I * inner ℂ η ((δ : ℂ) • ζ₁ + ζ₂)‖ ≤ ε / 4 := by
    intro η hη
    have e : rhs p δ β γ r s g η - -I * inner ℂ η ((δ : ℂ) • ζ₁ + ζ₂) =
        -I * ((δ : ℂ) * (form p g η - inner ℂ η ζ₁) + (pr β γ r s g η - inner ℂ η ζ₂)) := by
      rw [rhs, inner_add_right, inner_smul_right]; ring
    rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h3 := mul_le_mul_of_nonneg_left (h1 η hη) (abs_nonneg δ)
    have h4 : |δ| * (ε / (8 * (|δ| + 1))) ≤ ε / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [abs_nonneg δ]
    linarith [h2 η hη]
  have h3 := (Metric.tendsto_nhds.1 ((hw ((δ : ℂ) • ζ₁ + ζ₂)).const_mul (-I))) (ε / 4) (by positivity)
  filter_upwards [hz, h3] with i hi h4
  rw [dist_eq_norm] at h4 ⊢
  have h5 := hap _ hi
  have h6 := hap _ hz₀
  rw [norm_sub_rev] at h6
  calc ‖rhs p δ β γ r s g (z i) - rhs p δ β γ r s g z₀‖
      = ‖(rhs p δ β γ r s g (z i) - -I * inner ℂ (z i) ((δ : ℂ) • ζ₁ + ζ₂)) +
          (-I * inner ℂ (z i) ((δ : ℂ) • ζ₁ + ζ₂) - -I * inner ℂ z₀ ((δ : ℂ) • ζ₁ + ζ₂)) +
          (-I * inner ℂ z₀ ((δ : ℂ) • ζ₁ + ζ₂) - rhs p δ β γ r s g z₀)‖ := by congr 1; ring
    _ ≤ _ := norm_add₃_le
    _ < ε := by linarith

end ReyesMath.GC03
