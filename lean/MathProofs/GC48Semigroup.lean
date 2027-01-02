import MathProofs.SwiftHohenbergL2

/-!
# GC48: resolvent bounds, spectral mapping and the semigroup of `L = μ - (1 + Δ)²`

The operator, its spectrum, the semigroup and its generator are in `SwiftHohenbergL2`.  This file adds

* `norm_resolvent`: `‖(z - L)⁻¹‖ = 1 / dist(z, σ(L))` for every `z` in the resolvent set;
* `spectrum_Sr`: `σ(e^{tL}) = {0} ∪ e^{tσ(L)}` for `t > 0`;
* `gc48`: all statements together for `L = μ - (1 + Δ)²` on `L²(ℝ²)`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
noncomputable section
namespace ReyesMath.GC48
open Sobolev SpectralConc FMult SH

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-! ### The spectrum of a bounded multiplier -/

/-- `T` is the Fourier multiplier with symbol `m`. -/
def IsMult (T : L2 d →L[ℂ] L2 d) (m : Rd → ℂ) : Prop :=
  ∀ u, (FU (T u) : Rd → ℂ) =ᵐ[volume] fun ξ => m ξ * FU u ξ

theorem exists_mult {m : Rd → ℂ} (hm : Continuous m) {C : ℝ} (hC : ∀ ξ, ‖m ξ‖ ≤ C) :
    ∃ T : L2 d →L[ℂ] L2 d, IsMult T m :=
  ⟨fmul m hm.aestronglyMeasurable hC, coeFn_FU_fmul m hm.aestronglyMeasurable hC⟩

theorem IsMult.ext {T T' : L2 d →L[ℂ] L2 d} {m m' : Rd → ℂ} (h : IsMult T m) (h' : IsMult T' m')
    (he : ∀ ξ, m ξ = m' ξ) : T = T' := by
  ext1 u; apply FU.injective; apply Lp.ext
  filter_upwards [h u, h' u] with ξ h1 h2
  rw [h1, h2, he]

theorem IsMult.one : IsMult (1 : L2 d →L[ℂ] L2 d) fun _ => 1 := fun u => by
  filter_upwards with ξ
  rw [ContinuousLinearMap.one_apply, one_mul]

theorem IsMult.mul {T T' : L2 d →L[ℂ] L2 d} {m m' : Rd → ℂ} (h : IsMult T m) (h' : IsMult T' m') :
    IsMult (T * T') fun ξ => m ξ * m' ξ := fun u => by
  filter_upwards [h (T' u), h' u] with ξ h1 h2
  rw [ContinuousLinearMap.mul_apply, h1, h2, mul_assoc]

theorem IsMult.sub {T : L2 d →L[ℂ] L2 d} {m : Rd → ℂ} (h : IsMult T m) (z : ℂ) :
    IsMult (algebraMap ℂ (L2 d →L[ℂ] L2 d) z - T) fun ξ => z - m ξ := fun u => by
  have h0 : FU ((algebraMap ℂ (L2 d →L[ℂ] L2 d) z - T) u) = z • FU u - FU (T u) := by
    rw [ContinuousLinearMap.sub_apply, map_sub, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_smul]
  rw [h0]
  filter_upwards [Lp.coeFn_sub (z • FU u) (FU (T u)), Lp.coeFn_smul z (FU u), h u] with ξ h1 h2 h3
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, smul_eq_mul]; ring

theorem IsMult.notMem_spectrum {T : L2 d →L[ℂ] L2 d} {m : Rd → ℂ} (hT : IsMult T m)
    (hm : Continuous m) {z : ℂ} {c : ℝ} (hc : 0 < c) (h : ∀ ξ, c ≤ ‖z - m ξ‖) :
    z ∉ spectrum ℂ T := by
  have hne : ∀ ξ, z - m ξ ≠ 0 := fun ξ h0 => by
    have := h ξ
    rw [h0, norm_zero] at this; linarith
  obtain ⟨B, hB⟩ := exists_mult (d := d) (m := fun ξ => (z - m ξ)⁻¹)
    ((continuous_const.sub hm).inv₀ hne) (C := c⁻¹) fun ξ => by
      rw [norm_inv]; exact inv_anti₀ hc (h ξ)
  rw [spectrum.notMem_iff]
  exact ⟨⟨algebraMap ℂ (L2 d →L[ℂ] L2 d) z - T, B,
    ((hT.sub z).mul hB).ext IsMult.one fun ξ => mul_inv_cancel₀ (hne ξ),
    (hB.mul (hT.sub z)).ext IsMult.one fun ξ => inv_mul_cancel₀ (hne ξ)⟩, rfl⟩

theorem IsMult.mem_spectrum {T : L2 d →L[ℂ] L2 d} {m : Rd → ℂ} (hT : IsMult T m)
    (hm : Continuous m) (ξ₀ : Rd) : m ξ₀ ∈ spectrum ℂ T := by
  by_contra hns
  rw [spectrum.notMem_iff] at hns
  obtain ⟨⟨T', B, hTB, hBT⟩, hT'⟩ := hns
  simp only at hT'
  have hm' : IsMult T' fun ξ => m ξ₀ - m ξ := hT' ▸ hT.sub (m ξ₀)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (‖B‖ + 1)) := ⟨_, rfl⟩
  have hB0 := norm_nonneg B
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuous_iff.1 hm ξ₀ ε hε0
  have hU : MeasurableSet (Metric.ball ξ₀ ρ) := measurableSet_ball
  have hfin : volume (Metric.ball ξ₀ ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : 0 < (volume (Metric.ball ξ₀ ρ)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume ξ₀ hρ).ne' hfin
  obtain ⟨g, hg⟩ : ∃ g, g = ind (Metric.ball ξ₀ ρ) hU hfin := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : L2 d, FU u = g := ⟨FU.symm g, LinearIsometryEquiv.apply_symm_apply _ _⟩
  have hu0 : 0 < ‖u‖ := by
    have h1 : ‖u‖ ^ 2 = (volume (Metric.ball ξ₀ ρ)).toReal := by
      rw [← norm_FU, hu, hg, norm_ind_sq]
    by_contra h
    have h2 : ‖u‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h2] at h1
    linarith [hpos]
  have hTu : ‖T' u‖ ≤ ε * ‖u‖ := by
    rw [← norm_FU (T' u), ← norm_FU u]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hm' u, coeFn_ind (Metric.ball ξ₀ ρ) hU hfin] with ξ h1 h4
    rw [h1, norm_mul]
    by_cases hmem : ξ ∈ Metric.ball ξ₀ ρ
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h5 := hball ξ hmem
      rw [dist_eq_norm, norm_sub_rev] at h5
      exact h5.le
    · have h5 : (FU u : Rd → ℂ) ξ = 0 := by
        rw [hu, hg, h4, Set.indicator_of_notMem hmem]
      rw [h5, norm_zero]; simp
  have h1 : u = B (T' u) := by
    have := congrArg (fun A : L2 d →L[ℂ] L2 d => A u) hBT
    simpa using this.symm
  have h2 : ‖u‖ ≤ ‖B‖ * (ε * ‖u‖) := by
    conv_lhs => rw [h1]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hTu hB0)
  have h3 : ‖B‖ * ε < 1 := by
    rw [hε, mul_one_div, div_lt_one (by positivity)]; linarith
  nlinarith

theorem IsMult.le_norm {T : L2 d →L[ℂ] L2 d} {m : Rd → ℂ} (hT : IsMult T m)
    (hm : Continuous m) (ξ₀ : Rd) : ‖m ξ₀‖ ≤ ‖T‖ := by
  have h4 := spectrum.norm_le_norm_mul_of_mem (hT.mem_spectrum hm ξ₀)
  have h5 : ‖(1 : L2 d →L[ℂ] L2 d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact h4.trans ((mul_le_mul_of_nonneg_left h5 (norm_nonneg _)).trans (mul_one _).le)

theorem IsMult.norm_le {T : L2 d →L[ℂ] L2 d} {m : Rd → ℂ} (hT : IsMult T m) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ξ, ‖m ξ‖ ≤ C) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC0 fun f => ?_
  rw [← norm_FU (T f), ← norm_FU f]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hT f] with ξ h4
  rw [h4, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)

/-! ### Spectral mapping -/

/-- **Spectral mapping**: `σ(e^{tL_r}) = {0} ∪ e^{tσ(L_r)}` for `t > 0`. -/
theorem spectrum_Sr (hd : 1 ≤ d) {r a ks : ℝ} (ha : 0 < a) (hks : 0 ≤ ks) {t : ℝ} (ht : 0 < t) :
    spectrum ℂ (Sr (d := d) r ha.le ks t) =
      insert 0 ((fun z : ℂ => Complex.exp (t * z)) '' uspectrum (Lr (d := d) r ha.le ks)) := by
  have hsym : ∀ ξ : Rd, esr r a ks t ξ = Complex.exp (t * (lamr r a ks ξ : ℂ)) := fun ξ => by
    rw [esr, max_eq_left ht.le]; push_cast; rfl
  have hS : IsMult (Sr (d := d) r ha.le ks t) (esr r a ks t) := FU_Sr r ha.le ks t
  have hsub : (fun z : ℂ => Complex.exp (t * z)) '' uspectrum (Lr (d := d) r ha.le ks) ⊆
      spectrum ℂ (Sr (d := d) r ha.le ks t) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [spectrum_Lr hd ha hks] at hz
    obtain ⟨ξ₀, hξ₀⟩ := exists_lamr_eq hd ha hks hz.2
    have hzr : z = (lamr r a ks ξ₀ : ℂ) := by
      rw [hξ₀]; exact Complex.ext (by simp) (by simp [hz.1])
    show Complex.exp (t * z) ∈ _
    rw [hzr, ← hsym]
    exact hS.mem_spectrum (continuous_esr r a ks t) ξ₀
  refine subset_antisymm ?_ (insert_subset ?_ hsub)
  · intro z hz
    by_contra hcon
    have hz0 : z ≠ 0 := fun h => hcon (h ▸ mem_insert _ _)
    -- the closed half-line segment `[0, e^{tr}]`
    have hK : IsCompact ((fun s : ℝ => (s : ℂ)) '' Icc 0 (Real.exp (t * r))) :=
      isCompact_Icc.image Complex.continuous_ofReal
    have hzK : z ∉ (fun s : ℝ => (s : ℂ)) '' Icc 0 (Real.exp (t * r)) := by
      rintro ⟨s, hs, rfl⟩
      have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h => hz0 (by rw [← h]; simp)
      refine hcon (mem_insert_of_mem _ ⟨((Real.log s / t : ℝ) : ℂ), ?_, ?_⟩)
      · rw [spectrum_Lr hd ha hks]
        refine ⟨Complex.ofReal_im _, ?_⟩
        rw [Complex.ofReal_re, div_le_iff₀ ht, mul_comm r t, Real.log_le_iff_le_exp hs0]
        exact hs.2
      · show Complex.exp (t * ((Real.log s / t : ℝ) : ℂ)) = s
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ ht.ne', ← Complex.ofReal_exp, Real.exp_log hs0]
    have hdist := (hK.isClosed.notMem_iff_infDist_pos ⟨_, 0, ⟨le_rfl, (Real.exp_pos _).le⟩, rfl⟩).1
      hzK
    refine hS.notMem_spectrum (continuous_esr r a ks t) hdist (fun ξ => ?_) hz
    rw [← dist_eq_norm]
    refine Metric.infDist_le_dist_of_mem ⟨Real.exp (t * lamr r a ks ξ), ⟨(Real.exp_pos _).le, ?_⟩, ?_⟩
    · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (lamr_le ha.le r ks ξ) ht.le)
    · rw [hsym]; push_cast; rfl
  · have hcl : IsClosed (spectrum ℂ (Sr (d := d) r ha.le ks t)) := spectrum.isClosed _
    have hlim : Tendsto (fun s : ℝ => Complex.exp (t * (s : ℂ))) atBot (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => Real.exp (t * s)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos ht).2 tendsto_id)
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
      rw [Complex.ofReal_zero] at h2
      refine h2.congr fun s => ?_
      simp [Complex.ofReal_exp]
    refine hcl.mem_of_tendsto hlim ?_
    filter_upwards [eventually_le_atBot r] with s hs
    refine hsub ⟨(s : ℂ), ?_, rfl⟩
    rw [spectrum_Lr hd ha hks]
    exact ⟨Complex.ofReal_im _, by rwa [Complex.ofReal_re]⟩

/-! ### The resolvent norm -/

theorem resolvent_symbol {m : Rd → ℂ} {z : ℂ} (hn0 : ∀ ξ, z - m ξ ≠ 0) {f v w : L2 d}
    (hw : (FU w : Rd → ℂ) =ᵐ[volume] fun ξ => m ξ * FU v ξ) (h : z • v - w = f) :
    (FU v : Rd → ℂ) =ᵐ[volume] fun ξ => (z - m ξ)⁻¹ * FU f ξ := by
  have h3 : FU f = z • FU v - FU w := by rw [← map_smul, ← map_sub, h]
  filter_upwards [hw, Lp.coeFn_sub (z • FU v) (FU w), Lp.coeFn_smul z (FU v)] with ξ h4 h5 h6
  rw [h3, h5, Pi.sub_apply, h6, Pi.smul_apply, h4, smul_eq_mul, ← sub_mul,
    inv_mul_cancel_left₀ (hn0 ξ)]

/-- **Resolvent bound**: for `z` off the spectrum, `z - L_r` has an inverse `R` with
`‖R‖ = 1 / dist(z, σ(L_r))`, and it is the Fourier multiplier `1 / (z - λ_r)`. -/
theorem norm_resolvent (hd : 1 ≤ d) {r a ks : ℝ} (ha : 0 < a) (hks : 0 ≤ ks) {z : ℂ}
    (hz : z ∉ uspectrum (Lr (d := d) r ha.le ks)) :
    ∃ R : L2 d →L[ℂ] L2 d, ∃ hR : ∀ f, R f ∈ (Lr (d := d) r ha.le ks).domain,
      (∀ f, z • R f - Lr r ha.le ks ⟨R f, hR f⟩ = f) ∧
      (∀ u : (Lr (d := d) r ha.le ks).domain, R (z • (u : L2 d) - Lr r ha.le ks u) = u) ∧
      (∀ f, (FU (R f) : Rd → ℂ) =ᵐ[volume] fun ξ => (z - (lamr r a ks ξ : ℂ))⁻¹ * FU f ξ) ∧
      ‖R‖ = (Metric.infDist z (uspectrum (Lr (d := d) r ha.le ks)))⁻¹ := by
  have hz' := hz
  rw [spectrum_Lr hd ha hks] at hz ⊢
  have hcl : IsClosed {z : ℂ | z.im = 0 ∧ z.re ≤ r} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le Complex.continuous_re continuous_const)
  have hne : ({z : ℂ | z.im = 0 ∧ z.re ≤ r}).Nonempty := ⟨(r : ℂ), by simp⟩
  have hδ := (hcl.notMem_iff_infDist_pos hne).1 hz
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = Metric.infDist z {z : ℂ | z.im = 0 ∧ z.re ≤ r} := ⟨_, rfl⟩
  rw [← hδe] at hδ ⊢
  have hge : ∀ ξ : Rd, δ ≤ ‖z - (lamr r a ks ξ : ℂ)‖ := fun ξ => by
    rw [← dist_eq_norm, hδe]
    exact Metric.infDist_le_dist_of_mem ⟨Complex.ofReal_im _, by
      rw [Complex.ofReal_re]; exact lamr_le ha.le r ks ξ⟩
  have hn0 : ∀ ξ : Rd, z - (lamr r a ks ξ : ℂ) ≠ 0 := fun ξ h0 => by
    have := hge ξ
    rw [h0, norm_zero] at this; linarith
  obtain ⟨s, hs, hsd⟩ := hcl.exists_infDist_eq_dist hne z
  obtain ⟨ξ₀, hξ₀⟩ := exists_lamr_eq hd ha hks hs.2
  have hs' : s = (lamr r a ks ξ₀ : ℂ) := by
    rw [hξ₀]; exact Complex.ext (by simp) (by simp [hs.1])
  have hmc : Continuous fun ξ : Rd => (z - (lamr r a ks ξ : ℂ))⁻¹ :=
    (continuous_const.sub (Complex.continuous_ofReal.comp (continuous_lamr r a ks))).inv₀ hn0
  obtain ⟨R, hR, h1, h2⟩ : IsResolvent (Lr (d := d) r ha.le ks) z := not_not.1 hz'
  have hFU : ∀ f, (FU (R f) : Rd → ℂ) =ᵐ[volume] fun ξ => (z - (lamr r a ks ξ : ℂ))⁻¹ * FU f ξ :=
    fun f => resolvent_symbol hn0 (FU_Lr r ha.le ks ⟨R f, hR f⟩) (h1 f)
  refine ⟨R, hR, h1, h2, hFU, ?_⟩
  have hM : IsMult R fun ξ => (z - (lamr r a ks ξ : ℂ))⁻¹ := hFU
  refine le_antisymm (hM.norm_le (inv_nonneg.2 hδ.le) fun ξ => ?_) ?_
  · rw [norm_inv]; exact inv_anti₀ hδ (hge ξ)
  · have h4 := hM.le_norm hmc ξ₀
    rw [norm_inv, ← hs', ← dist_eq_norm, ← hsd, ← hδe] at h4
    exact h4

/-! ### The combined statement -/

/-- `L = μ - (1 + Δ)²` on `L²(ℝ²)` with domain `H⁴(ℝ²)`. -/
def L (μ : ℝ) : L2 2 →ₗ.[ℂ] L2 2 := Lr μ zero_le_one 1

/-- `e^{tL}`. -/
def S (μ t : ℝ) : L2 2 →L[ℂ] L2 2 := Sr μ zero_le_one 1 t

/-- **GC48.** -/
theorem gc48 (μ : ℝ) :
    -- exact Fourier multiplier correspondence, and the maximal domain
    (∀ u : (L μ).domain, (FU (L μ u) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      fun ξ => ((μ - (1 - ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * FU (u : L2 2) ξ) ∧
    (∀ u : L2 2, u ∈ (L μ).domain ↔
      MemLp (fun ξ => (((‖ξ‖ ^ 2 - 1) ^ 2 : ℝ) : ℂ) * FU u ξ) 2 volume) ∧
    -- spectrum and resolvent bound
    uspectrum (L μ) = {z : ℂ | z.im = 0 ∧ z.re ≤ μ} ∧
    (∀ z ∉ uspectrum (L μ), ∃ R : L2 2 →L[ℂ] L2 2, ∃ hR : ∀ f, R f ∈ (L μ).domain,
      (∀ f, z • R f - L μ ⟨R f, hR f⟩ = f) ∧
      (∀ u : (L μ).domain, R (z • (u : L2 2) - L μ u) = u) ∧
      ‖R‖ = (Metric.infDist z (uspectrum (L μ)))⁻¹) ∧
    -- strongly continuous semigroup with its growth bound
    S μ 0 = ContinuousLinearMap.id ℂ _ ∧
    (∀ s t, 0 ≤ s → 0 ≤ t → S μ (s + t) = (S μ s).comp (S μ t)) ∧
    (∀ u, Continuous fun t => S μ t u) ∧
    (∀ t, 0 ≤ t → ‖S μ t‖ = Real.exp (μ * t)) ∧
    -- its generator is exactly `L`
    (∀ u w : L2 2, Tendsto (fun h : ℝ => ((h⁻¹ : ℝ) : ℂ) • (S μ h u - u)) (𝓝[>] 0) (𝓝 w) ↔
      ∃ hu : u ∈ (L μ).domain, L μ ⟨u, hu⟩ = w) ∧
    -- spectral mapping
    (∀ t, 0 < t → spectrum ℂ (S μ t) =
      insert 0 ((fun z : ℂ => Complex.exp (t * z)) '' uspectrum (L μ))) := by
  have h2 : 1 ≤ 2 := by norm_num
  refine ⟨fun u => ?_, fun u => ?_, spectrum_Lr h2 one_pos zero_le_one, fun z hz => ?_,
    Sr_zero μ zero_le_one 1, fun s t hs ht => Sr_add μ zero_le_one 1 hs ht,
    fun u => continuous_Sr one_pos one_pos u, fun t ht => opNorm_Sr h2 zero_le_one zero_le_one ht,
    fun u w => ⟨generator_domain one_pos, ?_⟩, fun t ht => spectrum_Sr h2 one_pos zero_le_one ht⟩
  · filter_upwards [FU_Lr μ zero_le_one 1 u] with ξ hξ
    refine hξ.trans ?_
    congr 2
    simp only [lamr, psym]
    ring
  · refine (inH_two_iff 1 u).trans ?_
    simp only [psym, one_pow]
  · obtain ⟨R, hR, h3, h4, _, h5⟩ := norm_resolvent h2 one_pos zero_le_one hz
    exact ⟨R, hR, h3, h4, h5⟩
  · rintro ⟨hu, rfl⟩
    exact generator zero_le_one hu

end ReyesMath.GC48
