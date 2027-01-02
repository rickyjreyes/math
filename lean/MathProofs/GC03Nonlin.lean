import MathProofs.GC03Fixed

/-!
# The nonlinear term and the energy in the limit
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal NNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The pairing of the truncated power with a test function, pointwise. -/
theorem tp_pair_le {a : ℝ} (ha : 0 < a) (N : ℕ) {K : ℝ} (hK : 0 < K) (z y : ℂ) :
    ‖tp a N z * conj y‖ ≤ K * (2 * (a + 1) * th a N (‖z‖ ^ 2)) +
      K ^ (-(2 * a + 1)) * ‖y‖ ^ (2 * a + 2) := by
  rw [norm_mul, RCLike.norm_conj, norm_tp (Nat.cast_nonneg _)]
  exact tp_young ha (Nat.cast_nonneg _) (norm_nonneg _) (norm_nonneg _) hK

/-- A uniform bound for the pairing with the truncated nonlinearity. -/
theorem nl_pair_le {r s : ℝ} (hr : 1 < r) (hrs : r < s) (β γ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (z y : ℂ),
      ‖(γ * tp ((s - 1) / 2) N z - β * tp ((r - 1) / 2) N z) * conj y‖ ≤
        κ * (th ((s - 1) / 2) N (‖z‖ ^ 2) + ‖z‖ ^ 2) + C * (‖y‖ ^ 2 + ‖y‖ ^ (s + 1)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = (s - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (r - 1) / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  obtain ⟨C₁, hC₁, h1⟩ := th_interp hb0 (by rw [ha, hb]; linarith : b < a) one_pos
  rw [← ha, ← hb]
  have ea : 2 * a + 2 = s + 1 := by rw [ha]; ring
  have eb : 2 * b + 2 = r + 1 := by rw [hb]; ring
  obtain ⟨S, hS⟩ : ∃ S, S = |γ| * (2 * (a + 1)) + |β| * (2 * (b + 1)) * (1 + C₁) + 1 := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = κ / S := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hKS : K * S = κ := by rw [hK]; field_simp
  refine ⟨|γ| * K ^ (-(2 * a + 1)) + |β| * K ^ (-(2 * b + 1)), by positivity, fun N z y => ?_⟩
  have h2 := tp_pair_le ha0 N hK0 z y
  have h3 := tp_pair_le hb0 N hK0 z y
  rw [ea] at h2
  rw [eb] at h3
  have h4 := h1 N (Nat.cast_nonneg _) (‖z‖ ^ 2) (sq_nonneg _)
  have h5 := th_nonneg (a := a) (N := N) (Nat.cast_nonneg _) (sq_nonneg ‖z‖)
  have h6 := mid_pow hr hrs (norm_nonneg y)
  have h7 : 0 ≤ K ^ (-(2 * a + 1)) := by positivity
  have h8 : 0 ≤ K ^ (-(2 * b + 1)) := by positivity
  have h9 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
  have h10 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  have e : (γ * tp a N z - β * tp b N z) * conj y =
      (γ : ℂ) * (tp a N z * conj y) - (β : ℂ) * (tp b N z * conj y) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul (γ : ℂ) _, norm_mul (β : ℂ) _, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  obtain ⟨X, hX⟩ : ∃ X, X = th a N (‖z‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ‖y‖ ^ 2 + ‖y‖ ^ (s + 1) := ⟨_, rfl⟩
  rw [← hX] at h2 h4 h5 ⊢
  rw [← hY] at h6 ⊢
  have g1 : |γ| * ‖tp a N z * conj y‖ ≤ |γ| * (K * (2 * (a + 1) * X) + K ^ (-(2 * a + 1)) * Y) := by
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (abs_nonneg _)
    have : ‖y‖ ^ (s + 1) ≤ Y := by rw [hY]; linarith
    gcongr
  have g2 : |β| * ‖tp b N z * conj y‖ ≤
      |β| * (K * (2 * (b + 1) * (X + C₁ * ‖z‖ ^ 2)) + K ^ (-(2 * b + 1)) * Y) := by
    refine mul_le_mul_of_nonneg_left (h3.trans ?_) (abs_nonneg _)
    rw [one_mul] at h4
    gcongr
  have g3 : |γ| * (K * (2 * (a + 1) * X)) + |β| * (K * (2 * (b + 1) * (X + C₁ * ‖z‖ ^ 2))) ≤
      κ * (X + ‖z‖ ^ 2) := by
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = ‖z‖ ^ 2 := ⟨_, rfl⟩
    rw [← hZ] at h10 ⊢
    have t1 : X + C₁ * Z ≤ (1 + C₁) * (X + Z) := by nlinarith [mul_nonneg hC₁ h5]
    have t2 : |β| * (K * (2 * (b + 1) * (X + C₁ * Z))) ≤
        |β| * (K * (2 * (b + 1) * ((1 + C₁) * (X + Z)))) := by gcongr
    have t3 : |γ| * (K * (2 * (a + 1) * X)) ≤ |γ| * (K * (2 * (a + 1) * (X + Z))) := by
      gcongr; linarith
    have t4 : 0 ≤ K * (X + Z) := by positivity
    calc _ ≤ |γ| * (K * (2 * (a + 1) * (X + Z))) + |β| * (K * (2 * (b + 1) * ((1 + C₁) * (X + Z)))) +
          K * (X + Z) := by linarith
      _ = K * S * (X + Z) := by rw [hS]; ring
      _ = _ := by rw [hKS]
  calc _ ≤ _ := add_le_add g1 g2
    _ = (|γ| * (K * (2 * (a + 1) * X)) + |β| * (K * (2 * (b + 1) * (X + C₁ * ‖z‖ ^ 2)))) +
        (|γ| * K ^ (-(2 * a + 1)) + |β| * K ^ (-(2 * b + 1))) * Y := by ring
    _ ≤ _ := by linarith

/-- Convergence of the nonlinear term along an almost everywhere convergent sequence. -/
theorem nl_lim {p : ℕ} {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s) (ha : 0 < (s - 1) / 2)
    (hb : 0 < (r - 1) / 2) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {V : ℕ → L2 d} {v η : L2 d}
    (hae : ∀ᵐ x ∂(volume : Measure Rd), Tendsto (fun n => V n x) atTop (𝓝 (v x))) {B : ℝ}
    (hM : ∀ n, ‖V n‖ ^ 2 ≤ B) (hP : ∀ n, Ph ((s - 1) / 2) (k n) (V n) ≤ B)
    (hv : InX p s v) (hη : InX p s η) :
    Tendsto (fun n => inner ℂ η ((γ : ℂ) • TP ha (k n) (V n) - (β : ℂ) • TP hb (k n) (V n))) atTop
      (𝓝 (pr β γ r s v η)) := by
  have hs : 1 < s := hr.trans hrs
  have i2 := pr_int (β := β) (γ := γ) hr hrs hv hη
  have i1 : ∀ n, Integrable fun x => (γ * tp ((s - 1) / 2) (k n) (V n x) -
      β * tp ((r - 1) / 2) (k n) (V n x)) * conj (η x) := fun n => by
    refine (((inner_TP_int ha (k n) η (V n)).const_mul (γ : ℂ)).sub
      ((inner_TP_int hb (k n) η (V n)).const_mul (β : ℂ))).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have e1 : ∀ n, inner ℂ η ((γ : ℂ) • TP ha (k n) (V n) - (β : ℂ) • TP hb (k n) (V n)) =
      ∫ x, (γ * tp ((s - 1) / 2) (k n) (V n x) - β * tp ((r - 1) / 2) (k n) (V n x)) * conj (η x) := by
    intro n
    rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_TP, inner_TP, ← integral_const_mul,
      ← integral_const_mul, ← integral_sub ((inner_TP_int ha (k n) η (V n)).const_mul (γ : ℂ))
        ((inner_TP_int hb (k n) η (V n)).const_mul (β : ℂ))]
    congr 1; funext x; ring
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Rd → ℝ, D = fun n x => ‖(γ * tp ((s - 1) / 2) (k n) (V n x) -
    β * tp ((r - 1) / 2) (k n) (V n x)) * conj (η x) - Fnl β γ r s (v x) * conj (η x)‖ := ⟨_, rfl⟩
  have hDlim : ∀ᵐ x ∂(volume : Measure Rd), Tendsto (fun n => D n x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    have h1 := ((tendsto_tp ha hk hx).const_mul (γ : ℂ)).sub ((tendsto_tp hb hk hx).const_mul (β : ℂ))
    have h2 := (h1.mul_const (conj (η x))).sub_const (Fnl β γ r s (v x) * conj (η x))
    have e : ((γ : ℂ) * (((‖v x‖ ^ (2 * ((s - 1) / 2)) : ℝ) : ℂ) * v x) -
        (β : ℂ) * (((‖v x‖ ^ (2 * ((r - 1) / 2)) : ℝ) : ℂ) * v x)) * conj (η x) -
        Fnl β γ r s (v x) * conj (η x) = 0 := by
      rw [Fnl, mul_div_cancel₀ _ (two_ne_zero' ℝ), mul_div_cancel₀ _ (two_ne_zero' ℝ)]
      push_cast; ring
    rw [e] at h2
    have h3 := h2.norm
    rw [norm_zero] at h3
    rw [hD]; exact h3
  have key := vitali_young (D := D) (A := fun n x => th ((s - 1) / 2) (k n) (‖V n x‖ ^ 2) + ‖V n x‖ ^ 2)
    (C := B + B) (fun n => by
      rw [hD]; exact ((i1 n).aestronglyMeasurable.sub i2.aestronglyMeasurable).norm)
    (fun n x => by rw [hD]; exact norm_nonneg _)
    (fun n => (Ph_int ha (k n) (V n)).add (integrable_norm_sq_L2 (V n)))
    (fun n x => add_nonneg (th_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (fun n => by
      rw [integral_add (Ph_int ha (k n) (V n)) (integrable_norm_sq_L2 (V n)), ← SpectralConc.norm_sq_L2]
      exact add_le_add (hP n) (hM n))
    (fun κ hκ => by
      obtain ⟨C, hC, h1⟩ := nl_pair_le hr hrs β γ hκ
      refine ⟨fun x => C * (‖η x‖ ^ 2 + ‖η x‖ ^ (s + 1)) + ‖Fnl β γ r s (v x) * conj (η x)‖,
        (((integrable_norm_sq_L2 η).add hη.pow).const_mul C).add i2.norm, fun n =>
          Eventually.of_forall fun x => ?_⟩
      rw [hD]
      refine (norm_sub_le _ _).trans ?_
      have := h1 (k n) (V n x) (η x)
      simp only; linarith) hDlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) key.2
  rw [e1, pr, ← integral_sub (i1 n) i2, hD]
  exact norm_integral_le_integral_norm _

/-- The gradient of the truncated energy converges weakly. -/
theorem gr_lim {p : ℕ} (hp : 1 ≤ p) {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s) (ha : 0 < (s - 1) / 2)
    (hb : 0 < (r - 1) / 2) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {V : ℕ → L2 d} {v η : L2 d}
    (hw : ∀ z, Tendsto (fun n => inner ℂ z (V n)) atTop (𝓝 (inner ℂ z v))) {B : ℝ}
    (hM : ∀ n, ‖V n‖ ^ 2 ≤ B) (hq : ∀ n, qN p (k n) (V n) ≤ B)
    (hP : ∀ n, Ph ((s - 1) / 2) (k n) (V n) ≤ B) (hv : InX p s v) (hη : InX p s η) :
    Tendsto (fun n => inner ℂ η (Gr p ha hb β γ (k n) (V n))) atTop
      (𝓝 (form p v η + pr β γ r s v η)) := by
  have e : ∀ n, inner ℂ η (Gr p ha hb β γ (k n) (V n)) = inner ℂ η (AN p (k n) (V n)) +
      inner ℂ η ((γ : ℂ) • TP ha (k n) (V n) - (β : ℂ) • TP hb (k n) (V n)) := fun n => by
    rw [← inner_add_right, Gr, add_sub_assoc]
  simp only [e]
  refine (form_lim hk hw hq hv hη).add (tendsto_of_subseq_tendsto fun ns hns => ?_)
  obtain ⟨φ, hφ, h1⟩ := extract_ae hp (hk.comp hns) (V := fun n => V (ns n)) (v := v)
    (fun z => (hw z).comp hns) (fun n => hM _) (fun n => hq _)
  refine ⟨φ, ?_⟩
  exact nl_lim hr hrs ha hb ((hk.comp hns).comp hφ.tendsto_atTop) h1 (fun n => hM _) (fun n => hP _) hv hη

/-- The limit lies in the energy space. -/
theorem mem_lim {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (ha : 0 < (s - 1) / 2) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) {V : ℕ → L2 d} {v : L2 d}
    (hw : ∀ z, Tendsto (fun n => inner ℂ z (V n)) atTop (𝓝 (inner ℂ z v))) {B : ℝ}
    (hM : ∀ n, ‖V n‖ ^ 2 ≤ B) (hq : ∀ n, qN p (k n) (V n) ≤ B)
    (hP : ∀ n, Ph ((s - 1) / 2) (k n) (V n) ≤ B) :
    InX p s v ∧ Kin p v ≤ B ∧ Pw (s + 1) v ≤ (s + 1) * B := by
  obtain ⟨h1, h2⟩ := kin_lim hk hw (c := fun _ => B) (Eventually.of_forall hq) tendsto_const_nhds
  obtain ⟨φ, hφ, h3⟩ := extract_ae hp hk hw hM hq
  obtain ⟨h4, h5⟩ := pow_lim ha (hk.comp hφ.tendsto_atTop) (V := fun n => V (φ n)) h3 fun n => hP _
  have e1 : 2 * ((s - 1) / 2) + 2 = s + 1 := by ring
  have e2 : 2 * ((s - 1) / 2 + 1) = s + 1 := by ring
  rw [e1] at h4 h5
  rw [e2] at h5
  exact ⟨⟨h1, h4⟩, h2, h5⟩

theorem int_comb {f g h : Rd → ℝ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (a b c : ℝ) : ∫ x, (a * f x - b * g x + c * h x) =
      a * (∫ x, f x) - b * (∫ x, g x) + c * ∫ x, h x := by
  have h1 : Integrable fun x => a * f x - b * g x := (hf.const_mul a).sub (hg.const_mul b)
  rw [integral_add h1 (hh.const_mul c), integral_sub (hf.const_mul a) (hg.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- **Lower semicontinuity of the energy** when no mass is lost. -/
theorem energy_lim {p : ℕ} (hp : 1 ≤ p) {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {V : ℕ → L2 d} {v : L2 d}
    (hw : ∀ z, Tendsto (fun n => inner ℂ z (V n)) atTop (𝓝 (inner ℂ z v))) {B : ℝ}
    (hM : ∀ n, ‖V n‖ ^ 2 ≤ B) (hq : ∀ n, qN p (k n) (V n) ≤ B)
    (hm : ∀ n, ‖V n‖ = ‖v‖) {e : ℕ → ℝ} {e₀ : ℝ}
    (he : ∀ n, EN p ((s - 1) / 2) ((r - 1) / 2) β γ (k n) (V n) ≤ e n) (he' : Tendsto e atTop (𝓝 e₀))
    (hv : InX p s v) : energy p 1 β γ r s v ≤ e₀ := by
  obtain ⟨a, ha⟩ : ∃ a, a = (s - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (r - 1) / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  rw [← ha, ← hb] at he
  -- convergence of the truncated kinetic energies along a subsequence
  obtain ⟨q, -, φ₁, hφ₁, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).tendsto_subseq
    (x := fun n => qN p (k n) (V n)) fun n => ⟨qN_nonneg _ _ _, hq n⟩
  obtain ⟨φ₂, hφ₂, h2⟩ := extract_ae hp (hk.comp hφ₁.tendsto_atTop) (V := fun n => V (φ₁ n)) (v := v)
    (fun z => (hw z).comp hφ₁.tendsto_atTop) (fun n => hM _) (fun n => hq _)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ, φ = φ₁ ∘ φ₂ := ⟨_, rfl⟩
  have hφt : Tendsto φ atTop atTop := hφ ▸ hφ₁.tendsto_atTop.comp hφ₂.tendsto_atTop
  have h3 : Tendsto (fun n => qN p (k (φ n)) (V (φ n))) atTop (𝓝 q) := by
    rw [hφ]; exact h1.comp hφ₂.tendsto_atTop
  have h4 : ∀ᵐ x ∂(volume : Measure Rd), Tendsto (fun n => V (φ n) x) atTop (𝓝 (v x)) := by
    rw [hφ]; exact h2
  have h5 : Kin p v ≤ q := (kin_lim (hk.comp hφt) (V := fun n => V (φ n))
    (fun z => (hw z).comp hφt) (Eventually.of_forall fun n => le_rfl) h3).2
  obtain ⟨C₁, hC₁, h6⟩ := th_interp hb0 (by rw [ha, hb]; linarith : b < a)
    (show 0 < γ / (|β| + 1) by positivity)
  obtain ⟨C, hC⟩ : ∃ C, C = |β| * C₁ := ⟨_, rfl⟩
  have hi : ∀ n, Integrable fun x => γ * th a (k (φ n)) (‖V (φ n) x‖ ^ 2) -
      β * th b (k (φ n)) (‖V (φ n) x‖ ^ 2) + C * ‖V (φ n) x‖ ^ 2 := fun n =>
    (((Ph_int ha0 _ _).const_mul γ).sub ((Ph_int hb0 _ _).const_mul β)).add
      ((integrable_norm_sq_L2 _).const_mul C)
  have h7 := fatou_real hi (fun n x => by
      have g1 := h6 (k (φ n)) (Nat.cast_nonneg _) (‖V (φ n) x‖ ^ 2) (sq_nonneg _)
      have g2 := th_nonneg (a := a) (N := k (φ n)) (Nat.cast_nonneg _) (sq_nonneg ‖V (φ n) x‖)
      have g3 := th_nonneg (a := b) (N := k (φ n)) (Nat.cast_nonneg _) (sq_nonneg ‖V (φ n) x‖)
      have g4 := mul_le_mul_of_nonneg_left g1 (abs_nonneg β)
      have g5 := mul_le_mul_of_nonneg_right (le_abs_self β) g3
      have g6 : |β| * (γ / (|β| + 1)) ≤ γ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg β]
      have g7 := mul_le_mul_of_nonneg_right g6 g2
      rw [hC]; nlinarith) (by
      filter_upwards [h4] with x hx
      exact (((tendsto_th ha0 (hk.comp hφt) hx).const_mul γ).sub
        ((tendsto_th hb0 (hk.comp hφt) hx).const_mul β)).add ((hx.norm.pow 2).const_mul C))
    (c := fun n => e (φ n) - qN p (k (φ n)) (V (φ n)) / 2 + C * ‖v‖ ^ 2)
    (c₀ := e₀ - q / 2 + C * ‖v‖ ^ 2) (Eventually.of_forall fun n => by
      rw [int_comb (Ph_int ha0 (k (φ n)) (V (φ n))) (Ph_int hb0 (k (φ n)) (V (φ n)))
        (integrable_norm_sq_L2 (V (φ n))), ← SpectralConc.norm_sq_L2, hm]
      have := he (φ n)
      rw [EN, Ph, Ph] at this
      linarith) (((he'.comp hφt).sub (h3.div_const 2)).add_const _)
  have ea : 2 * a + 2 = s + 1 := by rw [ha]; ring
  have eb : 2 * b + 2 = r + 1 := by rw [hb]; ring
  have ea' : 2 * (a + 1) = s + 1 := by rw [ha]; ring
  have eb' : 2 * (b + 1) = r + 1 := by rw [hb]; ring
  rw [ea, eb, ea', eb'] at h7
  have j1 : Integrable fun x => ‖v x‖ ^ (r + 1) := by
    refine ((integrable_norm_sq_L2 v).add hv.pow).mono'
      ((Lp.aestronglyMeasurable v).norm.aemeasurable.pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mid_pow hr hrs (norm_nonneg _)
  have h8 := h7.2
  rw [int_comb (hv.pow.div_const (s + 1)) (j1.div_const (r + 1)) (integrable_norm_sq_L2 v),
    integral_div, integral_div, ← SpectralConc.norm_sq_L2] at h8
  rw [energy, Pw, Pw]
  have h9 : γ / (s + 1) * ∫ x, ‖v x‖ ^ (s + 1) = γ * ((∫ x, ‖v x‖ ^ (s + 1)) / (s + 1)) := by ring
  have h10 : β / (r + 1) * ∫ x, ‖v x‖ ^ (r + 1) = β * ((∫ x, ‖v x‖ ^ (r + 1)) / (r + 1)) := by ring
  rw [h9, h10]
  linarith

end ReyesMath.GC03
