import MathProofs.GC03Nonlin
import MathProofs.GC03Profile
import MathProofs.WholeSpaceMinimizers

/-!
# Global weak energy solutions

For every `1 < r < s`, every real `β`, every `γ > 0`, every order `p ≥ 1`, every dimension and every
datum of the energy space there is a global weak energy solution.  It conserves mass, its energy is
at most the initial energy, and it stays in a bounded subset of the energy space.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal NNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-! ### Weak compactness at all times -/

section Abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem inner_dense_close {D : Set E} (hD : Dense D) {R : ℝ} (hR : 0 ≤ R) (z : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ D, ∀ x : E, ‖x‖ ≤ R → ‖inner ℂ z x - inner ℂ η x‖ ≤ ε := by
  obtain ⟨η, hη, h1⟩ := hD.exists_dist_lt z (show 0 < ε / (R + 1) by positivity)
  refine ⟨η, hη, fun x hx => ?_⟩
  rw [← inner_sub_left]
  rw [dist_eq_norm] at h1
  calc _ ≤ ‖z - η‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ ε / (R + 1) * (R + 1) := by gcongr; linarith
    _ = ε := by field_simp

/-- Weak convergence tested on a dense set. -/
theorem tendsto_of_dense {D : Set E} (hD : Dense D) {ι : Type*} {l : Filter ι} {X : ι → E} {x : E} {R : ℝ}
    (hX : ∀ i, ‖X i‖ ≤ R) (hx : ‖x‖ ≤ R)
    (h : ∀ η ∈ D, Tendsto (fun i => inner ℂ η (X i)) l (𝓝 (inner ℂ η x))) (z : E) :
    Tendsto (fun i => inner ℂ z (X i)) l (𝓝 (inner ℂ z x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, h1⟩ := inner_dense_close hD ((norm_nonneg _).trans hx) z (show 0 < ε / 4 by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (h η hη) (ε / 4) (by positivity)] with i h2
  have h3 := h1 (X i) (hX i)
  have h4 := h1 x hx
  rw [dist_eq_norm] at h2 ⊢
  rw [norm_sub_rev] at h4
  calc ‖inner ℂ z (X i) - inner ℂ z x‖ = ‖(inner ℂ z (X i) - inner ℂ η (X i)) +
        (inner ℂ η (X i) - inner ℂ η x) + (inner ℂ η x - inner ℂ z x)‖ := by congr 1; ring
    _ ≤ _ := norm_add₃_le
    _ < ε := by linarith

/-- Weak lower semicontinuity of the norm. -/
theorem norm_le_of_weak {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → E} {x : E} {R : ℝ}
    (hX : ∀ i, ‖X i‖ ≤ R) (h : Tendsto (fun i => inner ℂ x (X i)) l (𝓝 (inner ℂ x x))) : ‖x‖ ≤ R := by
  by_contra hc
  push_neg at hc
  have h1 : ‖inner ℂ x x‖ ≤ ‖x‖ * R := le_of_tendsto' h.norm fun i =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hX i) (norm_nonneg _))
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at h1
  have h2 : 0 ≤ ‖x‖ := norm_nonneg x
  rcases h2.eq_or_lt with h3 | h3
  · have h4 : IsEmpty ι := ⟨fun i => by have := (norm_nonneg _).trans (hX i); linarith⟩
    exact (NeBot.ne ‹l.NeBot›) (Filter.filter_eq_bot_of_isEmpty l)
  · nlinarith

/-- Bounded curves that are equi-Lipschitz against a dense set of test vectors have a subsequence
converging weakly at every time. -/
theorem weak_all_times [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {D : Set E} (hD : Dense D)
    (X : ℕ → ℝ → E) {R : ℝ} (hX : ∀ n t, ‖X n t‖ ≤ R)
    (hL : ∀ η ∈ D, ∃ C : ℝ, ∀ n t t', ‖inner ℂ η (X n t) - inner ℂ η (X n t')‖ ≤ C * |t - t'|) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℝ → E, ∀ t z,
      Tendsto (fun n => inner ℂ z (X (φ n) t)) atTop (𝓝 (inner ℂ z (u t))) := by
  obtain ⟨φ, hφ, y, hy⟩ := WeakCompact.exists_weak_subseq (ι := ℚ) (fun n q => X n q) fun n q => hX n q
  refine ⟨φ, hφ, ?_⟩
  have key : ∀ t, ∃ v, ∀ z, Tendsto (fun n => inner ℂ z (X (φ n) t)) atTop (𝓝 (inner ℂ z v)) := by
    intro t
    obtain ⟨θ, hθ, v, hv⟩ := WeakCompact.exists_weak_subseq (ι := Unit) (fun n _ => X (φ n) t)
      fun n _ => hX _ _
    refine ⟨v (), ?_⟩
    have h1 := hv ()
    have h2 : ‖v ()‖ ≤ R := norm_le_of_weak (fun n => hX _ _) (h1 (v ()))
    refine tendsto_of_dense hD (fun n => hX _ _) h2 fun η hη => ?_
    obtain ⟨C, hC⟩ := hL η hη
    have h3 : CauchySeq fun n => inner ℂ η (X (φ n) t) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε / (4 * (|C| + 1)) by
        linarith [show 0 < ε / (4 * (|C| + 1)) by positivity])
      have h4 : ∀ n, ‖inner ℂ η (X (φ n) t) - inner ℂ η (X (φ n) q)‖ ≤ ε / 4 := fun n => by
        refine (hC _ _ _).trans ?_
        have h5 : |t - q| ≤ ε / (4 * (|C| + 1)) := by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
        calc C * |t - q| ≤ (|C| + 1) * (ε / (4 * (|C| + 1))) := by
              gcongr
              linarith [le_abs_self C]
          _ = ε / 4 := by field_simp
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hy q η).cauchySeq (ε / 4) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h5 := hN m hm n hn
      have h6 := h4 m
      have h7 := h4 n
      rw [dist_eq_norm] at h5 ⊢
      rw [norm_sub_rev] at h7
      calc ‖inner ℂ η (X (φ m) t) - inner ℂ η (X (φ n) t)‖ =
            ‖(inner ℂ η (X (φ m) t) - inner ℂ η (X (φ m) q)) +
              (inner ℂ η (X (φ m) q) - inner ℂ η (X (φ n) q)) +
              (inner ℂ η (X (φ n) q) - inner ℂ η (X (φ n) t))‖ := by congr 1; ring
        _ ≤ _ := norm_add₃_le
        _ < ε := by linarith
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete h3
    have h8 := tendsto_nhds_unique (ha.comp hθ.tendsto_atTop) (h1 η)
    rwa [h8] at ha
  choose u hu using key
  exact ⟨u, hu⟩

end Abstract

/-! ### Uniform bounds -/

theorem energyspace_dense (p : ℕ) {s : ℝ} (hs : 1 < s) : Dense {η : L2 d | InX p s η} :=
  denseRange_toL2.mono (by rintro _ ⟨χ, rfl⟩; exact inX_toL2 p hs χ)

theorem Ph_le {a : ℝ} (ha : 0 < a) (N : ℕ) {u : L2 d} (hu : Integrable fun x => ‖u x‖ ^ (2 * a + 2)) :
    Ph a N u ≤ Pw (2 * a + 2) u / (2 * (a + 1)) := by
  rw [Ph, Pw, ← integral_div]
  refine integral_mono (Ph_int ha N u) (hu.div_const _) fun x => ?_
  have h := th_le_pow ha (Nat.cast_nonneg N) (sq_nonneg ‖u x‖)
  rw [sq_rpow' (norm_nonneg _), show 2 * (a + 1) = 2 * a + 2 by ring] at h
  simp only
  rw [show 2 * (a + 1) = 2 * a + 2 by ring]
  exact h

theorem InX.mid {p : ℕ} {r s : ℝ} (hr : 1 < r) (hrs : r < s) {u : L2 d} (hu : InX p s u) :
    Integrable fun x => ‖u x‖ ^ (r + 1) := by
  refine ((integrable_norm_sq_L2 u).add hu.pow).mono'
    ((Lp.aestronglyMeasurable u).norm.aemeasurable.pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact mid_pow hr hrs (norm_nonneg _)

theorem Ph_tendsto {a : ℝ} (ha : 0 < a) {u : L2 d} (hu : Integrable fun x => ‖u x‖ ^ (2 * a + 2)) :
    Tendsto (fun N : ℕ => Ph a N u) atTop (𝓝 (Pw (2 * a + 2) u / (2 * (a + 1)))) := by
  rw [Pw, ← integral_div]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖ ^ (2 * a + 2) / (2 * (a + 1)))
    (fun N => (Ph_int ha N u).aestronglyMeasurable) (hu.div_const _)
    (fun N => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => tendsto_th ha tendsto_id tendsto_const_nhds)
  rw [Real.norm_of_nonneg (th_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
  have h := th_le_pow ha (Nat.cast_nonneg N) (sq_nonneg ‖u x‖)
  rw [sq_rpow' (norm_nonneg _), show 2 * (a + 1) = 2 * a + 2 by ring] at h
  rw [show 2 * (a + 1) = 2 * a + 2 by ring]
  exact h

theorem qN_tendsto {p : ℕ} {u : L2 d}
    (hu : Integrable fun ξ => freq ξ ^ (2 * p) * ‖fourierL2 u ξ‖ ^ 2) :
    Tendsto (fun N : ℕ => qN p N u) atTop (𝓝 (Kin p u)) := by
  refine tendsto_integral_of_dominated_convergence (fun ξ => freq ξ ^ (2 * p) * ‖fourierL2 u ξ‖ ^ 2)
    (fun N => (qN_int p N u).aestronglyMeasurable) hu (fun N => Eventually.of_forall fun ξ => ?_)
    (Eventually.of_forall fun ξ => (msy_tendsto p ξ).mul_const _)
  rw [Real.norm_of_nonneg (mul_nonneg (msy_nonneg _ _ _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (msy_le _ _ _) (sq_nonneg _)

theorem EN_tendsto {p : ℕ} {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s) {u : L2 d} (hu : InX p s u) :
    Tendsto (fun N : ℕ => EN p ((s - 1) / 2) ((r - 1) / 2) β γ N u) atTop
      (𝓝 (energy p 1 β γ r s u)) := by
  have ea : 2 * ((s - 1) / 2) + 2 = s + 1 := by ring
  have eb : 2 * ((r - 1) / 2) + 2 = r + 1 := by ring
  have ea' : 2 * ((s - 1) / 2 + 1) = s + 1 := by ring
  have eb' : 2 * ((r - 1) / 2 + 1) = r + 1 := by ring
  have h1 := Ph_tendsto (a := (s - 1) / 2) (by linarith) (u := u) (by rw [ea]; exact hu.pow)
  have h2 := Ph_tendsto (a := (r - 1) / 2) (by linarith) (u := u) (by rw [eb]; exact hu.mid hr hrs)
  rw [ea, ea'] at h1
  rw [eb, eb'] at h2
  have h3 := (((qN_tendsto hu.kin).div_const 2).add (h1.const_mul γ)).sub (h2.const_mul β)
  have e : energy p 1 β γ r s u =
      Kin p u / 2 + γ * (Pw (s + 1) u / (s + 1)) - β * (Pw (r + 1) u / (r + 1)) := by
    rw [energy]; ring
  rw [e]; exact h3

/-- Coercivity of the truncated energy, uniformly in the truncation. -/
theorem EN_coercive (p : ℕ) {a b β γ : ℝ} (hb : 0 < b) (hba : b < a) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (u : L2 d),
      qN p N u / 2 + γ / 2 * Ph a N u ≤ EN p a b β γ N u + C * ‖u‖ ^ 2 := by
  have ha : 0 < a := hb.trans hba
  obtain ⟨C₁, hC₁, h1⟩ := th_interp hb hba (show 0 < γ / (2 * (|β| + 1)) by positivity)
  refine ⟨|β| * C₁, by positivity, fun N u => ?_⟩
  have h2 : Ph b N u ≤ γ / (2 * (|β| + 1)) * Ph a N u + C₁ * ‖u‖ ^ 2 := by
    rw [Ph, Ph, SpectralConc.norm_sq_L2, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((Ph_int ha N u).const_mul _) ((integrable_norm_sq_L2 u).const_mul _)]
    exact integral_mono (Ph_int hb N u) (((Ph_int ha N u).const_mul _).add
      ((integrable_norm_sq_L2 u).const_mul _)) fun x => h1 N (Nat.cast_nonneg _) _ (sq_nonneg _)
  have h3 := Ph_nonneg (a := b) N u
  have h4 := Ph_nonneg (a := a) N u
  have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg β)
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self β) h3
  have h7 : |β| * (γ / (2 * (|β| + 1))) ≤ γ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg β]
  have h8 := mul_le_mul_of_nonneg_right h7 h4
  rw [EN]; nlinarith

/-- The truncated gradient is bounded against every element of the energy space. -/
theorem gr_bound {p : ℕ} {r s β γ : ℝ} (hr : 1 < r) (hrs : r < s) (ha : 0 < (s - 1) / 2)
    (hb : 0 < (r - 1) / 2) {B : ℝ} {η : L2 d} (hη : InX p s η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (w : L2 d), ‖w‖ ^ 2 ≤ B → qN p N w ≤ B → Ph ((s - 1) / 2) N w ≤ B →
      ‖inner ℂ η (Gr p ha hb β γ N w)‖ ≤ C := by
  obtain ⟨C, hC, h1⟩ := nl_pair_le hr hrs β γ one_pos
  refine ⟨|(B + Kin p η) + (B + B + C * (‖η‖ ^ 2 + Pw (s + 1) η))|, abs_nonneg _,
    fun N w h2 h3 h4 => le_trans ?_ (le_abs_self _)⟩
  rw [Gr, add_sub_assoc, inner_add_right]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [inner_AN]
    have i2 : Integrable fun ξ => msy p N ξ * ‖fourierL2 w ξ‖ ^ 2 +
        freq ξ ^ (2 * p) * ‖fourierL2 η ξ‖ ^ 2 := (qN_int p N w).add hη.kin
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun ξ => norm_nonneg _) i2 (Eventually.of_forall fun ξ => ?_)).trans ?_)
    · simp only
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (msy_nonneg _ _ _)]
      have g1 : ‖fourierL2 w ξ‖ * ‖fourierL2 η ξ‖ ≤ ‖fourierL2 w ξ‖ ^ 2 + ‖fourierL2 η ξ‖ ^ 2 := by
        nlinarith [sq_nonneg (‖fourierL2 w ξ‖ - ‖fourierL2 η ξ‖), sq_nonneg ‖fourierL2 w ξ‖,
          sq_nonneg ‖fourierL2 η ξ‖]
      have g2 := mul_le_mul_of_nonneg_left g1 (msy_nonneg p N ξ)
      have g3 := mul_le_mul_of_nonneg_right (msy_le p N ξ) (sq_nonneg ‖fourierL2 η ξ‖)
      linarith
    · rw [integral_add (qN_int p N w) hη.kin]
      exact add_le_add h3 le_rfl
  · have i1 : Integrable fun x => (γ * tp ((s - 1) / 2) N (w x) -
        β * tp ((r - 1) / 2) N (w x)) * conj (η x) := by
      refine (((inner_TP_int ha N η w).const_mul (γ : ℂ)).sub
        ((inner_TP_int hb N η w).const_mul (β : ℂ))).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]; ring
    have e1 : inner ℂ η ((γ : ℂ) • TP ha N w - (β : ℂ) • TP hb N w) =
        ∫ x, (γ * tp ((s - 1) / 2) N (w x) - β * tp ((r - 1) / 2) N (w x)) * conj (η x) := by
      rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_TP, inner_TP, ← integral_const_mul,
        ← integral_const_mul, ← integral_sub ((inner_TP_int ha N η w).const_mul (γ : ℂ))
          ((inner_TP_int hb N η w).const_mul (β : ℂ))]
      congr 1; funext x; ring
    have j1 : Integrable fun x => th ((s - 1) / 2) N (‖w x‖ ^ 2) + ‖w x‖ ^ 2 :=
      (Ph_int ha N w).add (integrable_norm_sq_L2 w)
    have j2 : Integrable fun x => ‖η x‖ ^ 2 + ‖η x‖ ^ (s + 1) := (integrable_norm_sq_L2 η).add hη.pow
    have j3 : Integrable fun x => 1 * (th ((s - 1) / 2) N (‖w x‖ ^ 2) + ‖w x‖ ^ 2) +
        C * (‖η x‖ ^ 2 + ‖η x‖ ^ (s + 1)) := (j1.const_mul 1).add (j2.const_mul C)
    rw [e1]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono i1.norm j3
      fun x => h1 N (w x) (η x)).trans ?_)
    rw [integral_add (j1.const_mul 1) (j2.const_mul C), integral_const_mul, integral_const_mul,
      integral_add (Ph_int ha N w) (integrable_norm_sq_L2 w), integral_add (integrable_norm_sq_L2 η) hη.pow,
      ← SpectralConc.norm_sq_L2, ← SpectralConc.norm_sq_L2, one_mul]
    exact add_le_add (add_le_add h4 h2) le_rfl

/-! ### The pairings of the limit with itself -/

theorem form_self_im (p : ℕ) (u : L2 d) : (form p u u).im = 0 := by
  rw [form_self, Complex.ofReal_im]

theorem pr_self_im (β γ r s : ℝ) (u : L2 d) : (pr β γ r s u u).im = 0 := by
  rw [← Complex.conj_eq_iff_im, pr, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Fnl, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

theorem rhs_self (p : ℕ) (δ β γ r s : ℝ) (u : L2 d) :
    rhs p δ β γ r s u u + conj (rhs p δ β γ r s u u) = 0 := by
  rw [Complex.add_conj, rhs, re_neg_I_mul', Complex.add_im, Complex.im_ofReal_mul, form_self_im,
    pr_self_im]
  simp

end ReyesMath.GC03
