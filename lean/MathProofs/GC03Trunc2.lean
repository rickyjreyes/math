import MathProofs.GC03Approx

/-!
# The truncated equation on `L²` and its conservation laws
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal NNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- The truncated symbol `min(|2πξ|^{2p}, N)`. -/
def msy (p N : ℕ) (ξ : Rd) : ℝ := min (freq ξ ^ (2 * p)) N

theorem msy_nonneg (p N : ℕ) (ξ : Rd) : 0 ≤ msy p N ξ :=
  le_min (pow_nonneg (freq_nonneg _) _) (Nat.cast_nonneg _)

theorem msy_le (p N : ℕ) (ξ : Rd) : msy p N ξ ≤ freq ξ ^ (2 * p) := min_le_left _ _

theorem continuous_msy (p N : ℕ) : Continuous (msy (d := d) p N) :=
  (continuous_freq.pow _).min continuous_const

theorem norm_msy_le (p N : ℕ) (ξ : Rd) : ‖((msy p N ξ : ℝ) : ℂ)‖ ≤ N := by
  rw [Complex.norm_real, Real.norm_of_nonneg (msy_nonneg _ _ _)]; exact min_le_right _ _

theorem meas_msy (p N : ℕ) : AEStronglyMeasurable (fun ξ : Rd => ((msy p N ξ : ℝ) : ℂ)) volume :=
  (Complex.continuous_ofReal.comp (continuous_msy p N)).aestronglyMeasurable

/-- The bounded operator with the truncated symbol. -/
def AN (p N : ℕ) : L2 d →L[ℂ] L2 d :=
  (fourierL2 (d := d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((mulL2 _ (meas_msy p N) (norm_msy_le p N)).comp
      (fourierL2 (d := d)).toContinuousLinearEquiv.toContinuousLinearMap)

theorem fourier_AN (p N : ℕ) (u : L2 d) :
    (fourierL2 (AN p N u) : Rd → ℂ) =ᵐ[volume] fun ξ => ((msy p N ξ : ℝ) : ℂ) * fourierL2 u ξ := by
  have e : fourierL2 (AN p N u) = mulL2 _ (meas_msy p N) (norm_msy_le p N) (fourierL2 u) :=
    fourierL2.apply_symm_apply _
  rw [e]; exact coeFn_mulL2 _ _ _

/-- The truncated kinetic energy. -/
def qN (p N : ℕ) (u : L2 d) : ℝ := ∫ ξ, msy p N ξ * ‖fourierL2 u ξ‖ ^ 2

theorem qN_int (p N : ℕ) (u : L2 d) : Integrable fun ξ => msy p N ξ * ‖fourierL2 u ξ‖ ^ 2 := by
  refine ((integrable_norm_sq_L2 (fourierL2 u)).const_mul (N : ℝ)).mono'
    ((continuous_msy p N).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2))
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (msy_nonneg _ _ _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)

theorem qN_nonneg (p N : ℕ) (u : L2 d) : 0 ≤ qN p N u :=
  integral_nonneg fun ξ => mul_nonneg (msy_nonneg _ _ _) (sq_nonneg _)

theorem qN_le (p N : ℕ) (u : L2 d) : qN p N u ≤ N * ‖u‖ ^ 2 := by
  rw [← fourierL2.norm_map, SpectralConc.norm_sq_L2, ← integral_const_mul]
  exact integral_mono (qN_int p N u) ((integrable_norm_sq_L2 _).const_mul _) fun ξ =>
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)

theorem inner_AN (p N : ℕ) (f g : L2 d) : inner ℂ f (AN p N g) =
    ∫ ξ, ((msy p N ξ : ℝ) : ℂ) * (fourierL2 g ξ * conj (fourierL2 f ξ)) := by
  rw [← fourierL2.inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourier_AN p N g] with ξ hξ
  rw [hξ, RCLike.inner_apply]; ring

theorem inner_AN_self (p N : ℕ) (u : L2 d) : inner ℂ u (AN p N u) = (qN p N u : ℂ) := by
  rw [inner_AN, qN, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [RCLike.mul_conj]; push_cast; rfl

theorem inner_AN_symm (p N : ℕ) (f g : L2 d) : inner ℂ f (AN p N g) = conj (inner ℂ g (AN p N f)) := by
  rw [inner_AN, inner_AN, ← integral_conj]
  congr 1; funext ξ
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring

theorem qN_taylor (p N : ℕ) (f g : L2 d) :
    |qN p N f / 2 - qN p N g / 2 - (inner ℂ (f - g) (AN p N g)).re| ≤ N * ‖f - g‖ ^ 2 := by
  have h1 : ∀ u : L2 d, qN p N u = (inner ℂ u (AN p N u)).re := fun u => by
    rw [inner_AN_self, Complex.ofReal_re]
  have h2 : (inner ℂ g (AN p N (f - g))).re = (inner ℂ (f - g) (AN p N g)).re := by
    rw [inner_AN_symm, Complex.conj_re]
  have h3 : qN p N f = qN p N g + 2 * (inner ℂ (f - g) (AN p N g)).re + qN p N (f - g) := by
    have e : f = g + (f - g) := by abel
    rw [h1 f, h1 g, h1 (f - g)]
    conv_lhs => rw [e]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re,
      Complex.add_re, h2]
    ring
  have h4 := qN_nonneg p N (f - g)
  have h5 := qN_le p N (f - g)
  rw [show qN p N f / 2 - qN p N g / 2 - (inner ℂ (f - g) (AN p N g)).re = qN p N (f - g) / 2 by
    rw [h3]; ring, abs_of_nonneg (by linarith)]
  linarith

/-! ### The truncated nonlinearity on `L²` -/

/-- The Lipschitz constant. -/
def Kt (a : ℝ) (N : ℕ) : ℝ≥0 :=
  ⟨(N : ℝ) ^ a * (1 + max 1 (2 * a)), mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (by have := le_max_left 1 (2 * a); linarith)⟩

theorem lip_tp {a : ℝ} (ha : 0 < a) (N : ℕ) : LipschitzWith (Kt a N) (tp a N) :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [dist_eq_norm, dist_eq_norm]; exact tp_lip ha (Nat.cast_nonneg _) z w

/-- The truncated power as a map on `L²`. -/
def TP {a : ℝ} (ha : 0 < a) (N : ℕ) (u : L2 d) : L2 d := (lip_tp ha N).compLp tp_zero u

theorem coeFn_TP {a : ℝ} (ha : 0 < a) (N : ℕ) (u : L2 d) :
    (TP ha N u : Rd → ℂ) =ᵐ[volume] fun x => tp a N (u x) := (lip_tp ha N).coeFn_compLp tp_zero u

theorem inner_TP {a : ℝ} (ha : 0 < a) (N : ℕ) (f u : L2 d) :
    inner ℂ f (TP ha N u) = ∫ x, tp a N (u x) * conj (f x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_TP ha N u] with x hx
  rw [hx, RCLike.inner_apply]

theorem inner_TP_int {a : ℝ} (ha : 0 < a) (N : ℕ) (f u : L2 d) :
    Integrable fun x => tp a N (u x) * conj (f x) := by
  refine (L2.integrable_inner (𝕜 := ℂ) f (TP ha N u)).congr ?_
  filter_upwards [coeFn_TP ha N u] with x hx
  rw [hx, RCLike.inner_apply]

/-- The truncated potential energy. -/
def Ph (a : ℝ) (N : ℕ) (u : L2 d) : ℝ := ∫ x, th a N (‖u x‖ ^ 2)

theorem Ph_int {a : ℝ} (ha : 0 < a) (N : ℕ) (u : L2 d) : Integrable fun x => th a N (‖u x‖ ^ 2) := by
  refine ((integrable_norm_sq_L2 u).const_mul ((N : ℝ) ^ a / 2)).mono'
    ((continuous_th ha.le).comp_aestronglyMeasurable ((Lp.aestronglyMeasurable u).norm.pow 2))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (th_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
  exact th_le ha.le (Nat.cast_nonneg _) (sq_nonneg _)

theorem Ph_nonneg {a : ℝ} (N : ℕ) (u : L2 d) : 0 ≤ Ph a N u :=
  integral_nonneg fun x => th_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem Ph_taylor {a : ℝ} (ha : 0 < a) (N : ℕ) (f g : L2 d) :
    |Ph a N f - Ph a N g - (inner ℂ (f - g) (TP ha N g)).re| ≤ Kt a N * ‖f - g‖ ^ 2 := by
  have i1 := Ph_int ha N f
  have i2 := Ph_int ha N g
  have i3 := inner_TP_int ha N (f - g) g
  have e : Ph a N f - Ph a N g - (inner ℂ (f - g) (TP ha N g)).re =
      ∫ x, (th a N (‖f x‖ ^ 2) - th a N (‖g x‖ ^ 2) - (tp a N (g x) * conj ((f - g : L2 d) x)).re) := by
    have h1 : (inner ℂ (f - g) (TP ha N g)).re = ∫ x, (tp a N (g x) * conj ((f - g : L2 d) x)).re := by
      rw [inner_TP]; exact (integral_re i3).symm
    rw [h1, Ph, Ph, ← integral_sub i1 i2]
    exact (integral_sub (i1.sub i2) i3.re).symm
  rw [e]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [SpectralConc.norm_sq_L2, ← integral_const_mul]
  refine integral_mono_ae ((i1.sub i2).sub i3.re).abs ((integrable_norm_sq_L2 _).const_mul _) ?_
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx, Pi.sub_apply]
  exact th_taylor ha (Nat.cast_nonneg _) _ _

/-! ### The truncated equation -/

variable {a b : ℝ}

/-- The gradient of the truncated energy. -/
def Gr (p : ℕ) (ha : 0 < a) (hb : 0 < b) (β γ : ℝ) (N : ℕ) (u : L2 d) : L2 d :=
  AN p N u + (γ : ℂ) • TP ha N u - (β : ℂ) • TP hb N u

/-- The truncated energy. -/
def EN (p : ℕ) (a b β γ : ℝ) (N : ℕ) (u : L2 d) : ℝ :=
  qN p N u / 2 + γ * Ph a N u - β * Ph b N u

theorem Gr_lip (p : ℕ) (ha : 0 < a) (hb : 0 < b) (β γ : ℝ) (N : ℕ) :
    LipschitzWith (‖AN (d := d) p N‖₊ + ‖γ‖₊ * Kt a N + ‖β‖₊ * Kt b N)
      (Gr (d := d) p ha hb β γ N) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have e : Gr p ha hb β γ N f - Gr p ha hb β γ N g = AN p N (f - g) +
      (γ : ℂ) • (TP ha N f - TP ha N g) - (β : ℂ) • (TP hb N f - TP hb N g) := by
    rw [Gr, Gr, map_sub, smul_sub, smul_sub]; abel
  have h1 := (AN (d := d) p N).le_opNorm (f - g)
  have h2 : ‖TP ha N f - TP ha N g‖ ≤ Kt a N * ‖f - g‖ := (lip_tp ha N).norm_compLp_sub_le tp_zero f g
  have h3 : ‖TP hb N f - TP hb N g‖ ≤ Kt b N * ‖f - g‖ := (lip_tp hb N).norm_compLp_sub_le tp_zero f g
  have h4 : ‖(γ : ℂ) • (TP ha N f - TP ha N g)‖ ≤ ‖γ‖ * (Kt a N * ‖f - g‖) := by
    rw [norm_smul, Complex.norm_real]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have h5 : ‖(β : ℂ) • (TP hb N f - TP hb N g)‖ ≤ ‖β‖ * (Kt b N * ‖f - g‖) := by
    rw [norm_smul, Complex.norm_real]; exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h6 := norm_add_le (AN p N (f - g)) ((γ : ℂ) • (TP ha N f - TP ha N g))
  simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnnorm]
  linarith

theorem inner_TP_smul_im (ha : 0 < a) (N : ℕ) (c : ℝ) (u : L2 d) :
    (inner ℂ u (TP ha N (((c : ℝ) : ℂ) • u))).im = 0 := by
  rw [← Complex.conj_eq_iff_im, inner_TP, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul ((c : ℝ) : ℂ) u] with x hx
  rw [hx, Pi.smul_apply, tp, smul_eq_mul]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring

theorem re_neg_I_mul' (z : ℂ) : (-I * z).re = z.im := by simp

theorem EN_taylor (p : ℕ) (ha : 0 < a) (hb : 0 < b) (β γ : ℝ) (N : ℕ) (f g : L2 d) :
    |EN p a b β γ N f - EN p a b β γ N g - (inner ℂ (f - g) (Gr p ha hb β γ N g)).re| ≤
      (N + |γ| * Kt a N + |β| * Kt b N) * ‖f - g‖ ^ 2 := by
  have g1 := qN_taylor p N f g
  have g2 := Ph_taylor ha N f g
  have g3 := Ph_taylor hb N f g
  have e : EN p a b β γ N f - EN p a b β γ N g - (inner ℂ (f - g) (Gr p ha hb β γ N g)).re =
      (qN p N f / 2 - qN p N g / 2 - (inner ℂ (f - g) (AN p N g)).re) +
      γ * (Ph a N f - Ph a N g - (inner ℂ (f - g) (TP ha N g)).re) -
      β * (Ph b N f - Ph b N g - (inner ℂ (f - g) (TP hb N g)).re) := by
    rw [Gr, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, EN, EN]
    ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
  rw [abs_mul, abs_mul]
  have g4 := mul_le_mul_of_nonneg_left g2 (abs_nonneg γ)
  have g5 := mul_le_mul_of_nonneg_left g3 (abs_nonneg β)
  linarith

theorem re_inner_neg_I (G : L2 d) : (inner ℂ ((-I) • G) G).re = 0 := by
  rw [inner_smul_left]
  have h1 : (conj (-I) : ℂ) = I := by simp
  have h2 : (inner ℂ G G).im = 0 := inner_self_im (𝕜 := ℂ) G
  rw [h1, Complex.I_mul_re, h2, neg_zero]

theorem Vf_norm (p : ℕ) (ha : 0 < a) (hb : 0 < b) (β γ : ℝ) (N : ℕ) (c : ℝ) (x : L2 d) :
    (inner ℂ x ((-I) • Gr p ha hb β γ N (((c : ℝ) : ℂ) • x))).re = 0 := by
  rw [inner_smul_right, re_neg_I_mul', Gr, inner_sub_right, inner_add_right, inner_smul_right,
    inner_smul_right, map_smul, inner_smul_right, inner_AN_self, Complex.sub_im, Complex.add_im,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul, inner_TP_smul_im,
    inner_TP_smul_im, Complex.ofReal_im]
  ring

/-- **Truncated solutions**: global, with conserved mass and truncated energy. -/
theorem trunc_solution (p : ℕ) (ha : 0 < a) (hb : 0 < b) (β γ : ℝ) (N : ℕ) (u₀ : L2 d) :
    ∃ W : ℝ → L2 d, W 0 = u₀ ∧ (∀ t, HasDerivAt W ((-I) • Gr p ha hb β γ N (W t)) t) ∧
      (∀ t, ‖W t‖ = ‖u₀‖) ∧ ∀ t, EN p a b β γ N (W t) = EN p a b β γ N u₀ := by
  have hlip : LipschitzWith (‖AN (d := d) p N‖₊ + ‖γ‖₊ * Kt a N + ‖β‖₊ * Kt b N)
      fun u : L2 d => (-I) • Gr p ha hb β γ N u := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul, ← dist_eq_norm]
    exact (Gr_lip p ha hb β γ N).dist_le_mul f g
  obtain ⟨W, h0, h1, h2⟩ := global_ode hlip (Vf_norm p ha hb β γ N) u₀
  refine ⟨W, h0, h1, h2, fun t => ?_⟩
  have h3 : ∀ t, HasDerivAt (fun t => EN p a b β γ N (W t)) 0 t := by
    intro t
    have h4 := hasDerivAt_of_taylor (fun f => EN_taylor p ha hb β γ N f (W t)) (h1 t) rfl
    rwa [re_inner_neg_I] at h4
  rw [← h0]
  exact is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt) (fun t => (h3 t).deriv) t 0

end ReyesMath.GC03
