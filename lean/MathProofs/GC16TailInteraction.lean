import MathProofs.GC16EulerLagrange

/-!
# GC16: quadratic bound for the tail interaction of an equality pair

If two minimizers `U`, `B` with the same multiplier saturate subadditivity,
`I(M U + M B) = I(M U) + I(M B)`, then testing the merged trial field `U + B`, rescaled to mass
`M U + M B`, bounds the linear interaction `-Re ⟪F(U), B⟫` by quantities that are quadratic in the
overlap of `U` and `B`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate
namespace ReyesMath.GC16EulerLagrange
open Sobolev Sobolev.H2 StrictBinding GC06SpectralMerging

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

/-! ### Pointwise expansions -/

theorem norm_add_sq_re (z w : ℂ) : ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (conj z * w).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem abs_re_conj_mul_le (z w : ℂ) : |(conj z * w).re| ≤ ‖z‖ * ‖w‖ := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, Complex.norm_conj]

theorem two_re_conj_fnl (β γ : ℝ) (z w : ℂ) : 2 * (conj (fnl β γ z) * w).re =
    (-β * ‖z‖ ^ 2 + γ * ‖z‖ ^ 4) * (2 * (conj z * w).re) := by
  rw [fnl_eq, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]; ring

theorem pow_cross_bounds {p q r R : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpR : p ≤ R) (hqR : q ≤ R)
    (hr : |r| ≤ p * q) :
    |(p ^ 2 + q ^ 2 + 2 * r) ^ 2 - p ^ 4 - q ^ 4| ≤ 14 * R ^ 2 * (p * q) ∧
    |(p ^ 2 + q ^ 2 + 2 * r) ^ 3 - p ^ 6 - q ^ 6| ≤ 62 * R ^ 4 * (p * q) ∧
    |(p ^ 2 + q ^ 2 + 2 * r) ^ 2 - p ^ 4 - q ^ 4 - 4 * r * (p ^ 2 + q ^ 2)| ≤ 6 * (p ^ 2 * q ^ 2) ∧
    |(p ^ 2 + q ^ 2 + 2 * r) ^ 3 - p ^ 6 - q ^ 6 - 6 * r * (p ^ 4 + q ^ 4)| ≤
      50 * R ^ 2 * (p ^ 2 * q ^ 2) := by
  have hR : 0 ≤ R := hp.trans hpR
  set u := p * q with hu
  have hu0 : 0 ≤ u := mul_nonneg hp hq
  have huR : u ≤ R ^ 2 := by rw [hu, sq]; exact mul_le_mul hpR hqR hq hR
  have hp2 : p ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hp hpR 2
  have hq2 : q ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hq hqR 2
  have hA0 : 0 ≤ p ^ 2 + q ^ 2 := by positivity
  have hA : p ^ 2 + q ^ 2 ≤ 2 * R ^ 2 := by linarith
  have hr2 : r ^ 2 ≤ u ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hpq : p ^ 2 * q ^ 2 = u ^ 2 := by rw [hu]; ring
  have huu : u ^ 2 ≤ R ^ 2 * u := by rw [sq]; exact mul_le_mul_of_nonneg_right huR hu0
  have hRu : 0 ≤ R ^ 2 * u := by positivity
  -- products
  have b1 : |r * (p ^ 2 + q ^ 2)| ≤ 2 * (R ^ 2 * u) := by
    rw [abs_mul, abs_of_nonneg hA0]
    calc _ ≤ u * (2 * R ^ 2) := mul_le_mul hr hA hA0 hu0
      _ = _ := by ring
  have b2 : (p ^ 2 + q ^ 2) * r ^ 2 ≤ 2 * (R ^ 2 * u ^ 2) := by
    calc _ ≤ (2 * R ^ 2) * u ^ 2 := mul_le_mul hA hr2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have b2' : 0 ≤ (p ^ 2 + q ^ 2) * r ^ 2 := by positivity
  have b3 : |r ^ 3| ≤ R ^ 2 * u ^ 2 := by
    rw [abs_pow]
    calc |r| ^ 3 = |r| * |r| ^ 2 := by ring
      _ ≤ R ^ 2 * u ^ 2 := mul_le_mul (hr.trans huR) (pow_le_pow_left₀ (abs_nonneg _) hr 2)
          (by positivity) (by positivity)
  have b4 : |r * u ^ 2| ≤ R ^ 2 * u ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
    exact mul_le_mul_of_nonneg_right (hr.trans huR) (sq_nonneg _)
  have b5 : (p ^ 2 + q ^ 2) * u ^ 2 ≤ 2 * (R ^ 2 * u ^ 2) := by
    calc _ ≤ (2 * R ^ 2) * u ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
      _ = _ := by ring
  have b5' : 0 ≤ (p ^ 2 + q ^ 2) * u ^ 2 := by positivity
  have b6 : |r * (p ^ 4 + q ^ 4)| ≤ 2 * (R ^ 4 * u) := by
    have h4 : p ^ 4 + q ^ 4 ≤ 2 * R ^ 4 := by
      have := pow_le_pow_left₀ hp hpR 4
      have := pow_le_pow_left₀ hq hqR 4
      linarith
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p ^ 4 + q ^ 4)]
    calc _ ≤ u * (2 * R ^ 4) := mul_le_mul hr h4 (by positivity) hu0
      _ = _ := by ring
  have b7 : R ^ 2 * u ^ 2 ≤ R ^ 4 * u := by
    calc _ ≤ R ^ 2 * (R ^ 2 * u) := mul_le_mul_of_nonneg_left huu (by positivity)
      _ = _ := by ring
  have e2 : (p ^ 2 + q ^ 2 + 2 * r) ^ 2 - p ^ 4 - q ^ 4 =
      2 * u ^ 2 + 4 * r ^ 2 + 4 * (r * (p ^ 2 + q ^ 2)) := by rw [← hpq]; ring
  have e3 : (p ^ 2 + q ^ 2 + 2 * r) ^ 3 - p ^ 6 - q ^ 6 =
      3 * ((p ^ 2 + q ^ 2) * u ^ 2) + 6 * (r * (p ^ 4 + q ^ 4)) + 12 * (r * u ^ 2) +
        12 * ((p ^ 2 + q ^ 2) * r ^ 2) + 8 * r ^ 3 := by rw [← hpq]; ring
  have c1 := abs_le.1 b1
  have c3 := abs_le.1 b3
  have c4 := abs_le.1 b4
  have c6 := abs_le.1 b6
  have hr20 := sq_nonneg r
  have hu20 := sq_nonneg u
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2, abs_le]; constructor <;> nlinarith only [c1.1, c1.2, hr2, hr20, hu20, huu, hRu]
  · rw [e3, abs_le]
    constructor <;> nlinarith only [c3.1, c3.2, c4.1, c4.2, c6.1, c6.2, b2, b2', b5, b5', b7]
  · rw [e2, hpq, abs_le]; constructor <;> nlinarith only [hr2, hr20, hu20]
  · rw [e3, hpq, abs_le]
    constructor <;> nlinarith only [c3.1, c3.2, c4.1, c4.2, b2, b2', b5, b5']

theorem nfun_add_remainder (β γ : ℝ) {z w : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    |nfun β γ (z + w) - nfun β γ z - nfun β γ w - 2 * (conj (fnl β γ z) * w).re -
      2 * (conj (fnl β γ w) * z).re| ≤
      (3 * |β| + 17 * |γ| * R ^ 2) * (‖z‖ ^ 2 * ‖w‖ ^ 2) := by
  obtain ⟨-, -, h3, h4⟩ := pow_cross_bounds (norm_nonneg z) (norm_nonneg w) hz hw
    (abs_re_conj_mul_le z w)
  have hs := norm_add_sq_re z w
  set r := (conj z * w).re with hr
  have hr' : (conj w * z).re = r := by
    rw [hr, ← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
  rw [two_re_conj_fnl, two_re_conj_fnl, hr', ← hr]
  have e : nfun β γ (z + w) - nfun β γ z - nfun β γ w -
      (-β * ‖z‖ ^ 2 + γ * ‖z‖ ^ 4) * (2 * r) - (-β * ‖w‖ ^ 2 + γ * ‖w‖ ^ 4) * (2 * r) =
      -β / 2 * ((‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * r) ^ 2 - ‖z‖ ^ 4 - ‖w‖ ^ 4 -
        4 * r * (‖z‖ ^ 2 + ‖w‖ ^ 2)) +
      γ / 3 * ((‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * r) ^ 3 - ‖z‖ ^ 6 - ‖w‖ ^ 6 -
        6 * r * (‖z‖ ^ 4 + ‖w‖ ^ 4)) := by
    rw [nfun, nfun, nfun, show ‖z + w‖ ^ 4 = (‖z + w‖ ^ 2) ^ 2 by ring,
      show ‖z + w‖ ^ 6 = (‖z + w‖ ^ 2) ^ 3 by ring, hs]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ |β| / 2)
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ |γ| / 3)
  have h7 : 0 ≤ |γ| * R ^ 2 * (‖z‖ ^ 2 * ‖w‖ ^ 2) := by positivity
  linarith only [h5, h6, h7]

/-! ### Integrated expansions -/

/-- The first overlap `∫ |u||b|`. -/
noncomputable def ov1 (e g : Hsp 2) : ℝ := ∫ x, ‖vl e x‖ * ‖vl g x‖

/-- The second overlap `∫ |u|²|b|²`. -/
noncomputable def ov2 (e g : Hsp 2) : ℝ := ∫ x, ‖vl e x‖ ^ 2 * ‖vl g x‖ ^ 2

theorem integrable_ov1 (e g : Hsp 2) : Integrable fun x => ‖vl e x‖ * ‖vl g x‖ := by
  refine (integrable_conj_mul_L2 (vl e) (vl g)).norm.congr (Eventually.of_forall fun x => ?_)
  simp only [norm_mul, Complex.norm_conj]

theorem integrable_ov2 (e g : Hsp 2) : Integrable fun x => ‖vl e x‖ ^ 2 * ‖vl g x‖ ^ 2 := by
  refine ((integrable_ov1 e g).const_mul (‖e‖ * ‖g‖)).mono'
    (((Lp.aestronglyMeasurable (vl e)).norm.pow 2).mul
      ((Lp.aestronglyMeasurable (vl g)).norm.pow 2)) ?_
  filter_upwards [ae_norm_vl_le e, ae_norm_vl_le g] with x h1 h2
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖vl e x‖ ^ 2 * ‖vl g x‖ ^ 2 = (‖vl e x‖ * ‖vl g x‖) * (‖vl e x‖ * ‖vl g x‖) := by ring
    _ ≤ (‖e‖ * ‖g‖) * (‖vl e x‖ * ‖vl g x‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)) (by positivity)

theorem ov1_nonneg (e g : Hsp 2) : 0 ≤ ov1 e g := integral_nonneg fun _ => by positivity
theorem ov2_nonneg (e g : Hsp 2) : 0 ≤ ov2 e g := integral_nonneg fun _ => by positivity

theorem re_inner_eq (f h : L2 2) : (inner ℂ f h).re = ∫ x, (conj (f x) * h x).re := by
  rw [L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [RCLike.inner_apply, RCLike.re_to_complex]
  ring_nf

theorem abs_re_inner_le (e g : Hsp 2) : |(inner ℂ (vl e) (vl g)).re| ≤ ov1 e g := by
  rw [re_inner_eq]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (integrable_ov1 e g)
    (Eventually.of_forall fun x => abs_re_conj_mul_le _ _))

theorem norm_fnl_le (β γ : ℝ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖fnl β γ z‖ ≤ (|β| * R ^ 2 + |γ| * R ^ 4) * ‖z‖ := by
  rw [fnl_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ 4)]
  gcongr

theorem abs_re_inner_Fnl_le (β γ : ℝ) {e : Hsp 2} (g : Hsp 2) {R : ℝ} (he : ‖e‖ ≤ R) :
    |(inner ℂ (vl (Fnl β γ e)) (vl g)).re| ≤ (|β| * R ^ 2 + |γ| * R ^ 4) * ov1 e g := by
  rw [re_inner_eq, ov1, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ((integrable_ov1 e g).const_mul _) ?_)
  filter_upwards [ae_norm_vl_le e, vl_Fnl_ae β γ e] with x h1 h2
  refine (abs_re_conj_mul_le _ _).trans ?_
  rw [h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_fnl_le β γ (h1.trans he)) (norm_nonneg _)

theorem integral_three {f g h : R2 → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hh : Integrable h) :
    (∫ x, f x) - (∫ x, g x) - (∫ x, h x) = ∫ x, (f x - g x - h x) := by
  have h1 : Integrable fun x => f x - g x := hf.sub hg
  rw [← integral_sub hf hg, ← integral_sub h1 hh]

theorem Nsp_add (β γ : ℝ) {e g : Hsp 2} {R : ℝ} (he : ‖e‖ ≤ R) (hg : ‖g‖ ≤ R) :
    |Nsp β γ (e + g) - Nsp β γ e - Nsp β γ g - 2 * (inner ℂ (vl (Fnl β γ e)) (vl g)).re -
      2 * (inner ℂ (vl (Fnl β γ g)) (vl e)).re| ≤
      (3 * |β| + 17 * |γ| * R ^ 2) * ov2 e g := by
  have i0 := integrable_nfun β γ (e + g)
  have i1 := integrable_nfun β γ e
  have i2 := integrable_nfun β γ g
  have i3 := ((integrable_conj_mul_L2 (vl (Fnl β γ e)) (vl g)).re).const_mul 2
  have i4 := ((integrable_conj_mul_L2 (vl (Fnl β γ g)) (vl e)).re).const_mul 2
  have h : Nsp β γ (e + g) - Nsp β γ e - Nsp β γ g - 2 * (inner ℂ (vl (Fnl β γ e)) (vl g)).re -
      2 * (inner ℂ (vl (Fnl β γ g)) (vl e)).re =
      ∫ x, (nfun β γ (vl (e + g) x) - nfun β γ (vl e x) - nfun β γ (vl g x) -
        2 * (conj (vl (Fnl β γ e) x) * vl g x).re - 2 * (conj (vl (Fnl β γ g) x) * vl e x).re) := by
    rw [re_inner_eq, re_inner_eq, Nsp, Nsp, Nsp, ← integral_const_mul, ← integral_const_mul,
      integral_three i0 i1 i2]
    exact integral_three ((i0.sub i1).sub i2) i3 i4
  rw [h, ov2, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ((integrable_ov2 e g).const_mul _) ?_)
  filter_upwards [ae_norm_vl_le e, ae_norm_vl_le g, vl_Fnl_ae β γ e, vl_Fnl_ae β γ g,
    Lp.coeFn_add (vl e) (vl g)] with x h1 h2 h3 h4 h5
  have h6 : vl (e + g) x = vl e x + vl g x := h5
  rw [h3, h4, h6]
  exact nfun_add_remainder β γ (h1.trans he) (h2.trans hg)

theorem Q_add {e g : Hsp 2} {R : ℝ} (he : ‖e‖ ≤ R) (hg : ‖g‖ ≤ R) :
    |Q (ofSp (e + g)) - Q (ofSp e) - Q (ofSp g)| ≤ 14 * R ^ 2 * ov1 e g := by
  have i0 := integrable_Q (ofSp (e + g))
  have i1 := integrable_Q (ofSp e)
  have i2 := integrable_Q (ofSp g)
  rw [Q, Q, Q, integral_three i0 i1 i2, ov1, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ((integrable_ov1 e g).const_mul _) ?_)
  filter_upwards [ae_norm_vl_le e, ae_norm_vl_le g, Lp.coeFn_add (vl e) (vl g)] with x h1 h2 h5
  have h6 : (ofSp (e + g)).val x = vl e x + vl g x := h5
  have h := (pow_cross_bounds (norm_nonneg _) (norm_nonneg _) (h1.trans he) (h2.trans hg)
    (abs_re_conj_mul_le (vl e x) (vl g x))).1
  rw [← norm_add_sq_re, ← pow_mul] at h
  rw [h6]
  exact h

theorem S_add {e g : Hsp 2} {R : ℝ} (he : ‖e‖ ≤ R) (hg : ‖g‖ ≤ R) :
    |S (ofSp (e + g)) - S (ofSp e) - S (ofSp g)| ≤ 62 * R ^ 4 * ov1 e g := by
  have i0 := integrable_S (ofSp (e + g))
  have i1 := integrable_S (ofSp e)
  have i2 := integrable_S (ofSp g)
  rw [S, S, S, integral_three i0 i1 i2, ov1, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ((integrable_ov1 e g).const_mul _) ?_)
  filter_upwards [ae_norm_vl_le e, ae_norm_vl_le g, Lp.coeFn_add (vl e) (vl g)] with x h1 h2 h5
  have h6 : (ofSp (e + g)).val x = vl e x + vl g x := h5
  have h := (pow_cross_bounds (norm_nonneg _) (norm_nonneg _) (h1.trans he) (h2.trans hg)
    (abs_re_conj_mul_le (vl e x) (vl g x))).2.1
  rw [← norm_add_sq_re, ← pow_mul] at h
  rw [h6]
  exact h

/-! ### The comparison -/

set_option maxHeartbeats 1600000 in
/-- Real arithmetic of the merged-trial comparison. -/
theorem merge_arith {β γ ω a b δ P P2 J X T Q S Te Qe Se Tg Qg Sg ρ c1 c2 c3 C₁ q s E0 : ℝ}
    (hm : 0 < a + b) (hP : 0 ≤ P) (hP2 : 0 ≤ P2) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hC₁ : 0 ≤ C₁)
    (hδ : |δ| ≤ P) (hJ : |J| ≤ c3 * P) (hX : |X| ≤ c3 * P)
    (hT : T = Te + Tg + 2 * (ω * δ - X))
    (hQ : |Q - Qe - Qg| ≤ c1 * P) (hS : |S - Se - Sg| ≤ c2 * P)
    (hLe : Te - β * Qe + γ * Se = ω * a) (hLg : Tg - β * Qg + γ * Sg = ω * b)
    (hE : T - β / 2 * Q + γ / 3 * S = E0 + 2 * ω * δ + 2 * J + ρ) (hρ : |ρ| ≤ C₁ * P2)
    (hQ0 : |Q| ≤ q) (hS0 : |S| ≤ s)
    (hmin : ∀ τ : ℝ, 0 ≤ τ → τ * (a + b + 2 * δ) = a + b →
      E0 ≤ τ * T - β / 2 * (τ ^ 2 * Q) + γ / 3 * (τ ^ 3 * S)) :
    -J ≤ (C₁ + 4 * c3 / (a + b) + 8 * |ω| / (a + b) +
      4 * (2 * |ω| + 2 * c3 + |β| * c1 + |γ| * c2) / (a + b) +
      16 * (|β| * q + 2 * |γ| * s) / (a + b) ^ 2) * (P ^ 2 + P2) := by
  set m := a + b with hmdef
  set c4 := 2 * |ω| + 2 * c3 + |β| * c1 + |γ| * c2 with hc4
  have hc40 : 0 ≤ c4 := by positivity
  have hq : 0 ≤ q := (abs_nonneg _).trans hQ0
  have hs : 0 ≤ s := (abs_nonneg _).trans hS0
  set c5 := |β| * q + 2 * |γ| * s with hc5
  have hc50 : 0 ≤ c5 := by positivity
  have t1 : 0 ≤ 4 * c3 / m := by positivity
  have t2 : 0 ≤ 8 * |ω| / m := by positivity
  have t3 : 0 ≤ 4 * c4 / m := by positivity
  have t4 : 0 ≤ 16 * c5 / m ^ 2 := by positivity
  have hP20 : 0 ≤ P ^ 2 := sq_nonneg P
  rcases le_or_gt P (m / 4) with hPm | hPm
  · have hδ' := abs_le.1 hδ
    have hD : m / 2 ≤ m + 2 * δ := by linarith only [hδ'.1, hPm]
    have hD0 : 0 < m + 2 * δ := by linarith only [hD, hm]
    have hmin' := hmin (m / (m + 2 * δ)) (by positivity) (div_mul_cancel₀ _ hD0.ne')
    set x := m / (m + 2 * δ) - 1 with hx
    have hxe : x = -2 * δ / (m + 2 * δ) := by rw [hx]; field_simp; ring
    have hx1 : |x| ≤ 4 * P / m := by
      rw [hxe, abs_div, abs_of_pos hD0, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        div_le_div_iff₀ hD0 hm]
      have g1 : |δ| * m ≤ P * m := mul_le_mul_of_nonneg_right hδ hm.le
      have g2 : P * (m / 2) ≤ P * (m + 2 * δ) := mul_le_mul_of_nonneg_left hD hP
      linarith only [g1, g2]
    have hx2 : |x| ≤ 1 := hx1.trans (by rw [div_le_one hm]; linarith only [hPm])
    have hx3 : |x + 2 * δ / m| ≤ 8 * P ^ 2 / m ^ 2 := by
      have e : x + 2 * δ / m = 4 * δ ^ 2 / (m * (m + 2 * δ)) := by rw [hxe]; field_simp; ring
      rw [e, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : δ ^ 2 ≤ P ^ 2 := by rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
      have h2 : δ ^ 2 * m ^ 2 ≤ P ^ 2 * (2 * (m * (m + 2 * δ))) :=
        mul_le_mul h1 (by
          have g2 : m * (m / 2) ≤ m * (m + 2 * δ) := mul_le_mul_of_nonneg_left hD hm.le
          linarith only [g2]) (by positivity) hP20
      linarith only [h2]
    have hτ : m / (m + 2 * δ) = 1 + x := by rw [hx]; ring
    rw [hτ] at hmin'
    set ℓ := 2 * ω * δ - 2 * X - β * (Q - Qe - Qg) + γ * (S - Se - Sg) with hℓ
    have hL : T - β * Q + γ * S = ω * m + ℓ := by
      rw [hℓ, hT, hmdef]; linear_combination hLe + hLg
    have hℓb : |ℓ| ≤ c4 * P := by
      have a1 : |2 * ω * δ| ≤ 2 * |ω| * P := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr
      have a2 : |β * (Q - Qe - Qg)| ≤ |β| * (c1 * P) := by rw [abs_mul]; gcongr
      have a3 : |γ * (S - Se - Sg)| ≤ |γ| * (c2 * P) := by rw [abs_mul]; gcongr
      rw [abs_le] at a1 a2 a3 hX
      rw [hℓ, hc4, abs_le]
      constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, hX.1, hX.2]
    have hexp : (1 + x) * T - β / 2 * ((1 + x) ^ 2 * Q) + γ / 3 * ((1 + x) ^ 3 * S) =
        (T - β / 2 * Q + γ / 3 * S) + x * (T - β * Q + γ * S) +
          x ^ 2 * (-β / 2 * Q + γ * S + x * (γ / 3 * S)) := by ring
    rw [hexp, hE, hL] at hmin'
    have b1 : ω * m * (x + 2 * δ / m) ≤ 8 * |ω| / m * P ^ 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hm]
      calc |ω| * m * |x + 2 * δ / m| ≤ |ω| * m * (8 * P ^ 2 / m ^ 2) := by gcongr
        _ = _ := by field_simp
    have b1' : ω * m * (x + 2 * δ / m) = ω * m * x + 2 * ω * δ := by field_simp
    have b2 : x * ℓ ≤ 4 * c4 / m * P ^ 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc |x| * |ℓ| ≤ (4 * P / m) * (c4 * P) := mul_le_mul hx1 hℓb (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have b3 : x ^ 2 * (-β / 2 * Q + γ * S + x * (γ / 3 * S)) ≤ 16 * c5 / m ^ 2 * P ^ 2 := by
      have h1 : |-β / 2 * Q + γ * S + x * (γ / 3 * S)| ≤ c5 := by
        have a1 : |-β / 2 * Q| ≤ |β| / 2 * q := by
          rw [abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr
        have a2 : |γ * S| ≤ |γ| * s := by rw [abs_mul]; gcongr
        have a3 : |x * (γ / 3 * S)| ≤ 1 * (|γ| / 3 * s) := by
          rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; gcongr
        have a4 := abs_add_le (-β / 2 * Q + γ * S) (x * (γ / 3 * S))
        have a5 := abs_add_le (-β / 2 * Q) (γ * S)
        have a6 : 0 ≤ |β| * q := by positivity
        have a7 : 0 ≤ |γ| * s := by positivity
        rw [hc5]; linarith only [a1, a2, a3, a4, a5, a6, a7]
      have h2 : x ^ 2 ≤ (4 * P / m) ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx1 2
      calc _ ≤ x ^ 2 * c5 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) (sq_nonneg _)
        _ ≤ (4 * P / m) ^ 2 * c5 := mul_le_mul_of_nonneg_right h2 hc50
        _ = _ := by ring
    have hρ' := (le_abs_self ρ).trans hρ
    have key : -2 * J ≤ C₁ * P2 + (8 * |ω| / m + 4 * c4 / m + 16 * c5 / m ^ 2) * P ^ 2 := by
      rw [b1'] at b1
      linarith only [hmin', b1, b2, b3, hρ']
    have n1 : 0 ≤ (8 * |ω| / m + 4 * c4 / m + 16 * c5 / m ^ 2) * P2 := by positivity
    have n2 : 0 ≤ (C₁ + 4 * c3 / m) * P ^ 2 := by positivity
    have n3 : 0 ≤ 4 * c3 / m * P2 := by positivity
    have n4 : 0 ≤ (8 * |ω| / m + 4 * c4 / m + 16 * c5 / m ^ 2) * P ^ 2 := by positivity
    have n5 : 0 ≤ C₁ * P2 := by positivity
    linarith only [key, n1, n2, n3, n4, n5]
  · have h1 : -J ≤ c3 * P := (neg_le_abs J).trans hJ
    have h2 : c3 * P ≤ 4 * c3 / m * P ^ 2 := by
      have : 1 ≤ 4 * P / m := by rw [one_le_div hm]; linarith only [hPm]
      calc c3 * P = c3 * P * 1 := by ring
        _ ≤ c3 * P * (4 * P / m) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have n1 : 0 ≤ (C₁ + 8 * |ω| / m + 4 * c4 / m + 16 * c5 / m ^ 2) * P ^ 2 := by positivity
    have n2 : 0 ≤ (C₁ + 4 * c3 / m + 8 * |ω| / m + 4 * c4 / m + 16 * c5 / m ^ 2) * P2 := by
      positivity
    linarith only [h1, h2, n1, n2]

theorem Q_ofSp_abs_le {e : Hsp 2} {R : ℝ} (he : ‖e‖ ≤ R) : |Q (ofSp e)| ≤ R ^ 4 := by
  have h0 := Q_nonneg (ofSp e)
  have hR : 0 ≤ R := (norm_nonneg _).trans he
  rw [abs_of_nonneg h0, Q]
  have h1 : ∫ x, ‖(ofSp e).val x‖ ^ 4 ≤ ∫ x, R ^ 2 * ‖vl e x‖ ^ 2 := by
    refine integral_mono_ae (integrable_Q (ofSp e)) ((integrable_sq_val (ofSp e)).const_mul _) ?_
    filter_upwards [ae_norm_vl_le e] with x hx
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hx.trans he) 2
    calc ‖(ofSp e).val x‖ ^ 4 = ‖vl e x‖ ^ 2 * ‖vl e x‖ ^ 2 := by rw [ofSp_val']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  rw [integral_const_mul, ← norm_sq_L2] at h1
  have h3 : ‖vl e‖ ^ 2 ≤ R ^ 2 := by
    have := M_le_norm_sq (ofSp e)
    rw [toSp_ofSp, M_ofSp] at this
    exact this.trans (pow_le_pow_left₀ (norm_nonneg _) he 2)
  calc _ ≤ _ := h1
    _ ≤ R ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = R ^ 4 := by ring

theorem S_ofSp_abs_le {e : Hsp 2} {R : ℝ} (he : ‖e‖ ≤ R) : |S (ofSp e)| ≤ R ^ 6 := by
  have h0 := S_nonneg (ofSp e)
  have hR : 0 ≤ R := (norm_nonneg _).trans he
  have hQ := Q_ofSp_abs_le he
  rw [abs_of_nonneg (Q_nonneg _)] at hQ
  rw [abs_of_nonneg h0, S]
  have h1 : ∫ x, ‖(ofSp e).val x‖ ^ 6 ≤ ∫ x, R ^ 2 * ‖(ofSp e).val x‖ ^ 4 := by
    refine integral_mono_ae (integrable_S (ofSp e)) ((integrable_Q (ofSp e)).const_mul _) ?_
    filter_upwards [ae_norm_vl_le e] with x hx
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hx.trans he) 2
    calc ‖(ofSp e).val x‖ ^ 6 = ‖vl e x‖ ^ 2 * ‖(ofSp e).val x‖ ^ 4 := by rw [ofSp_val']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
  rw [integral_const_mul] at h1
  calc _ ≤ _ := h1
    _ ≤ R ^ 2 * R ^ 4 := mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = R ^ 6 := by ring

/-- **Quadratic interaction bound**, with a constant that depends only on the common data. -/
theorem interaction_bound (hγ : 0 < γ) {a b ω R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 ≤ R)
    (heq : Imin β γ k (a + b) = Imin β γ k a + Imin β γ k b) :
    ∃ C, 0 ≤ C ∧ ∀ U B : H2 2, M U = a → M B = b → energy β γ k U = Imin β γ k a →
      energy β γ k B = Imin β γ k b → multiplier β γ k U = ω → multiplier β γ k B = ω →
      ‖toSp U‖ ≤ R → ‖toSp B‖ ≤ R →
      -(inner ℂ (vl (Fnl β γ (toSp U))) (vl (toSp B))).re ≤
        C * (ov1 (toSp U) (toSp B) ^ 2 + ov2 (toSp U) (toSp B)) := by
  set c1 := 14 * R ^ 2
  set c2 := 62 * R ^ 4
  set c3 := |β| * R ^ 2 + |γ| * R ^ 4
  set C₁ := 3 * |β| + 17 * |γ| * R ^ 2
  set q := (2 * R) ^ 4
  set s := (2 * R) ^ 6
  refine ⟨_, ?_, fun U B hMU hMB hEU hEB hωU hωB hUR hBR => merge_arith
    (ω := ω) (a := a) (b := b) (δ := (inner ℂ (vl (toSp U)) (vl (toSp B))).re)
    (X := (inner ℂ (vl (Fnl β γ (toSp B))) (vl (toSp U))).re)
    (T := T k (ofSp (toSp U + toSp B))) (Q := Q (ofSp (toSp U + toSp B)))
    (S := S (ofSp (toSp U + toSp B))) (Te := T k U) (Qe := Q U) (Se := S U)
    (Tg := T k B) (Qg := Q B) (Sg := S B) (c1 := c1) (c2 := c2) (c3 := c3) (C₁ := C₁) (q := q)
    (s := s) (E0 := Imin β γ k a + Imin β γ k b) (β := β) (γ := γ)
    (ρ := Nsp β γ (toSp U + toSp B) - Nsp β γ (toSp U) - Nsp β γ (toSp B) -
      2 * (inner ℂ (vl (Fnl β γ (toSp U))) (vl (toSp B))).re -
      2 * (inner ℂ (vl (Fnl β γ (toSp B))) (vl (toSp U))).re)
    (add_pos ha hb) (ov1_nonneg _ _) (ov2_nonneg _ _) (by positivity) (by positivity)
    (by positivity) (by positivity) (abs_re_inner_le _ _) (abs_re_inner_Fnl_le β γ _ hUR) ?_ ?_ ?_
    ?_ ?_ ?_ ?_ (Nsp_add β γ hUR hBR) ?_ ?_ ?_⟩
  · positivity
  · have h := abs_re_inner_Fnl_le β γ (toSp U) hBR
    have e : ov1 (toSp B) (toSp U) = ov1 (toSp U) (toSp B) := by
      unfold ov1; simp_rw [mul_comm]
    rwa [e] at h
  · -- kinetic term
    have hEL := congrArg Complex.re (euler_lagrange hγ B (hMB ▸ hb) (hMB.symm ▸ hEB) (toSp U))
    rw [Complex.add_re, hωB, Complex.re_ofReal_mul] at hEL
    have e1 : (inner ℂ (vl (toSp B)) (vl (toSp U))).re = (inner ℂ (vl (toSp U)) (vl (toSp B))).re :=
      inner_re_symm (𝕜 := ℂ) _ _
    have e2 : (inner ℂ (Asp k (toSp B)) (Asp k (toSp U))).re =
        (inner ℂ (Asp k (toSp U)) (Asp k (toSp B))).re := inner_re_symm (𝕜 := ℂ) _ _
    rw [e1, e2] at hEL
    have h := norm_add_sq (𝕜 := ℂ) (Asp k (toSp U)) (Asp k (toSp B))
    have e3 : T k (ofSp (toSp U + toSp B)) = ‖Asp k (toSp U) + Asp k (toSp B)‖ ^ 2 := by
      rw [T_ofSp, Asp_add]
    have e4 : T k U = ‖Asp k (toSp U)‖ ^ 2 := rfl
    have e5 : T k B = ‖Asp k (toSp B)‖ ^ 2 := rfl
    rw [e3, h, e4, e5, RCLike.re_to_complex]
    linear_combination 2 * hEL
  · have h := Q_add hUR hBR; rwa [ofSp_toSp, ofSp_toSp] at h
  · have h := S_add hUR hBR; rwa [ofSp_toSp, ofSp_toSp] at h
  · rw [← hωU, multiplier, hMU, div_mul_cancel₀ _ ha.ne']
  · rw [← hωB, multiplier, hMB, div_mul_cancel₀ _ hb.ne']
  · have hE : ∀ e : Hsp 2, Esp β γ k e = T k (ofSp e) + Nsp β γ e := fun e => by
      rw [Esp, T_ofSp]
    have hN : Nsp β γ (toSp U + toSp B) =
        -β / 2 * Q (ofSp (toSp U + toSp B)) + γ / 3 * S (ofSp (toSp U + toSp B)) := by
      rw [Nsp_eq]
    have hU' : Imin β γ k a = T k U + Nsp β γ (toSp U) := by
      rw [← hEU, energy_eq_Esp, hE, ofSp_toSp]
    have hB' : Imin β γ k b = T k B + Nsp β γ (toSp B) := by
      rw [← hEB, energy_eq_Esp, hE, ofSp_toSp]
    have hEL := congrArg Complex.re (euler_lagrange hγ B (hMB ▸ hb) (hMB.symm ▸ hEB) (toSp U))
    rw [Complex.add_re, hωB, Complex.re_ofReal_mul] at hEL
    have e1 : (inner ℂ (vl (toSp B)) (vl (toSp U))).re = (inner ℂ (vl (toSp U)) (vl (toSp B))).re :=
      inner_re_symm (𝕜 := ℂ) _ _
    have e2 : (inner ℂ (Asp k (toSp B)) (Asp k (toSp U))).re =
        (inner ℂ (Asp k (toSp U)) (Asp k (toSp B))).re := inner_re_symm (𝕜 := ℂ) _ _
    rw [e1, e2] at hEL
    have h := norm_add_sq (𝕜 := ℂ) (Asp k (toSp U)) (Asp k (toSp B))
    have e3 : T k (ofSp (toSp U + toSp B)) = ‖Asp k (toSp U) + Asp k (toSp B)‖ ^ 2 := by
      rw [T_ofSp, Asp_add]
    have e4 : T k U = ‖Asp k (toSp U)‖ ^ 2 := rfl
    have e5 : T k B = ‖Asp k (toSp B)‖ ^ 2 := rfl
    rw [hU', hB', e4, e5]
    rw [RCLike.re_to_complex, ← e3] at h
    linear_combination h + 2 * hEL - hN
  · refine Q_ofSp_abs_le ((norm_add_le _ _).trans ?_); linarith
  · refine S_ofSp_abs_le ((norm_add_le _ _).trans ?_); linarith
  · intro τ hτ hτm
    obtain ⟨V, hVM, hVE⟩ := exists_scaled (β := β) (γ := γ) (k := k) (ofSp (toSp U + toSp B)) hτ
    have hmass : M (ofSp (toSp U + toSp B)) =
        a + b + 2 * (inner ℂ (vl (toSp U)) (vl (toSp B))).re := by
      rw [M_ofSp, vl_add, norm_add_sq (𝕜 := ℂ), ← M_eq_vl, ← M_eq_vl, hMU, hMB,
        RCLike.re_to_complex]; ring
    rw [hmass, hτm] at hVM
    have h := Imin_le_energy (β := β) (k := k) hγ hVM
    rw [hVE, heq] at h
    exact h

end ReyesMath.GC16EulerLagrange
