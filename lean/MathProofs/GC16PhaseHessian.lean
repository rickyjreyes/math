import MathProofs.GC16TailInteraction
import MathProofs.GC06PairExtraction

/-!
# GC16: the phase-averaged second variation at a minimizer with zero multiplier

If a constrained minimizer has multiplier `0`, then `T(h) + ∫ (-2β|u|² + 3γ|u|⁴)|h|² ≥ 0` for
every `h ∈ H²(ℝ²; ℂ)`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate
namespace ReyesMath.GC16EulerLagrange
open Sobolev Sobolev.H2 StrictBinding GC06SpectralMerging

local notation "R2" => EuclideanSpace ℝ (Fin 2)
variable {β γ k : ℝ}

/-- The pointwise second variation of the potential energy. -/
noncomputable def hq (β γ : ℝ) (z w : ℂ) : ℝ :=
  -β * (‖z‖ ^ 2 * ‖w‖ ^ 2 + 2 * (conj z * w).re ^ 2) +
    γ * (‖z‖ ^ 4 * ‖w‖ ^ 2 + 4 * ‖z‖ ^ 2 * (conj z * w).re ^ 2)

/-- The phase-averaged weight. -/
noncomputable def wt (β γ : ℝ) (z : ℂ) : ℝ := -2 * β * ‖z‖ ^ 2 + 3 * γ * ‖z‖ ^ 4

theorem hq_phase (β γ : ℝ) (z w : ℂ) :
    hq β γ z w + hq β γ z (I * w) = 2 * (wt β γ z * ‖w‖ ^ 2) := by
  have h1 : (conj z * (I * w)).re = -(conj z * w).im := by
    rw [show conj z * (I * w) = I * (conj z * w) by ring, Complex.I_mul_re]
  have h2 : (conj z * w).re ^ 2 + (conj z * w).im ^ 2 = ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow, ← Complex.norm_conj z, ← norm_mul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]; ring
  rw [hq, hq, h1, norm_mul, Complex.norm_I, one_mul, wt]
  linear_combination (-2 * β + 4 * γ * ‖z‖ ^ 2) * h2

/-- Third-order Taylor estimate along a line. -/
theorem nfun_line (β γ : ℝ) {z w : ℂ} {R t : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    |nfun β γ (z + t * w) - nfun β γ z - t * (2 * (conj (fnl β γ z) * w).re) - t ^ 2 * hq β γ z w| ≤
      (3 * |β| * R ^ 2 + 20 * |γ| * R ^ 4) * ‖w‖ ^ 2 * t ^ 3 := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  set s := ‖z‖ ^ 2 with hs
  set b := ‖w‖ ^ 2 with hb
  set r := (conj z * w).re with hr
  have hs0 : 0 ≤ s := sq_nonneg _
  have hb0 : 0 ≤ b := sq_nonneg _
  have hsR : s ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hbR : b ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hr2 : r ^ 2 ≤ s * b := by
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_re_conj_mul_le z w) 2
    rw [sq_abs, mul_pow] at this; exact this
  have hrR : |r| ≤ R ^ 2 := (abs_re_conj_mul_le z w).trans (by
    rw [sq]; exact mul_le_mul hz hw (norm_nonneg _) hR)
  have h1 : ‖z + t * w‖ ^ 2 = s + 2 * t * r + t ^ 2 * b := by
    rw [norm_add_sq_re, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0,
      show conj z * (↑t * w) = (t : ℂ) * (conj z * w) by ring, Complex.re_ofReal_mul]; ring
  have e : nfun β γ (z + t * w) - nfun β γ z - t * (2 * (conj (fnl β γ z) * w).re) -
      t ^ 2 * hq β γ z w = t ^ 3 * (-β / 2 * (4 * r * b + t * b ^ 2) +
        γ / 3 * (8 * r ^ 3 + 12 * s * r * b + 3 * t * s * b ^ 2 + 12 * t * r ^ 2 * b +
          6 * t ^ 2 * r * b ^ 2 + t ^ 3 * b ^ 3)) := by
    rw [two_re_conj_fnl, nfun, nfun, hq, show ‖z + t * w‖ ^ 4 = (‖z + t * w‖ ^ 2) ^ 2 by ring,
      show ‖z + t * w‖ ^ 6 = (‖z + t * w‖ ^ 2) ^ 3 by ring, h1,
      show ‖z‖ ^ 4 = s ^ 2 by rw [hs]; ring, show ‖z‖ ^ 6 = s ^ 3 by rw [hs]; ring]
    ring
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
  have ht31 : t ^ 3 ≤ 1 := pow_le_one₀ ht0 ht1
  set A := R ^ 2 with hA
  have hA0 : 0 ≤ A := sq_nonneg _
  have g1 : |r * b| ≤ A * b := by
    rw [abs_mul, abs_of_nonneg hb0]; exact mul_le_mul_of_nonneg_right hrR hb0
  have g2 : b ^ 2 ≤ A * b := by rw [sq]; exact mul_le_mul_of_nonneg_right hbR hb0
  have g2' : 0 ≤ b ^ 2 := sq_nonneg _
  have g3 : t * b ^ 2 ≤ A * b := (mul_le_of_le_one_left g2' ht1).trans g2
  have g3' : 0 ≤ t * b ^ 2 := by positivity
  have hAb : 0 ≤ A * b := by positivity
  have hr2' : r ^ 2 ≤ A * b := hr2.trans (mul_le_mul_of_nonneg_right hsR hb0)
  have k1 : |r ^ 3| ≤ A ^ 2 * b := by
    rw [show r ^ 3 = r * r ^ 2 by ring, abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc _ ≤ A * (A * b) := mul_le_mul hrR hr2' (sq_nonneg _) hA0
      _ = _ := by ring
  have k2 : |s * r * b| ≤ A ^ 2 * b := by
    rw [mul_assoc, abs_mul, abs_of_nonneg hs0]
    calc _ ≤ A * (A * b) := mul_le_mul hsR g1 (abs_nonneg _) hA0
      _ = _ := by ring
  have k3 : t * s * b ^ 2 ≤ A ^ 2 * b := by
    calc t * s * b ^ 2 = s * (t * b ^ 2) := by ring
      _ ≤ A * (A * b) := mul_le_mul hsR g3 g3' hA0
      _ = _ := by ring
  have k3' : 0 ≤ t * s * b ^ 2 := by positivity
  have k4 : t * r ^ 2 * b ≤ A ^ 2 * b := by
    calc t * r ^ 2 * b ≤ 1 * (A * b) * A :=
          mul_le_mul (mul_le_mul ht1 hr2' (sq_nonneg _) zero_le_one) hbR hb0 (by positivity)
      _ = _ := by ring
  have k4' : 0 ≤ t * r ^ 2 * b := by positivity
  have k5 : |t ^ 2 * r * b ^ 2| ≤ A ^ 2 * b := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg g2']
    calc _ ≤ 1 * A * (A * b) :=
          mul_le_mul (mul_le_mul ht2 hrR (abs_nonneg _) zero_le_one) g2 g2' (by positivity)
      _ = _ := by ring
  have k6 : t ^ 3 * b ^ 3 ≤ A ^ 2 * b := by
    calc t ^ 3 * b ^ 3 ≤ 1 * (A * (A * b)) := by
          refine mul_le_mul ht31 ?_ (by positivity) zero_le_one
          rw [show b ^ 3 = b * b ^ 2 by ring]; exact mul_le_mul hbR g2 g2' hA0
      _ = _ := by ring
  have k6' : 0 ≤ t ^ 3 * b ^ 3 := by positivity
  have hAA : 0 ≤ A ^ 2 * b := by positivity
  have hq1 : |4 * r * b + t * b ^ 2| ≤ 6 * (A * b) := by
    have := abs_le.1 g1
    rw [abs_le]; constructor <;> nlinarith only [this.1, this.2, g3, g3', hAb]
  have hq2 : |8 * r ^ 3 + 12 * s * r * b + 3 * t * s * b ^ 2 + 12 * t * r ^ 2 * b +
          6 * t ^ 2 * r * b ^ 2 + t ^ 3 * b ^ 3| ≤ 60 * (A ^ 2 * b) := by
    have a1 := abs_le.1 k1
    have a2 := abs_le.1 k2
    have a5 := abs_le.1 k5
    rw [abs_le]
    constructor <;>
      linarith only [a1.1, a1.2, a2.1, a2.2, a5.1, a5.2, k3, k3', k4, k4', k6, k6', hAA]
  rw [e, abs_mul, abs_of_nonneg ht3, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ ht3
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have f1 := mul_le_mul_of_nonneg_left hq1 (by positivity : 0 ≤ |β| / 2)
  have f2 := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ |γ| / 3)
  rw [show R ^ 4 = A ^ 2 by rw [hA]; ring]
  linarith only [f1, f2]

theorem abs_hq_le (β γ : ℝ) {z : ℂ} (w : ℂ) {R : ℝ} (hz : ‖z‖ ≤ R) :
    |hq β γ z w| ≤ (3 * |β| * R ^ 2 + 5 * |γ| * R ^ 4) * ‖w‖ ^ 2 := by
  have hr2 : (conj z * w).re ^ 2 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_re_conj_mul_le z w) 2
    rwa [sq_abs, mul_pow] at this
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg ‖w‖)
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 4) (sq_nonneg ‖w‖)
  have h5 := mul_le_mul_of_nonneg_left hr2 (sq_nonneg ‖z‖)
  have h0 := sq_nonneg (conj z * w).re
  rw [hq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 +
    2 * (conj z * w).re ^ 2), abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ 4 * ‖w‖ ^ 2 +
    4 * ‖z‖ ^ 2 * (conj z * w).re ^ 2)]
  have a1 : ‖z‖ ^ 2 * ‖w‖ ^ 2 + 2 * (conj z * w).re ^ 2 ≤ 3 * (R ^ 2 * ‖w‖ ^ 2) := by linarith
  have a2 : ‖z‖ ^ 4 * ‖w‖ ^ 2 + 4 * ‖z‖ ^ 2 * (conj z * w).re ^ 2 ≤ 5 * (R ^ 4 * ‖w‖ ^ 2) := by
    have : ‖z‖ ^ 2 * (‖z‖ ^ 2 * ‖w‖ ^ 2) = ‖z‖ ^ 4 * ‖w‖ ^ 2 := by ring
    linarith
  have b1 := mul_le_mul_of_nonneg_left a1 (abs_nonneg β)
  have b2 := mul_le_mul_of_nonneg_left a2 (abs_nonneg γ)
  linarith

theorem continuous_hq (β γ : ℝ) : Continuous fun p : ℂ × ℂ => hq β γ p.1 p.2 := by
  have h1 : Continuous fun p : ℂ × ℂ => (conj p.1 * p.2).re :=
    Complex.continuous_re.comp ((Complex.continuous_conj.comp continuous_fst).mul continuous_snd)
  have h2 : Continuous fun p : ℂ × ℂ => ‖p.1‖ := continuous_fst.norm
  have h3 : Continuous fun p : ℂ × ℂ => ‖p.2‖ := continuous_snd.norm
  exact (continuous_const.mul (((h2.pow 2).mul (h3.pow 2)).add (continuous_const.mul (h1.pow 2)))).add
    (continuous_const.mul (((h2.pow 4).mul (h3.pow 2)).add
      ((continuous_const.mul (h2.pow 2)).mul (h1.pow 2))))

theorem integrable_hq (β γ : ℝ) (e h : Hsp 2) : Integrable fun x => hq β γ (vl e x) (vl h x) := by
  have hm : AEStronglyMeasurable (fun x => hq β γ (vl e x) (vl h x)) volume :=
    (continuous_hq β γ).comp_aestronglyMeasurable (f := fun x => (vl e x, vl h x))
      ((Lp.aestronglyMeasurable (vl e)).prodMk (Lp.aestronglyMeasurable (vl h)))
  refine ((integrable_sq_L2' (vl h)).const_mul (3 * |β| * ‖e‖ ^ 2 + 5 * |γ| * ‖e‖ ^ 4)).mono'
    hm ?_
  filter_upwards [ae_norm_vl_le e] with x hx
  exact abs_hq_le β γ _ hx

/-- The integrated second variation. -/
noncomputable def Hq (β γ k : ℝ) (e h : Hsp 2) : ℝ :=
  ‖Asp k h‖ ^ 2 + ∫ x, hq β γ (vl e x) (vl h x)

theorem Nsp_line (β γ : ℝ) (e h : Hsp 2) : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    |Nsp β γ (e + (t : ℂ) • h) - Nsp β γ e - t * (2 * (inner ℂ (vl (Fnl β γ e)) (vl h)).re) -
      t ^ 2 * ∫ x, hq β γ (vl e x) (vl h x)| ≤ C * t ^ 3 := by
  set R := ‖e‖ + ‖h‖ with hR
  have he : ‖e‖ ≤ R := by linarith [norm_nonneg h]
  have hh : ‖h‖ ≤ R := by linarith [norm_nonneg e]
  have hR0 : 0 ≤ R := by positivity
  refine ⟨(3 * |β| * R ^ 2 + 20 * |γ| * R ^ 4) * ∫ x, ‖vl h x‖ ^ 2,
    mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _), fun t ht0 ht1 => ?_⟩
  have i0 := integrable_nfun β γ (e + (t : ℂ) • h)
  have i1 := integrable_nfun β γ e
  have i2 : Integrable fun x => t * (2 * (conj (vl (Fnl β γ e) x) * vl h x).re) :=
    (((integrable_conj_mul_L2 (vl (Fnl β γ e)) (vl h)).re).const_mul 2).const_mul t
  have i3 := (integrable_hq β γ e h).const_mul (t ^ 2)
  have h1 : Nsp β γ (e + (t : ℂ) • h) - Nsp β γ e -
      t * (2 * (inner ℂ (vl (Fnl β γ e)) (vl h)).re) - t ^ 2 * ∫ x, hq β γ (vl e x) (vl h x) =
      ∫ x, (nfun β γ (vl (e + (t : ℂ) • h) x) - nfun β γ (vl e x) -
        t * (2 * (conj (vl (Fnl β γ e) x) * vl h x).re) - t ^ 2 * hq β γ (vl e x) (vl h x)) := by
    rw [re_inner_eq, Nsp, Nsp, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      integral_three i0 i1 i2]
    have h3 : Integrable fun x => nfun β γ (vl (e + (t : ℂ) • h) x) - nfun β γ (vl e x) -
        t * (2 * (conj (vl (Fnl β γ e) x) * vl h x).re) := (i0.sub i1).sub i2
    exact (integral_sub h3 i3).symm
  rw [h1, mul_right_comm, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ((integrable_sq_L2' (vl h)).const_mul _) ?_)
  filter_upwards [ae_norm_vl_le e, ae_norm_vl_le h, vl_Fnl_ae β γ e,
    Lp.coeFn_add (vl e) ((t : ℂ) • vl h), Lp.coeFn_smul (t : ℂ) (vl h)] with x a1 a2 a3 a4 a5
  have h6 : vl (e + (t : ℂ) • h) x = vl e x + t * vl h x := by
    have : vl (e + (t : ℂ) • h) = vl e + (t : ℂ) • vl h := rfl
    rw [this, a4, Pi.add_apply, a5, Pi.smul_apply, smul_eq_mul]
  rw [a3, h6]
  refine (nfun_line β γ (a1.trans he) (a2.trans hh) ht0 ht1).trans_eq ?_
  ring

/-- The constrained infimum is nonincreasing. -/
theorem Imin_mono (hβ : 0 < β) (hγ : 0 < γ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Imin β γ k b ≤ Imin β γ k a := by
  rcases hab.lt_or_eq with h | rfl
  · have h1 := GC06PairExtraction.ordinary_subadditive (k := k) hβ hγ a (b - a) ha (sub_pos.2 h)
    have h2 := (NegativeEnergy.negative_constrained_energy (k := k) hβ hγ (sub_pos.2 h)).2
    rw [add_sub_cancel] at h1
    linarith
  · exact le_rfl

/-- One-sided second variation at a minimizer with zero multiplier. -/
theorem Hq_nonneg (hβ : 0 < β) (hγ : 0 < γ) {U : H2 2} (hM : 0 < M U)
    (hU : energy β γ k U = Imin β γ k (M U)) (hω : multiplier β γ k U = 0) {h : Hsp 2}
    (hneg : (inner ℂ (vl (toSp U)) (vl h)).re < 0) : 0 ≤ Hq β γ k (toSp U) h := by
  set e := toSp U with he
  obtain ⟨C, hC, hb⟩ := Nsp_line β γ e h
  by_contra hcon
  push_neg at hcon
  set H := Hq β γ k e h with hH
  set d := (inner ℂ (vl e) (vl h)).re with hd
  -- a small parameter
  have hM0 : ‖vl e‖ ^ 2 = M U := rfl
  set D := ‖vl h‖ ^ 2 with hD
  have hD0 : 0 ≤ D := sq_nonneg _
  obtain ⟨t, ht0, ht1, ht2, ht3, ht4⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * D < -2 * d ∧ C * t < -H ∧
      t * (-2 * d) < M U := by
    have h1 : Tendsto (fun t : ℝ => t * D) (𝓝[>] 0) (𝓝 (0 * D)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const D
    have h2 : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 (C * 0)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul C
    have h3 : Tendsto (fun t : ℝ => t * (-2 * d)) (𝓝[>] 0) (𝓝 (0 * (-2 * d))) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _
    rw [zero_mul] at h1 h3
    rw [mul_zero] at h2
    have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using ht
    obtain ⟨t, ht, h5, h6, h7⟩ := (h4.and ((h1.eventually_lt_const (by linarith :
      (0 : ℝ) < -2 * d)).and ((h2.eventually_lt_const (by linarith : (0 : ℝ) < -H)).and
        (h3.eventually_lt_const hM)))).exists
    exact ⟨t, ht.1, ht.2, h5, h6, h7⟩
  set w := e + (t : ℂ) • h with hw
  have hmass : M (ofSp w) = M U + t * (2 * d) + t ^ 2 * D := by
    rw [M_ofSp, hw, vl_add, vl_smul, norm_line_sq, hM0]
  have hm1 : M (ofSp w) ≤ M U := by rw [hmass]; nlinarith
  have hm0 : 0 < M (ofSp w) := by rw [hmass]; nlinarith [mul_nonneg (sq_nonneg t) hD0]
  have h1 := Imin_le_energy (β := β) (k := k) hγ (rfl : M (ofSp w) = M (ofSp w))
  have h2 := Imin_mono (k := k) hβ hγ hm0 hm1
  rw [energy_ofSp, Esp] at h1
  have h3 : Imin β γ k (M U) = ‖Asp k e‖ ^ 2 + Nsp β γ e := by rw [← hU, energy_eq_Esp, Esp]
  have h4 : ‖Asp k w‖ ^ 2 = ‖Asp k e‖ ^ 2 + t * (2 * (inner ℂ (Asp k e) (Asp k h)).re) +
      t ^ 2 * ‖Asp k h‖ ^ 2 := by rw [hw, Asp_add, Asp_smul, norm_line_sq]
  have hEL := congrArg Complex.re (euler_lagrange hγ U hM hU h)
  rw [hω, Complex.ofReal_zero, zero_mul, Complex.add_re, Complex.zero_re, ← he] at hEL
  have h5 := (abs_le.1 (hb t ht0.le ht1)).2
  have h6 : 0 ≤ t ^ 2 * H + C * t ^ 3 := by
    rw [hH, Hq]
    have : t * (2 * (inner ℂ (Asp k e) (Asp k h)).re) +
        t * (2 * (inner ℂ (vl (Fnl β γ e)) (vl h)).re) = 0 := by
      rw [← mul_add, ← mul_add, hEL]; ring
    nlinarith
  have h7 : t ^ 2 * H + C * t ^ 3 = t ^ 2 * (H + C * t) := by ring
  rw [h7] at h6
  have h8 : t ^ 2 * (H + C * t) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

theorem Hq_smul_real (e h : Hsp 2) (c : ℝ) : Hq β γ k e ((c : ℂ) • h) = c ^ 2 * Hq β γ k e h := by
  rw [Hq, Hq, Asp_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_add,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul (c : ℂ) (vl h)] with x hx
  rw [vl_smul, hx, Pi.smul_apply, smul_eq_mul, hq, hq, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs,
    show conj (vl e x) * (↑c * vl h x) = (c : ℂ) * (conj (vl e x) * vl h x) by ring,
    Complex.re_ofReal_mul]
  ring

theorem Hq_nonneg_of_ne (hβ : 0 < β) (hγ : 0 < γ) {U : H2 2} (hM : 0 < M U)
    (hU : energy β γ k U = Imin β γ k (M U)) (hω : multiplier β γ k U = 0) {h : Hsp 2}
    (hne : (inner ℂ (vl (toSp U)) (vl h)).re ≠ 0) : 0 ≤ Hq β γ k (toSp U) h := by
  rcases hne.lt_or_gt with h1 | h1
  · exact Hq_nonneg hβ hγ hM hU hω h1
  · have h2 := Hq_nonneg (h := ((-1 : ℝ) : ℂ) • h) hβ hγ hM hU hω (by
      rw [vl_smul, inner_smul_right, Complex.re_ofReal_mul]; linarith)
    rw [Hq_smul_real] at h2; linarith

/-- The phase-averaged form. -/
noncomputable def Ha (β γ k : ℝ) (e h : Hsp 2) : ℝ :=
  ‖Asp k h‖ ^ 2 + ∫ x, wt β γ (vl e x) * ‖vl h x‖ ^ 2

theorem Hq_add_phase (e h : Hsp 2) :
    Hq β γ k e h + Hq β γ k e (I • h) = 2 * Ha β γ k e h := by
  have h1 : ∫ x, hq β γ (vl e x) (vl (I • h) x) = ∫ x, hq β γ (vl e x) (I * vl h x) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul I (vl h)] with x hx
    rw [vl_smul, hx, Pi.smul_apply, smul_eq_mul]
  have h2 : Integrable fun x => hq β γ (vl e x) (I * vl h x) := by
    refine (integrable_hq β γ e (I • h)).congr ?_
    filter_upwards [Lp.coeFn_smul I (vl h)] with x hx
    rw [vl_smul, hx, Pi.smul_apply, smul_eq_mul]
  have h3 : (∫ x, hq β γ (vl e x) (vl h x)) + ∫ x, hq β γ (vl e x) (I * vl h x) =
      2 * ∫ x, wt β γ (vl e x) * ‖vl h x‖ ^ 2 := by
    rw [← integral_add (integrable_hq β γ e h) h2, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => hq_phase β γ _ _)
  rw [Hq, Hq, Ha, h1, Asp_smul, norm_smul, Complex.norm_I, one_mul]
  linear_combination h3

theorem abs_wt_le (β γ : ℝ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    |wt β γ z| ≤ 2 * |β| * R ^ 2 + 3 * |γ| * R ^ 4 := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) hz 4
  rw [wt]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ 4)]
  gcongr

theorem continuous_wt (β γ : ℝ) : Continuous (wt β γ) := by unfold wt; fun_prop

theorem integrable_wt_mul (e : Hsp 2) {f : R2 → ℝ} (hf : Integrable f) :
    Integrable fun x => wt β γ (vl e x) * f x := by
  refine hf.bdd_mul' (c := 2 * |β| * ‖e‖ ^ 2 + 3 * |γ| * ‖e‖ ^ 4)
    ((continuous_wt β γ).comp_aestronglyMeasurable (Lp.aestronglyMeasurable (vl e))) ?_
  filter_upwards [ae_norm_vl_le e] with x hx using abs_wt_le β γ hx

theorem Ha_line (e h g : Hsp 2) (t : ℝ) : Ha β γ k e (h + (t : ℂ) • g) =
    Ha β γ k e h + t * (2 * (inner ℂ (Asp k h) (Asp k g)).re +
      ∫ x, wt β γ (vl e x) * (2 * (conj (vl h x) * vl g x).re)) + t ^ 2 * Ha β γ k e g := by
  have i1 := integrable_wt_mul (β := β) (γ := γ) e (integrable_sq_L2' (vl h))
  have i2 : Integrable fun x => t * (wt β γ (vl e x) * (2 * (conj (vl h x) * vl g x).re)) :=
    (integrable_wt_mul (β := β) (γ := γ) e
      (((integrable_conj_mul_L2 (vl h) (vl g)).re).const_mul 2)).const_mul t
  have i3 := (integrable_wt_mul (β := β) (γ := γ) e (integrable_sq_L2' (vl g))).const_mul (t ^ 2)
  have h1 : ∫ x, wt β γ (vl e x) * ‖vl (h + (t : ℂ) • g) x‖ ^ 2 =
      (∫ x, wt β γ (vl e x) * ‖vl h x‖ ^ 2) +
      t * (∫ x, wt β γ (vl e x) * (2 * (conj (vl h x) * vl g x).re)) +
      t ^ 2 * ∫ x, wt β γ (vl e x) * ‖vl g x‖ ^ 2 := by
    have i4 : Integrable fun x => wt β γ (vl e x) * ‖vl h x‖ ^ 2 +
        t * (wt β γ (vl e x) * (2 * (conj (vl h x) * vl g x).re)) := i1.add i2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2, ← integral_add i4 i3]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (vl h) ((t : ℂ) • vl g), Lp.coeFn_smul (t : ℂ) (vl g)] with x a4 a5
    have h6 : vl (h + (t : ℂ) • g) x = vl h x + t * vl g x := by
      have : vl (h + (t : ℂ) • g) = vl h + (t : ℂ) • vl g := rfl
      rw [this, a4, Pi.add_apply, a5, Pi.smul_apply, smul_eq_mul]
    rw [h6, norm_add_sq_re, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      show conj (vl h x) * (↑t * vl g x) = (t : ℂ) * (conj (vl h x) * vl g x) by ring,
      Complex.re_ofReal_mul]
    ring
  rw [Ha, Ha, Ha, h1, Asp_add, Asp_smul, norm_line_sq]
  ring

theorem Ha_nonneg_of_ne (hβ : 0 < β) (hγ : 0 < γ) {U : H2 2} (hM : 0 < M U)
    (hU : energy β γ k U = Imin β γ k (M U)) (hω : multiplier β γ k U = 0) {h : Hsp 2}
    (hne : inner ℂ (vl (toSp U)) (vl h) ≠ 0) : 0 ≤ Ha β γ k (toSp U) h := by
  set c := inner ℂ (vl (toSp U)) (vl h) with hc
  set c' := (1 + I) * conj c with hc'
  have hcc : 0 < ‖c‖ ^ 2 := by positivity
  have h1 : inner ℂ (vl (toSp U)) (vl (c' • h)) = (1 + I) * ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [vl_smul, inner_smul_right, ← hc, hc', mul_assoc, Complex.conj_mul']; push_cast; ring
  have h2 := Hq_nonneg_of_ne (h := c' • h) hβ hγ hM hU hω (by
    rw [h1, mul_comm, Complex.re_ofReal_mul]; simpa using hne)
  have h3 := Hq_nonneg_of_ne (h := I • c' • h) hβ hγ hM hU hω (by
    rw [vl_smul, inner_smul_right, h1, show I * ((1 + I) * ((‖c‖ ^ 2 : ℝ) : ℂ)) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * (I + I * I) by ring, Complex.re_ofReal_mul]; simpa using hne)
  have h4 := Hq_add_phase (β := β) (γ := γ) (k := k) (toSp U) (c' • h)
  have h5 : Ha β γ k (toSp U) (c' • h) = ‖c'‖ ^ 2 * Ha β γ k (toSp U) h := by
    rw [Ha, Ha, Asp_smul, norm_smul, mul_pow, mul_add, ← integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c' (vl h)] with x hx
    rw [vl_smul, hx, Pi.smul_apply, norm_smul, mul_pow]; ring
  have h6 : 0 < ‖c'‖ ^ 2 := by
    have : c' ≠ 0 := mul_ne_zero (by
      intro h0
      have := congrArg Complex.re h0
      simp at this) ((map_ne_zero _).2 hne)
    positivity
  have h7 : 0 ≤ ‖c'‖ ^ 2 * Ha β γ k (toSp U) h := by linarith
  exact nonneg_of_mul_nonneg_right h7 h6

/-- **Phase-averaged second variation.** -/
theorem Ha_nonneg (hβ : 0 < β) (hγ : 0 < γ) {U : H2 2} (hM : 0 < M U)
    (hU : energy β γ k U = Imin β γ k (M U)) (hω : multiplier β γ k U = 0) (h : Hsp 2) :
    0 ≤ Ha β γ k (toSp U) h := by
  by_cases hne : inner ℂ (vl (toSp U)) (vl h) = 0
  · have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ Ha β γ k (toSp U) (h + (t : ℂ) • toSp U) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      refine Ha_nonneg_of_ne hβ hγ hM hU hω ?_
      rw [vl_add, vl_smul, inner_add_right, hne, zero_add, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have h1 : ‖vl (toSp U)‖ ≠ 0 := by
        intro h0
        have : M U = ‖vl (toSp U)‖ ^ 2 := rfl
        rw [this, h0] at hM; norm_num at hM
      have h2 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht : t ≠ 0)
      exact mul_ne_zero h2 (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 h1))
    simp_rw [Ha_line] at hpos
    set a := 2 * (inner ℂ (Asp k h) (Asp k (toSp U))).re +
      ∫ x, wt β γ (vl (toSp U) x) * (2 * (conj (vl h x) * vl (toSp U) x).re)
    set b := Ha β γ k (toSp U) (toSp U)
    have hlim : Tendsto (fun t : ℝ => Ha β γ k (toSp U) h + t * a + t ^ 2 * b) (𝓝[>] 0)
        (𝓝 (Ha β γ k (toSp U) h + 0 * a + 0 ^ 2 * b)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        have : Continuous fun t : ℝ => Ha β γ k (toSp U) h + t * a + t ^ 2 * b := by fun_prop
        exact this.tendsto 0)
    have := ge_of_tendsto hlim hpos
    simpa using this
  · exact Ha_nonneg_of_ne hβ hγ hM hU hω hne

end ReyesMath.GC16EulerLagrange
