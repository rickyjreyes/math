import MathProofs.GC41Lattice

/-!
# Coded semilinear equations on `𝕋^d`, their solutions in `H^s`, and orbital stability

`PDE` is the type of codes: finite lists of terms `a ∂^e` and `b u^p ū^q` with rational coefficients.  The file
proves small-data stability of the zero state for `u_t = Lu - |u|²u` when the symbol of `L` is real and at most
`-1/2`, and instability when the symbol takes the value `1/2`.
-/

open Filter Topology Complex Set MeasureTheory
open scoped ComplexConjugate ENNReal BoundedContinuousFunction
noncomputable section
namespace ReyesMath.GC41

variable {d : ℕ}

/-! ### The class of equations -/

/-- `((a, b), c)` stands for the rational number `(a - b) / (c + 1)`. -/
abbrev RatCode := (ℕ × ℕ) × ℕ

def RatCode.val (q : RatCode) : ℚ := ((q.1.1 : ℚ) - q.1.2) / (q.2 + 1)

/-- A code: the terms `a ∂^e` of the linear part and the terms `b u^p ū^q` of the nonlinear part. -/
abbrev PDE := List (RatCode × List ℕ) × List (RatCode × (ℕ × ℕ))

/-- The symbol of the linear part: `∂_j` acts on the `n`-th Fourier coefficient as `i n_j`. -/
def symb (e : PDE) (n : Fin d → ℤ) : ℂ :=
  (e.1.map fun t => ((RatCode.val t.1 : ℚ) : ℂ) * ∏ j : Fin d, (I * (n j : ℂ)) ^ t.2.getD j 0).sum

/-- Fourier coefficients of the constant `1`. -/
def delta (n : Fin d → ℤ) : ℂ := if n = 0 then 1 else 0

/-- Fourier coefficients of `u^p`. -/
def cpow (a : (Fin d → ℤ) → ℂ) : ℕ → (Fin d → ℤ) → ℂ
  | 0 => delta
  | p + 1 => conv a (cpow a p)

/-- Fourier coefficients of the nonlinear part. -/
def nonl (e : PDE) (a : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) : ℂ :=
  (e.2.map fun t => ((RatCode.val t.1 : ℚ) : ℂ) * conv (cpow a t.2.1) (cpow (cj a) t.2.2) n).sum

/-- Membership in `H^s(𝕋^d)`, on Fourier coefficients. -/
def InHs (s : ℝ) (a : (Fin d → ℤ) → ℂ) : Prop := Summable fun n => (1 + nsq n) ^ s * ‖a n‖ ^ 2

/-- The `H^s` norm. -/
def nrm (s : ℝ) (a : (Fin d → ℤ) → ℂ) : ℝ := √(∑' n, (1 + nsq n) ^ s * ‖a n‖ ^ 2)

/-- Global solutions in `C([0,∞); H^s)`: the equation holds for every Fourier coefficient. -/
structure IsSol (e : PDE) (s : ℝ) (u : ℝ → (Fin d → ℤ) → ℂ) : Prop where
  mem : ∀ t, 0 ≤ t → InHs s (u t)
  cont : ∀ t, 0 ≤ t → Tendsto (fun τ => nrm s (u τ - u t)) (𝓝[Ici 0] t) (𝓝 0)
  eqn : ∀ t, 0 ≤ t → ∀ n, HasDerivWithinAt (fun τ => u τ n) (symb e n * u t n + nonl e (u t) n) (Ici 0) t

/-- Translation by `y`. -/
def shift (y : Fin d → ℝ) (a : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) : ℂ :=
  exp (-(I * ∑ j, (n j : ℂ) * (y j : ℂ))) * a n

/-- Distance in `H^s` to the translation orbit of `φ`. -/
def orbDist (s : ℝ) (φ a : (Fin d → ℤ) → ℂ) : ℝ := ⨅ y : Fin d → ℝ, nrm s (a - shift y φ)

/-- **Orbital stability in `H^s`**: data near the orbit of `φ` have global solutions, and all of them stay near the
orbit. -/
def OrbStable (e : PDE) (s : ℝ) (φ : (Fin d → ℤ) → ℂ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ a, InHs s a → orbDist s φ a < δ →
    (∃ u, IsSol e s u ∧ u 0 = a) ∧ ∀ u, IsSol e s u → u 0 = a → ∀ t, 0 ≤ t → orbDist s φ (u t) < ε

theorem orbDist_zero (s : ℝ) (a : (Fin d → ℤ) → ℂ) : orbDist s 0 a = nrm s a := by
  have : ∀ y : Fin d → ℝ, a - shift y 0 = a := fun y => by funext n; simp [shift]
  simp only [orbDist, this]; exact ciInf_const

/-! ### Passing between coefficients and `E d` -/

theorem wt_norm_sq (s : ℝ) (a : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) :
    ‖(wt s n : ℂ) * a n‖ ^ 2 = (1 + nsq n) ^ s * ‖a n‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (wt_pos s n).le, wt_sq]

def toE {s : ℝ} {a : (Fin d → ℤ) → ℂ} (h : InHs s a) : E d :=
  ⟨fun n => (wt s n : ℂ) * a n, memℓp_iff.2 (by simp_rw [wt_norm_sq]; exact h)⟩

theorem toE_apply {s : ℝ} {a : (Fin d → ℤ) → ℂ} (h : InHs s a) (n : Fin d → ℤ) :
    toE h n = (wt s n : ℂ) * a n := rfl

theorem co_toE {s : ℝ} {a : (Fin d → ℤ) → ℂ} (h : InHs s a) : co s (toE h) = a := by
  funext n
  have hw : (wt s n : ℂ) ≠ 0 := by exact_mod_cast (wt_pos s n).ne'
  rw [co, toE_apply]; field_simp

theorem norm_toE {s : ℝ} {a : (Fin d → ℤ) → ℂ} (h : InHs s a) : ‖toE h‖ = nrm s a := by
  rw [nrm, ← Real.sqrt_sq (norm_nonneg (toE h)), norm_sq_E]
  congr 1; exact tsum_congr fun n => wt_norm_sq s a n

theorem apply_eq_co (s : ℝ) (x : E d) (n : Fin d → ℤ) : x n = (wt s n : ℂ) * co s x n := by
  have hw : (wt s n : ℂ) ≠ 0 := by exact_mod_cast (wt_pos s n).ne'
  rw [co]; field_simp

theorem inHs_co (s : ℝ) (x : E d) : InHs s (co s x) := by
  refine (summable_E x).congr fun n => ?_
  rw [apply_eq_co s x n, wt_norm_sq]

theorem nrm_co (s : ℝ) (x : E d) : nrm s (co s x) = ‖x‖ := by
  rw [← norm_toE (inHs_co s x)]; congr 1; ext n; rw [toE_apply, ← apply_eq_co]

theorem nrm_co_sub (s : ℝ) (x y : E d) : nrm s (co s x - co s y) = ‖x - y‖ := by
  rw [← nrm_co s]; congr 1; funext n; rw [co_sub]; rfl

theorem nrm_nonneg (s : ℝ) (a : (Fin d → ℤ) → ℂ) : 0 ≤ nrm s a := Real.sqrt_nonneg _

theorem nrm_zero (s : ℝ) : nrm s (0 : (Fin d → ℤ) → ℂ) = 0 := by simp [nrm]

/-! ### The cubic term -/

theorem conv_delta (a : (Fin d → ℤ) → ℂ) : conv a delta = a := by
  funext n
  rw [conv, tsum_eq_single n fun m hm => ?_]
  · simp [delta]
  · rw [delta, if_neg (fun h => hm (sub_eq_zero.1 h).symm), mul_zero]

/-- Codes whose nonlinear part is `-|u|²u`. -/
def cubicTerm : List (RatCode × (ℕ × ℕ)) := [(((0, 1), 0), (2, 1))]

theorem nonl_cubic (l : List (RatCode × List ℕ)) (a : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) :
    nonl (l, cubicTerm) a n = -conv (conv a a) (cj a) n := by
  simp [nonl, cubicTerm, cpow, conv_delta, RatCode.val]

theorem co_cub {s : ℝ} (hs : (d : ℝ) / 2 < s) (x : E d) (n : Fin d → ℤ) :
    co s (cub hs x) n = conv (conv (co s x) (co s x)) (cj (co s x)) n := by
  rw [cub, co_mulE]
  have h1 : co s (mulE hs x x) = conv (co s x) (co s x) := funext fun n => co_mulE hs x x n
  have h2 : co s (cjE x) = cj (co s x) := funext fun n => co_cjE s x n
  rw [h1, h2]

theorem zero_isSol (l : List (RatCode × List ℕ)) (s : ℝ) :
    IsSol (d := d) (l, cubicTerm) s fun _ => 0 := by
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ n => ?_⟩
  · simp only [InHs, Pi.zero_apply, norm_zero]
    simpa using (summable_zero : Summable fun _ : Fin d → ℤ => (0 : ℝ))
  · simp only [sub_self, nrm_zero]; exact tendsto_const_nhds
  · rw [nonl_cubic]
    simpa [conv] using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℂ)

/-! ### Instability -/

/-- A single mode. -/
def mode (n₀ : Fin d → ℤ) (z : ℂ) (n : Fin d → ℤ) : ℂ := if n = n₀ then z else 0

theorem conv_mode (n₀ n₁ : Fin d → ℤ) (z w : ℂ) : conv (mode n₀ z) (mode n₁ w) = mode (n₀ + n₁) (z * w) := by
  funext n
  rw [conv, tsum_eq_single n₀ fun m hm => by rw [mode, if_neg hm, zero_mul]]
  simp only [mode, if_true]
  by_cases h : n = n₀ + n₁
  · rw [if_pos h, if_pos (by rw [h]; abel)]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h']; abel)), mul_zero]

theorem cj_mode (n₀ : Fin d → ℤ) (z : ℂ) : cj (mode n₀ z) = mode (-n₀) (conj z) := by
  funext n
  simp only [cj, mode]
  by_cases h : n = -n₀
  · rw [if_pos h, if_pos (by rw [h, neg_neg])]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h', neg_neg])), map_zero]

theorem mode_sum (s : ℝ) (n₀ : Fin d → ℤ) (z : ℂ) :
    HasSum (fun n => (1 + nsq n) ^ s * ‖mode n₀ z n‖ ^ 2) ((1 + nsq n₀) ^ s * ‖z‖ ^ 2) := by
  have h := hasSum_single (f := fun n => (1 + nsq n) ^ s * ‖mode n₀ z n‖ ^ 2) n₀ fun n hn => by
    have e : mode n₀ z n = 0 := if_neg hn
    beta_reduce; rw [e, norm_zero]; ring
  simpa [mode] using h

theorem nrm_mode (s : ℝ) (n₀ : Fin d → ℤ) (z : ℂ) : nrm s (mode n₀ z) = wt s n₀ * ‖z‖ := by
  rw [nrm, (mode_sum s n₀ z).tsum_eq, ← wt_sq, ← mul_pow, Real.sqrt_sq (mul_nonneg (wt_pos _ _).le (norm_nonneg _))]

theorem mode_sub (n₀ : Fin d → ℤ) (z w : ℂ) : mode n₀ z - mode n₀ w = mode n₀ (z - w) := by
  funext n; simp only [mode, Pi.sub_apply]; split_ifs <;> simp

/-- Amplitude of the explicit solution: `b' = -b + 2` for `b = a^{-2}`. -/
def bb (b₀ t : ℝ) : ℝ := 2 + (b₀ - 2) * Real.exp (-t)

theorem bb_pos {b₀ : ℝ} (h : 2 ≤ b₀) (t : ℝ) : 0 < bb b₀ t := by
  have : 0 ≤ (b₀ - 2) * Real.exp (-t) := mul_nonneg (by linarith) (Real.exp_pos _).le
  rw [bb]; linarith

def aa (b₀ t : ℝ) : ℝ := (√(bb b₀ t))⁻¹

theorem aa_deriv {b₀ : ℝ} (h : 2 ≤ b₀) (t : ℝ) :
    HasDerivAt (aa b₀) (1 / 2 * aa b₀ t - aa b₀ t ^ 3) t := by
  have hb := bb_pos h t
  have h1 : HasDerivAt (bb b₀) (2 - bb b₀ t) t := by
    have h2 := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_mul (b₀ - 2)
    refine (h2.const_add 2).congr_deriv ?_
    rw [bb]; ring
  have hs := Real.sqrt_pos.2 hb
  refine ((h1.sqrt hb.ne').inv hs.ne').congr_deriv ?_
  rw [aa]
  have e : √(bb b₀ t) ^ 2 = bb b₀ t := Real.sq_sqrt hb.le
  generalize √(bb b₀ t) = q at *
  rw [← e]; field_simp; ring

theorem unstable {l : List (RatCode × List ℕ)} {s : ℝ} (hs : 0 ≤ s) {n₀ : Fin d → ℤ}
    (h : symb (l, cubicTerm) n₀ = 1 / 2) : ¬ OrbStable (d := d) (l, cubicTerm) s 0 := by
  intro hst
  obtain ⟨δ, hδ, H⟩ := hst (1 / 2) (by norm_num)
  have hw := wt_pos s n₀
  -- initial amplitude
  obtain ⟨b₀, hb₀, hb₁⟩ : ∃ b₀ : ℝ, 2 ≤ b₀ ∧ (2 * wt s n₀ / δ) ^ 2 ≤ b₀ := ⟨_, le_max_left _ _, le_max_right _ _⟩
  let u : ℝ → (Fin d → ℤ) → ℂ := fun t => mode n₀ (aa b₀ t : ℂ)
  have hnz : ∀ t, nrm s (u t) = wt s n₀ * aa b₀ t := fun t => by
    rw [nrm_mode, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ aa b₀ t from inv_nonneg.2 (Real.sqrt_nonneg _))]
  have hsol : IsSol (l, cubicTerm) s u := by
    refine ⟨fun t _ => (mode_sum s n₀ _).summable, fun t _ => ?_, fun t _ n => ?_⟩
    · have h1 : ∀ τ, nrm s (u τ - u t) = wt s n₀ * |aa b₀ τ - aa b₀ t| := fun τ => by
        show nrm s (mode n₀ _ - mode n₀ _) = _
        rw [mode_sub, nrm_mode, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      simp_rw [h1]
      have h2 : ContinuousAt (fun τ => wt s n₀ * |aa b₀ τ - aa b₀ t|) t :=
        continuousAt_const.mul (((aa_deriv hb₀ t).continuousAt.sub continuousAt_const).abs)
      have h3 := h2.tendsto
      simp only [sub_self, abs_zero, mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · rw [nonl_cubic]
      have h1 : conv (conv (u t) (u t)) (cj (u t)) = mode n₀ ((aa b₀ t : ℂ) ^ 3) := by
        show conv (conv (mode n₀ _) (mode n₀ _)) (cj (mode n₀ _)) = _
        rw [conv_mode, cj_mode, conv_mode, Complex.conj_ofReal]
        congr 1
        · abel
        · ring
      rw [h1]
      by_cases hn : n = n₀
      · subst hn
        have h2 := (aa_deriv hb₀ t).ofReal_comp.hasDerivWithinAt (s := Ici 0)
        have e1 : (fun τ => u τ n) = fun τ => ((aa b₀ τ : ℝ) : ℂ) := by funext τ; simp [u, mode]
        rw [e1, h]
        refine h2.congr_deriv ?_
        simp only [u, mode, if_true]; push_cast; ring
      · have e1 : (fun τ => u τ n) = fun _ => 0 := by funext τ; simp [u, mode, hn]
        rw [e1]
        simpa [u, mode, hn] using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℂ)
  have h0 : orbDist s 0 (u 0) < δ := by
    rw [orbDist_zero, hnz]
    have h1 : aa b₀ 0 = (√b₀)⁻¹ := by rw [aa, bb]; norm_num
    have h2 : 2 * wt s n₀ / δ ≤ √b₀ := Real.le_sqrt_of_sq_le hb₁
    have h3 : 0 < √b₀ := Real.sqrt_pos.2 (by linarith)
    rw [h1, ← div_eq_mul_inv, div_lt_iff₀ h3]
    rw [div_le_iff₀ hδ] at h2
    nlinarith
  have h1 := (H (u 0) (hsol.mem 0 le_rfl) h0).2 u hsol rfl
  -- the amplitude tends to `1/√2`
  have h2 : Tendsto (bb b₀) atTop (𝓝 2) := by
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (b₀ - 2)).const_add 2
    rw [mul_zero, add_zero] at h3; exact h3
  obtain ⟨t, ht1, ht0⟩ := ((h2.eventually_lt_const (show (2 : ℝ) < 4 by norm_num)).and (eventually_ge_atTop 0)).exists
  have h3 := h1 t ht0
  rw [orbDist_zero, hnz] at h3
  have h4 : 1 / 2 < aa b₀ t := by
    have h5 : √(bb b₀ t) < 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (bb_pos hb₀ t).le ht1
    rw [aa, one_div]
    exact inv_strictAnti₀ (Real.sqrt_pos.2 (bb_pos hb₀ t)) h5
  nlinarith [one_le_wt hs n₀]

/-! ### The linear semigroup when the symbol is at most `-1/2` -/

/-- Multiplication by a bounded sequence. -/
def multE (w : (Fin d → ℤ) → ℝ) (c : ℝ) (hw : ∀ n, |w n| ≤ c) : E d →L[ℂ] E d :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => (w n : ℂ) * x n, memℓp_iff.2 (by
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) ((summable_E x).mul_left (c ^ 2))
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        have := hw n; gcongr)⟩
      map_add' := fun x y => by ext n; exact mul_add _ _ _
      map_smul' := fun a x => by ext n; exact mul_left_comm _ _ _ } c fun x => by
    have hc : 0 ≤ c := (abs_nonneg _).trans (hw 0)
    refine le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg _))
    rw [norm_sq_E, mul_pow, norm_sq_E, ← tsum_mul_left]
    have hle : ∀ n, ‖(w n : ℂ) * x n‖ ^ 2 ≤ c ^ 2 * ‖x n‖ ^ 2 := fun n => by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      have := hw n; gcongr
    exact (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle ((summable_E x).mul_left _)).tsum_le_tsum hle
      ((summable_E x).mul_left _)

theorem norm_multE_le {w : (Fin d → ℤ) → ℝ} {c : ℝ} (hw : ∀ n, |w n| ≤ c) : ‖multE w c hw‖ ≤ c :=
  LinearMap.mkContinuous_norm_le _ ((abs_nonneg _).trans (hw 0)) _

variable {lam : (Fin d → ℤ) → ℝ} (hl : ∀ n, lam n ≤ -(1 / 2))
include hl

theorem sg_bound (t : ℝ) (n : Fin d → ℤ) : |Real.exp (max t 0 * lam n)| ≤ Real.exp (-(max t 0 / 2)) := by
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ?_
  nlinarith [hl n, le_max_right t 0]

/-- The semigroup `e^{tL}`, `t ≥ 0`. -/
def Sg (t : ℝ) : E d →L[ℂ] E d := multE _ _ (sg_bound hl t)

theorem Sg_apply (t : ℝ) (x : E d) (n : Fin d → ℤ) :
    Sg hl t x n = (Real.exp (max t 0 * lam n) : ℂ) * x n := rfl

theorem norm_Sg_le (t : ℝ) : ‖Sg hl t‖ ≤ Real.exp (-(max t 0 / 2)) :=
  norm_multE_le (sg_bound hl t)

theorem norm_Sg_le_one (t : ℝ) : ‖Sg hl t‖ ≤ 1 :=
  (norm_Sg_le hl t).trans (Real.exp_le_one_iff.2 (by have := le_max_right t 0; linarith))

theorem continuous_Sg (x : E d) : Continuous fun t => Sg hl t x := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun t => ‖Sg hl t x - Sg hl t₀ x‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    have h2 : ∀ t, ‖Sg hl t x - Sg hl t₀ x‖ ^ 2 =
        ∑' n, ‖((Real.exp (max t 0 * lam n) - Real.exp (max t₀ 0 * lam n) : ℝ) : ℂ) * x n‖ ^ 2 := fun t => by
      rw [norm_sq_E]
      refine tsum_congr fun n => ?_
      rw [lp.coeFn_sub, Pi.sub_apply, Sg_apply, Sg_apply]; push_cast; rw [sub_mul]
    simp_rw [h2]
    have h3 := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 t₀)
      (f := fun t n => ‖((Real.exp (max t 0 * lam n) - Real.exp (max t₀ 0 * lam n) : ℝ) : ℂ) * x n‖ ^ 2)
      (g := fun _ => 0) (bound := fun n => ‖x n‖ ^ 2) (summable_E x) (fun n => ?_) (Eventually.of_forall fun t n => ?_)
    · simpa using h3
    · have hc : Continuous fun t : ℝ =>
          ‖((Real.exp (max t 0 * lam n) - Real.exp (max t₀ 0 * lam n) : ℝ) : ℂ) * x n‖ ^ 2 := by fun_prop
      have := hc.tendsto t₀
      simpa using this
    · have b : ∀ t : ℝ, Real.exp (max t 0 * lam n) ≤ 1 := fun t =>
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (by linarith [hl n]))
      have h4 : |Real.exp (max t 0 * lam n) - Real.exp (max t₀ 0 * lam n)| ≤ 1 := by
        rw [abs_le]
        have := b t; have := b t₀
        have := Real.exp_pos (max t 0 * lam n); have := Real.exp_pos (max t₀ 0 * lam n)
        constructor <;> linarith
      rw [norm_pow, norm_norm, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      have := pow_le_one₀ (abs_nonneg _) h4 (n := 2)
      nlinarith [sq_nonneg ‖x n‖]
  have h5 := h1.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h5

theorem continuous_Sg₂ : Continuous fun p : ℝ × E d => Sg hl p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : ∀ p : ℝ × E d, ‖Sg hl p.1 p.2 - Sg hl p₀.1 p₀.2‖ ≤
      ‖p.2 - p₀.2‖ + ‖Sg hl p.1 p₀.2 - Sg hl p₀.1 p₀.2‖ := fun p => by
    have e : Sg hl p.1 p.2 - Sg hl p₀.1 p₀.2 = Sg hl p.1 (p.2 - p₀.2) + (Sg hl p.1 p₀.2 - Sg hl p₀.1 p₀.2) := by
      rw [map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    exact ((Sg hl p.1).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_Sg_le_one hl _))
  refine squeeze_zero (fun _ => norm_nonneg _) h1 ?_
  have h2 : Continuous fun p : ℝ × E d => ‖p.2 - p₀.2‖ + ‖Sg hl p.1 p₀.2 - Sg hl p₀.1 p₀.2‖ :=
    (continuous_snd.sub continuous_const).norm.add
      ((((continuous_Sg hl p₀.2).comp continuous_fst)).sub continuous_const).norm
  have h3 := h2.tendsto p₀
  simpa using h3

end ReyesMath.GC41
