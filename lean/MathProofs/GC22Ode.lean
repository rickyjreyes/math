import Mathlib

/-!
# GC22, part 1: bounds for solutions of `p(d/dt) y = 0` uniform in the polynomial

A scalar equation `p(d/dt) y = 0` is written through the sequence `y j = (d/dt)^j y`, and
`ev (y · t) p = ∑ p_j y_j(t)`.

* `bound_list`: solutions of `∏ (d/dt - r) y = f`, with constants depending only on a bound for the
  moduli and the real parts of the `r`.
* `upper`: if the roots of the monic `p` of degree `n + 1` have real part `≤ ω` and
  `|p_j| ≤ L (1 + |p_n|)` for `j < n`, then `|y_j(t)| ≤ C L^N (1+t)^n e^{ωt} max |y_j(0)|`, with `C`, `N`
  depending on `n` only.
* `lower_roots`, `lower_coeff`: the converse at a fixed time.
-/

open Filter Topology Set Polynomial
noncomputable section
namespace ReyesMath.GC22

/-- `∑ p_j y_j`. -/
def ev (y : ℕ → ℂ) : ℂ[X] →ₗ[ℂ] ℂ := Polynomial.lsum fun j => LinearMap.toSpanSingleton ℂ ℂ (y j)

theorem ev_apply (y : ℕ → ℂ) (p : ℂ[X]) : ev y p = p.sum fun j c => c * y j := rfl

theorem ev_eq (y : ℕ → ℂ) {p : ℂ[X]} {n : ℕ} (h : p.natDegree ≤ n) :
    ev y p = ∑ j ∈ Finset.range (n + 1), p.coeff j * y j := by
  rw [ev_apply, Polynomial.sum_over_range' p (fun _ => by simp) _ (Nat.lt_succ_of_le h)]

theorem ev_X_mul (y : ℕ → ℂ) (p : ℂ[X]) : ev y (X * p) = ev (fun j => y (j + 1)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial j c =>
    rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial, ev_apply, ev_apply,
      Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp),
      one_mul, add_comm]

theorem ev_linear (y z : ℕ → ℂ) (r : ℂ) (p : ℂ[X]) :
    ev (fun j => y j - r * z j) p = ev y p - r * ev z p := by
  rw [ev_eq _ le_rfl, ev_eq _ le_rfl, ev_eq _ le_rfl, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem ev_sub_C_mul (y : ℕ → ℂ) (r : ℂ) (p : ℂ[X]) :
    ev y ((X - C r) * p) = ev (fun j => y (j + 1) - r * y j) p := by
  rw [ev_linear, sub_mul, map_sub, ev_X_mul, Polynomial.C_mul', map_smul, smul_eq_mul]

/-- `y' = r y + w` with `|w(t)| ≤ W (1+t)^k e^{ωt}` and `Re r ≤ ω`. -/
theorem grow {y w : ℝ → ℂ} {r : ℂ} {ω W Y : ℝ} {k : ℕ} (hr : r.re ≤ ω) (hW : 0 ≤ W)
    (hy : ∀ t, HasDerivAt y (r * y t + w t) t) (hw : ∀ t ≥ 0, ‖w t‖ ≤ W * (1 + t) ^ k * Real.exp (ω * t))
    (h0 : ‖y 0‖ ≤ Y) {t : ℝ} (ht : 0 ≤ t) :
    ‖y t‖ ≤ (Y + W * (1 + t) ^ (k + 1)) * Real.exp (ω * t) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun s : ℝ => Complex.exp (-(s * r)) * y s := ⟨_, rfl⟩
  have hgd : ∀ s : ℝ, HasDerivAt g (Complex.exp (-(s * r)) * w s) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => -((s : ℂ) * r)) (-(1 * r)) s := by
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt (x := s)
      exact (h2.mul_const r).neg
    rw [hg]
    refine (h1.cexp.mul (hy s)).congr_deriv ?_
    ring
  have hen : ∀ s : ℝ, ‖Complex.exp (-(s * r))‖ = Real.exp (-(s * r.re)) := fun s => by
    rw [Complex.norm_exp]; congr 1; simp
  have hb : ∀ s ∈ Icc 0 t, ‖Complex.exp (-(s * r)) * w s‖ ≤
      W * (1 + t) ^ k * Real.exp ((ω - r.re) * t) := by
    intro s hs
    rw [norm_mul, hen]
    calc _ ≤ Real.exp (-(s * r.re)) * (W * (1 + s) ^ k * Real.exp (ω * s)) := by
          gcongr; exact hw s hs.1
      _ = W * (1 + s) ^ k * Real.exp ((ω - r.re) * s) := by
          rw [show (ω - r.re) * s = -(s * r.re) + ω * s by ring, Real.exp_add]; ring
      _ ≤ _ := by
          have h1 := hs.1
          have h2 := hs.2
          have h3 : 0 ≤ ω - r.re := by linarith
          gcongr
  have h1 : ‖g t - g 0‖ ≤ W * (1 + t) ^ k * Real.exp ((ω - r.re) * t) * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun s _ => (hgd s).hasDerivWithinAt) hb
      (convex_Icc 0 t) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
  rw [sub_zero, Real.norm_of_nonneg ht] at h1
  have h2 : g 0 = y 0 := by rw [hg]; simp
  have h3 : y t = Complex.exp (t * r) * g t := by
    rw [hg]
    show _ = Complex.exp (t * r) * (Complex.exp (-(t * r)) * y t)
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have h4 : ‖g t‖ ≤ Y + W * (1 + t) ^ k * Real.exp ((ω - r.re) * t) * t := by
    calc ‖g t‖ = ‖g 0 + (g t - g 0)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (by rw [h2]; exact h0) h1)
  have h5 : ‖Complex.exp (t * r)‖ = Real.exp (r.re * t) := by
    rw [Complex.norm_exp]; congr 1; simp; ring
  have hY : 0 ≤ Y := (norm_nonneg _).trans h0
  rw [h3, norm_mul, h5]
  calc _ ≤ Real.exp (r.re * t) * (Y + W * (1 + t) ^ k * Real.exp ((ω - r.re) * t) * t) := by gcongr
    _ = Real.exp (r.re * t) * Y + W * (1 + t) ^ k * t * Real.exp (ω * t) := by
        rw [show ω * t = r.re * t + (ω - r.re) * t by ring, Real.exp_add]; ring
    _ ≤ Real.exp (ω * t) * Y + W * (1 + t) ^ k * (1 + t) * Real.exp (ω * t) := by
        gcongr; linarith
    _ = _ := by ring

/-- The constant of `bound_list`. -/
def K (R : ℝ) (n : ℕ) : ℝ := (2 * (1 + R)) ^ ((n + 1) ^ 2)

theorem one_le_K {R : ℝ} (hR : 0 ≤ R) (n : ℕ) : 1 ≤ K R n := one_le_pow₀ (by linarith)

theorem K_succ {R : ℝ} (hR : 0 ≤ R) (n : ℕ) : 2 * (1 + R) ^ (n + 2) * K R n ≤ K R (n + 1) := by
  have h1 : (1 : ℝ) ≤ 2 * (1 + R) := by linarith
  calc 2 * (1 + R) ^ (n + 2) * K R n ≤ (2 * (1 + R)) ^ (n + 2) * K R n := by
        have := one_le_K hR n
        gcongr
        rw [mul_pow]
        have : (2 : ℝ) ^ 1 ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (0 : ℝ) ≤ (1 + R) ^ (n + 2) := by positivity
        nlinarith
    _ = (2 * (1 + R)) ^ (n + 2 + (n + 1) ^ 2) := by rw [K, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ h1 (by nlinarith)

theorem bound_list {R ω : ℝ} (hR : 0 ≤ R) : ∀ (rs : List ℂ), (∀ r ∈ rs, r.re ≤ ω ∧ ‖r‖ ≤ R) →
    ∀ (y : ℕ → ℝ → ℂ) (k : ℕ) (F Y : ℝ), 0 ≤ F → 0 ≤ Y →
      (∀ j < rs.length, ∀ t, HasDerivAt (y j) (y (j + 1) t) t) →
      (∀ t ≥ 0, ‖ev (fun j => y j t) (rs.map fun r => X - C r).prod‖ ≤
        F * (1 + t) ^ k * Real.exp (ω * t)) →
      (∀ j ≤ rs.length, ‖y j 0‖ ≤ Y) →
      ∀ j ≤ rs.length, ∀ t ≥ 0, ‖y j t‖ ≤
        K R rs.length * (F + Y) * (1 + t) ^ (k + rs.length) * Real.exp (ω * t) := by
  intro rs
  induction rs with
  | nil =>
    intro _ y k F Y hF hY _ hf _ j hj t ht
    have hj0 : j = 0 := Nat.le_zero.1 hj
    subst hj0
    have h1 := hf t ht
    rw [List.map_nil, List.prod_nil, ← Polynomial.C_1, ev_apply, Polynomial.sum_C_index
      (by simp), one_mul] at h1
    refine h1.trans ?_
    have h2 := one_le_K hR 0
    have h3 : F ≤ K R 0 * (F + Y) := by nlinarith
    simp only [List.length_nil, add_zero]
    gcongr
  | cons r rs ih =>
    intro hrs y k F Y hF hY hd hf h0
    have hr := hrs r List.mem_cons_self
    obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ → ℂ, w = fun j t => y (j + 1) t - r * y j t := ⟨_, rfl⟩
    have hlen : (r :: rs).length = rs.length + 1 := rfl
    obtain ⟨n, hn⟩ : ∃ n, n = rs.length := ⟨_, rfl⟩
    rw [← hn] at ih
    rw [hlen, ← hn] at hd h0 ⊢
    have hw0 : ∀ j ≤ n, ‖w j 0‖ ≤ (1 + R) * Y := fun j hj => by
      rw [hw]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have h1 := h0 (j + 1) (by omega)
      have h2 := h0 j (by omega)
      have h3 := mul_le_mul hr.2 h2 (norm_nonneg _) hR
      linarith
    have hW := ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) w k F ((1 + R) * Y) hF
      (by positivity)
      (fun j hj t => by
        rw [hw]
        exact (hd (j + 1) (by omega) t).sub ((hd j (by omega) t).const_mul r))
      (fun t ht => by
        have h1 := hf t ht
        rw [List.map_cons, List.prod_cons, ev_sub_C_mul] at h1
        rw [hw]; exact h1)
      hw0
    obtain ⟨W, hWd⟩ : ∃ W, W = K R n * (F + (1 + R) * Y) := ⟨_, rfl⟩
    have hKn := one_le_K hR n
    have hW0 : 0 ≤ W := by rw [hWd]; positivity
    rw [← hWd] at hW
    have hy0 : ∀ t ≥ 0, ‖y 0 t‖ ≤ (Y + W * (1 + t) ^ (k + n + 1)) * Real.exp (ω * t) := fun t ht => by
      refine grow (y := y 0) (w := w 0) (r := r) hr.1 hW0 (fun s => ?_) (fun s hs => hW 0 (Nat.zero_le _) s hs)
        (h0 0 (Nat.zero_le _)) ht
      refine (hd 0 (Nat.succ_pos _) s).congr_deriv ?_
      rw [hw]; simp
    have hyj : ∀ j ≤ n + 1, ∀ t ≥ 0, ‖y j t‖ ≤
        (1 + R) ^ j * ((Y + W) * (1 + t) ^ (k + n + 1) * Real.exp (ω * t)) := by
      intro j
      induction j with
      | zero =>
        intro _ t ht
        rw [pow_zero, one_mul]
        refine (hy0 t ht).trans ?_
        have h1 : (1 : ℝ) ≤ (1 + t) ^ (k + n + 1) := one_le_pow₀ (by linarith)
        gcongr
        nlinarith
      | succ j ihj =>
        intro hj t ht
        have h1 := ihj (by omega) t ht
        have h2 := hW j (by omega) t ht
        have h3 : y (j + 1) t = w j t + r * y j t := by rw [hw]; ring
        obtain ⟨E, hE⟩ : ∃ E, E = (Y + W) * (1 + t) ^ (k + n + 1) * Real.exp (ω * t) := ⟨_, rfl⟩
        have h4 : W * (1 + t) ^ (k + n) * Real.exp (ω * t) ≤ E := by
          rw [hE]
          have h5 : (1 + t) ^ (k + n) ≤ (1 + t) ^ (k + n + 1) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          gcongr
          linarith
        have hE0 : 0 ≤ E := by rw [hE]; positivity
        rw [← hE] at h1 ⊢
        have h6 : (1 : ℝ) ≤ (1 + R) ^ j := one_le_pow₀ (by linarith)
        rw [h3]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        have h7 := mul_le_mul hr.2 h1 (norm_nonneg _) hR
        have h8 : E ≤ (1 + R) ^ j * E := le_mul_of_one_le_left hE0 h6
        calc ‖w j t‖ + ‖r‖ * ‖y j t‖ ≤ (1 + R) ^ j * E + R * ((1 + R) ^ j * E) := by linarith
          _ = (1 + R) ^ (j + 1) * E := by ring
    intro j hj t ht
    refine (hyj j hj t ht).trans ?_
    have h1 : (1 + R) ^ j ≤ (1 + R) ^ (n + 1) := pow_le_pow_right₀ (by linarith) hj
    have h2 : (1 + R) ^ (n + 1) * (Y + W) ≤ K R (n + 1) * (F + Y) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (K_succ hR n) (by positivity))
      have h3 : Y + W ≤ 2 * (1 + R) * (K R n * (F + Y)) := by
        rw [hWd]
        have h4 : Y ≤ K R n * (F + Y) := by nlinarith
        have h5 : K R n * (F + (1 + R) * Y) ≤ (1 + R) * (K R n * (F + Y)) := by
          have : 0 ≤ K R n * (R * F) := by positivity
          nlinarith
        have h6 : 0 ≤ R * (K R n * (F + Y)) := by positivity
        nlinarith
      calc _ ≤ (1 + R) ^ (n + 1) * (2 * (1 + R) * (K R n * (F + Y))) := by gcongr
        _ = _ := by ring
    calc _ ≤ (1 + R) ^ (n + 1) * ((Y + W) * (1 + t) ^ (k + n + 1) * Real.exp (ω * t)) := by
          gcongr
      _ = ((1 + R) ^ (n + 1) * (Y + W)) * ((1 + t) ^ (k + n + 1) * Real.exp (ω * t)) := by ring
      _ ≤ (K R (n + 1) * (F + Y)) * ((1 + t) ^ (k + n + 1) * Real.exp (ω * t)) := by gcongr
      _ = _ := by rw [show k + (n + 1) = k + n + 1 by ring]; ring

/-! ### The upper bound -/

/-- Coefficients of the quotient by the factor of a root of largest modulus. -/
theorem quotient_coeff {q : ℂ[X]} {r : ℂ} {n : ℕ} {L : ℝ} (hr : 1 ≤ ‖r‖) (hL : 0 ≤ L)
    (hc : ∀ j < n, ‖((X - C r) * q).coeff j‖ ≤ L * (1 + (n + 1) * ‖r‖)) :
    ∀ j < n, ‖q.coeff j‖ ≤ (j + 1) * ((n + 2) * L) := by
  have hr0 : 0 < ‖r‖ := by linarith
  have hkey : ∀ j < n, ∀ c : ℂ, r * q.coeff j = c - ((X - C r) * q).coeff j →
      ‖q.coeff j‖ ≤ ‖c‖ + (n + 2) * L := by
    intro j hj c h
    have h1 : ‖r‖ * ‖q.coeff j‖ ≤ ‖c‖ + L * (1 + (n + 1) * ‖r‖) := by
      rw [← norm_mul, h]
      exact (norm_sub_le _ _).trans (by gcongr; exact hc j hj)
    have h2 : ‖r‖ * ‖q.coeff j‖ ≤ ‖r‖ * (‖c‖ + (n + 2) * L) := by
      refine h1.trans ?_
      have h3 : ‖c‖ ≤ ‖r‖ * ‖c‖ := le_mul_of_one_le_left (norm_nonneg _) hr
      have h4 : L ≤ ‖r‖ * L := le_mul_of_one_le_left hL hr
      nlinarith
    exact le_of_mul_le_mul_left h2 hr0
  intro j
  induction j with
  | zero =>
    intro hj
    have := hkey 0 hj 0 (by rw [Polynomial.mul_coeff_zero]; simp)
    rw [norm_zero, zero_add] at this
    simpa using this
  | succ j ih =>
    intro hj
    have h1 := hkey (j + 1) hj (q.coeff j) (by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]; ring)
    have h2 := ih (by omega)
    push_cast
    linarith

/-- The constants of `upper`. -/
def Cst (n : ℕ) : ℝ := 2 ^ n + 1 + (n + 1) * (n + 2)

theorem Cst_pos (n : ℕ) : 1 ≤ Cst n := by
  rw [Cst]; have : (0 : ℝ) < 2 ^ n := by positivity
  have : (0 : ℝ) ≤ (n + 1) * (n + 2) := by positivity
  linarith

theorem upper {n : ℕ} {p : ℂ[X]} (hp : p.Monic) (hd : p.natDegree = n + 1) {ω L : ℝ} (hL : 1 ≤ L)
    (hω : ∀ r, p.IsRoot r → r.re ≤ ω) (hc : ∀ j < n, ‖p.coeff j‖ ≤ L * (1 + ‖p.coeff n‖))
    {y : ℕ → ℝ → ℂ} (hy : ∀ j ≤ n, ∀ t, HasDerivAt (y j) (y (j + 1) t) t)
    (hev : ∀ t, ev (fun j => y j t) p = 0) {Y : ℝ} (h0 : ∀ j ≤ n, ‖y j 0‖ ≤ Y) :
    ∀ j ≤ n, ∀ t ≥ 0, ‖y j t‖ ≤ K (1 + Cst n * L) n * ((n + 1) * (Cst n * L) + 1) * Y * (1 + t) ^ n *
      Real.exp (ω * t) := by
  have hY : 0 ≤ Y := (norm_nonneg _).trans (h0 0 (Nat.zero_le _))
  have hsp : p.Splits (RingHom.id ℂ) := IsAlgClosed.splits p
  have hcard : p.roots.card = n + 1 := by
    rw [← hd]; exact (Polynomial.splits_iff_card_roots.1 hsp)
  have hne : p.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]; intro h; rw [h] at hcard; simp at hcard
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image p.roots.toFinset (fun z => ‖z‖) hne
  rw [Multiset.mem_toFinset] at hr
  have hmax' : ∀ z ∈ p.roots, ‖z‖ ≤ ‖r‖ := fun z hz => hmax z (Multiset.mem_toFinset.2 hz)
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hr
  obtain ⟨rs, hrs⟩ : ∃ rs : List ℂ, (rs : Multiset ℂ) = s := ⟨s.toList, s.coe_toList⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ[X], q = (rs.map fun r => X - C r).prod := ⟨_, rfl⟩
  have hpq : p = (X - C r) * q := by
    conv_lhs => rw [Polynomial.eq_prod_roots_of_monic_of_splits_id hp hsp, hs, ← hrs]
    rw [Multiset.map_cons, Multiset.prod_cons, hq, Multiset.map_coe, Multiset.prod_coe]
  have hlen : rs.length = n := by
    have h1 : (r ::ₘ s).card = n + 1 := by rw [← hs]; exact hcard
    rw [Multiset.card_cons, ← hrs, Multiset.coe_card] at h1
    omega
  have hqm : q.Monic := by
    have := Polynomial.monic_multiset_prod_of_monic (rs : Multiset ℂ) (fun r => X - C r)
      fun r _ => Polynomial.monic_X_sub_C r
    rw [Multiset.map_coe, Multiset.prod_coe] at this
    rw [hq]; exact this
  have hqd : q.natDegree = n := by
    have h1 := hd
    rw [hpq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hqm.ne_zero,
      Polynomial.natDegree_X_sub_C] at h1
    omega
  have hroot : ∀ z ∈ rs, p.IsRoot z := fun z hz => by
    have h1 : z ∈ p.roots := by rw [hs, ← hrs]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.2 hz)
    exact (Polynomial.mem_roots'.1 h1).2
  have hqroot : ∀ z ∈ rs, q.IsRoot z := fun z hz => by
    rw [Polynomial.IsRoot, hq, Polynomial.eval_list_prod]
    exact List.prod_eq_zero (List.mem_map.2 ⟨X - C z, List.mem_map.2 ⟨z, hz, rfl⟩, by simp⟩)
  obtain ⟨B, hB⟩ : ∃ B, B = Cst n * L := ⟨_, rfl⟩
  have hC := Cst_pos n
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith
  -- coefficients of `q`
  have hqc : ∀ j, ‖q.coeff j‖ ≤ B := by
    have hn2 : (2 : ℝ) ^ n ≤ B := by
      rw [hB, Cst]
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      have h3 : (0 : ℝ) ≤ (n + 1) * (n + 2) := by positivity
      nlinarith
    rcases lt_or_ge ‖r‖ 1 with h1 | h1
    · intro j
      have h2 := Polynomial.coeff_le_of_roots_le (f := RingHom.id ℂ) (B := 1) j hqm
        (IsAlgClosed.splits q) (fun z hz => by
          rw [Polynomial.map_id] at hz
          have h3 : z ∈ p.roots := by
            rw [Polynomial.mem_roots hp.ne_zero, Polynomial.IsRoot, hpq, Polynomial.eval_mul,
              (Polynomial.mem_roots'.1 hz).2, mul_zero]
          exact (hmax' z h3).trans h1.le)
      rw [Polynomial.map_id, one_pow, one_mul, hqd] at h2
      refine h2.trans (le_trans ?_ hn2)
      have h4 : n.choose j ≤ 2 ^ n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; rcases j with _ | j <;> simp
        · exact (Nat.choose_le_two_pow n j h0).le
      exact_mod_cast h4
    · have h2 : ‖p.coeff n‖ ≤ (n + 1) * ‖r‖ := by
        have h3 : p.coeff n = -p.roots.sum := by
          rw [← Polynomial.sum_roots_eq_nextCoeff_of_monic_of_split hp hsp,
            Polynomial.nextCoeff_of_natDegree_pos (by omega), hd, Nat.add_sub_cancel]
        rw [h3, norm_neg]
        refine (norm_multiset_sum_le _).trans ?_
        have h4 := Multiset.sum_le_card_nsmul (p.roots.map norm) ‖r‖ fun z hz => by
          obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
          exact hmax' w hw
        rw [Multiset.card_map, hcard, nsmul_eq_mul] at h4
        push_cast at h4
        exact h4
      have h5 := quotient_coeff (q := q) (r := r) (n := n) (L := L) h1 (by linarith) (fun j hj => by
        rw [← hpq]
        exact (hc j hj).trans (by gcongr))
      intro j
      rcases lt_trichotomy j n with hj | hj | hj
      · refine (h5 j hj).trans ?_
        rw [hB, Cst]
        have h6 : ((j : ℝ) + 1) ≤ n + 1 := by exact_mod_cast (by omega : j + 1 ≤ n + 1)
        calc ((j : ℝ) + 1) * ((n + 2) * L) ≤ (n + 1) * ((n + 2) * L) := by gcongr
          _ = (n + 1) * (n + 2) * L := by ring
          _ ≤ _ := by
            have : (0 : ℝ) < 2 ^ n := by positivity
            nlinarith
      · rw [hj, ← hqd, hqm.coeff_natDegree, norm_one]; exact hB1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; linarith
  have hqr : ∀ z ∈ rs, ‖z‖ ≤ 1 + B := by
    intro z hz
    have h1 := (hqroot z hz).norm_lt_cauchyBound hqm.ne_zero
    have h2 : (q.cauchyBound : ℝ) ≤ B + 1 := by
      rw [Polynomial.cauchyBound, hqm.leadingCoeff, nnnorm_one, div_one]
      push_cast
      have h3 : Finset.sup (Finset.range q.natDegree) (fun j => ‖q.coeff j‖₊) ≤ ⟨B, by linarith⟩ :=
        Finset.sup_le fun j _ => hqc j
      have h4 : ((Finset.sup (Finset.range q.natDegree) (fun j => ‖q.coeff j‖₊) : NNReal) : ℝ) ≤ B := h3
      linarith
    have h3 : ‖z‖ < (q.cauchyBound : ℝ) := h1
    linarith
  -- `v = q(d/dt) y` solves `v' = r v`
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℂ, v = fun t => ev (fun j => y j t) q := ⟨_, rfl⟩
  have hvd : ∀ t, HasDerivAt v (r * v t + 0) t := by
    intro t
    have h1 : ∀ t, v t = ∑ j ∈ Finset.range (n + 1), q.coeff j * y j t := fun t => by
      rw [hv]; exact ev_eq _ hqd.le
    have h2 : HasDerivAt v (∑ j ∈ Finset.range (n + 1), q.coeff j * y (j + 1) t) t := by
      have h3 : v = fun t => ∑ j ∈ Finset.range (n + 1), q.coeff j * y j t := funext h1
      rw [h3]
      exact HasDerivAt.fun_sum fun j hj =>
        (hy j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) t).const_mul _
    refine h2.congr_deriv ?_
    have h4 := hev t
    rw [hpq, ev_sub_C_mul, ev_linear, sub_eq_zero, ev_eq _ hqd.le] at h4
    rw [h4, hv, add_zero]
  have hv0 : ‖v 0‖ ≤ (n + 1) * B * Y := by
    rw [hv]
    show ‖ev (fun j => y j 0) q‖ ≤ _
    rw [ev_eq _ hqd.le]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ j ∈ Finset.range (n + 1), ‖q.coeff j * y j 0‖ ≤ B * Y := fun j hj => by
      rw [norm_mul]
      exact mul_le_mul (hqc j) (h0 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) (norm_nonneg _)
        (by linarith)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hvb : ∀ t ≥ 0, ‖v t‖ ≤ (n + 1) * B * Y * (1 + t) ^ 0 * Real.exp (ω * t) := fun t ht => by
    have h1 := grow (k := 0) (W := 0) (hω r (Polynomial.mem_roots'.1 hr).2) le_rfl hvd
      (fun t _ => by simp) hv0 ht
    simpa using h1
  have hfin := bound_list (R := 1 + B) (ω := ω) (by linarith) rs
    (fun z hz => ⟨hω z (hroot z hz), hqr z hz⟩) y 0 ((n + 1) * B * Y) Y (by positivity) hY
    (fun j hj t => hy j (by omega) t)
    (fun t ht => by
      have := hvb t ht
      rw [hv, hq] at this
      exact this)
    (fun j hj => h0 j (by omega))
  rw [hlen, zero_add, hB] at hfin
  intro j hj t ht
  refine (hfin j hj t ht).trans (le_of_eq ?_)
  ring

/-! ### The companion flow -/

section Flow
variable {n : ℕ}

local notation "V" => Fin (n + 1) → ℂ

/-- `X^{n+1} + ∑ a_i X^i`. -/
def poly (a : Fin (n + 1) → ℂ) : ℂ[X] := X ^ (n + 1) + ∑ i : Fin (n + 1), C (a i) * X ^ (i : ℕ)

theorem degree_tail (a : Fin (n + 1) → ℂ) :
    (∑ i : Fin (n + 1), C (a i) * X ^ (i : ℕ)).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast i.2)

theorem poly_monic (a : Fin (n + 1) → ℂ) : (poly a).Monic :=
  Polynomial.monic_X_pow_add (degree_tail a)

theorem poly_natDegree (a : Fin (n + 1) → ℂ) : (poly a).natDegree = n + 1 :=
  by
  refine Polynomial.natDegree_eq_of_degree_eq_some ?_
  rw [poly, Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
  rw [Polynomial.degree_X_pow]; exact degree_tail a

theorem poly_coeff (a : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : (poly a).coeff i = a i := by
  rw [poly, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by have := i.2; omega), zero_add,
    Polynomial.finset_sum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (fun h => hj (Fin.ext h.symm)), mul_zero]
  · simp

theorem poly_eval (a : Fin (n + 1) → ℂ) (r : ℂ) :
    (poly a).eval r = r ^ (n + 1) + ∑ i : Fin (n + 1), a i * r ^ (i : ℕ) := by
  rw [poly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finset_sum]
  simp

theorem ev_poly (a : Fin (n + 1) → ℂ) (y : ℕ → ℂ) :
    ev y (poly a) = y (n + 1) + ∑ i : Fin (n + 1), a i * y i := by
  have h : ∀ (c : ℂ) (k : ℕ), ev y (C c * X ^ k) = c * y k := fun c k => by
    rw [Polynomial.C_mul_X_pow_eq_monomial, ev_apply, Polynomial.sum_monomial_index _ _ (by simp)]
  rw [poly, map_add, map_sum]
  congr 1
  · have := h 1 (n + 1)
    rw [Polynomial.C_1, one_mul, one_mul] at this; exact this
  · exact Finset.sum_congr rfl fun i _ => h _ _

/-- The companion operator of `poly a`. -/
def comp (a : Fin (n + 1) → ℂ) : V →L[ℂ] V :=
  ContinuousLinearMap.pi fun i =>
    if h : (i : ℕ) < n then ContinuousLinearMap.proj (⟨i + 1, by omega⟩ : Fin (n + 1))
    else -∑ j, a j • ContinuousLinearMap.proj j

theorem comp_apply_lt (a : Fin (n + 1) → ℂ) (v : V) (i : Fin (n + 1)) (h : (i : ℕ) < n) :
    comp a v i = v ⟨i + 1, by omega⟩ := by
  rw [comp, ContinuousLinearMap.pi_apply, dif_pos h]; rfl

theorem comp_apply_last (a : Fin (n + 1) → ℂ) (v : V) (i : Fin (n + 1)) (h : ¬ (i : ℕ) < n) :
    comp a v i = -∑ j, a j * v j := by
  rw [comp, ContinuousLinearMap.pi_apply, dif_neg h]
  simp [ContinuousLinearMap.sum_apply]

theorem continuous_comp : Continuous (comp : V → V →L[ℂ] V) := by
  refine continuous_clm_apply.2 fun v => continuous_pi fun i => ?_
  by_cases h : (i : ℕ) < n
  · simp only [comp_apply_lt _ _ _ h]; exact continuous_const
  · simp only [comp_apply_last _ _ _ h]; fun_prop

/-- The flow of `poly a (d/dt) y = 0`. -/
def flow (t : ℝ) (a v : V) : V := NormedSpace.exp ℝ (t • comp a) v

theorem continuous_flow : Continuous fun q : ℝ × V × V => flow q.1 q.2.1 q.2.2 := by
  have h1 : Continuous fun q : ℝ × V × V => q.1 • comp q.2.1 :=
    continuous_fst.smul (continuous_comp.comp (continuous_fst.comp continuous_snd))
  exact (NormedSpace.exp_continuous.comp h1).clm_apply (continuous_snd.comp continuous_snd)

theorem flow_zero (a v : V) : flow 0 a v = v := by
  have h : (0 : ℝ) • comp a = 0 := ContinuousLinearMap.ext fun v => by
    rw [ContinuousLinearMap.smul_apply, zero_smul]; rfl
  rw [flow, h, NormedSpace.exp_zero]; rfl

theorem hasDerivAt_flow (a v : V) (t : ℝ) :
    HasDerivAt (fun t => flow t a v) (comp a (flow t a v)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (comp a) t
  have h2 := ((ContinuousLinearMap.apply ℂ V v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  exact h2

/-- The sequence `(d/dt)^j y` of a solution. -/
def jet (a v : V) (j : ℕ) (t : ℝ) : ℂ :=
  if h : j < n + 1 then flow t a v ⟨j, h⟩ else if j = n + 1 then -∑ i, a i * flow t a v i else 0

theorem jet_fin (a v : V) (i : Fin (n + 1)) (t : ℝ) : jet a v i t = flow t a v i := by
  rw [jet, dif_pos i.2]

theorem jet_deriv (a v : V) : ∀ j ≤ n, ∀ t, HasDerivAt (jet a v j) (jet a v (j + 1) t) t := by
  intro j hj t
  have h1 := hasDerivAt_pi.1 (hasDerivAt_flow a v t) ⟨j, by omega⟩
  have h2 : jet a v j = fun t => flow t a v ⟨j, by omega⟩ := by
    funext t; rw [jet, dif_pos (by omega)]
  rw [h2]
  refine h1.congr_deriv ?_
  rcases Nat.lt_or_ge j n with h | h
  · rw [comp_apply_lt _ _ _ h, jet, dif_pos (by omega)]
  · rw [comp_apply_last _ _ _ (by simpa using h), jet, dif_neg (by omega), if_pos (by omega)]

theorem jet_ev (a v : V) (t : ℝ) : ev (fun j => jet a v j t) (poly a) = 0 := by
  rw [ev_poly]
  have h1 : jet a v (n + 1) t = -∑ i, a i * flow t a v i := by
    rw [jet, dif_neg (by omega), if_pos rfl]
  rw [h1]
  simp only [jet_fin]
  exact neg_add_cancel _

theorem jet_zero (a v : V) (i : Fin (n + 1)) : jet a v i 0 = v i := by rw [jet_fin, flow_zero]

/-! ### Two-sided bounds for the flow -/

/-- **Upper bound**, uniform in the polynomial. -/
theorem flow_le {a : V} {ω L : ℝ} (hL : 1 ≤ L) (hω : ∀ r, (poly a).eval r = 0 → r.re ≤ ω)
    (hc : ∀ i : Fin (n + 1), (i : ℕ) < n → ‖a i‖ ≤ L * (1 + ‖a (Fin.last n)‖)) (v : V) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖flow t a v‖ ≤ K (1 + Cst n * L) n * ((n + 1) * (Cst n * L) + 1) * ‖v‖ * (1 + t) ^ n *
      Real.exp (ω * t) := by
  have hC := Cst_pos n
  have h := upper (poly_monic a) (poly_natDegree a) hL (fun r hr => hω r hr) (fun j hj => by
    have h1 := poly_coeff a ⟨j, by omega⟩
    have h2 := poly_coeff a (Fin.last n)
    simp only [Fin.val_last] at h1 h2
    rw [h1, h2]; exact hc ⟨j, by omega⟩ hj) (jet_deriv a v) (jet_ev a v) (Y := ‖v‖) (fun j hj => by
    have h1 := jet_zero a v ⟨j, by omega⟩
    simp only at h1
    rw [h1]; exact norm_le_pi_norm v _)
  have hK := one_le_K (R := 1 + Cst n * L) (by positivity) n
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [← jet_fin]
  exact h i (Nat.lt_succ_iff.1 i.2) t ht

/-- **Roots from a bound at one time.** -/
theorem root_le {a : V} {T M : ℝ} (hM : ∀ v, ‖flow T a v‖ ≤ M * ‖v‖) {r : ℂ}
    (hr : (poly a).eval r = 0) : Real.exp (r.re * T) ≤ M := by
  obtain ⟨v, hv⟩ : ∃ v : V, v = fun i : Fin (n + 1) => r ^ (i : ℕ) := ⟨_, rfl⟩
  have hv0 : v ≠ 0 := fun h => by
    have := congrFun h 0
    rw [hv] at this; simp at this
  have hev : comp a v = r • v := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases h : (i : ℕ) < n
    · rw [comp_apply_lt _ _ _ h, hv]; exact pow_succ' r i
    · rw [comp_apply_last _ _ _ h, hv]
      rw [poly_eval] at hr
      have h1 : (i : ℕ) = n := by have := i.2; omega
      show -∑ j : Fin (n + 1), a j * r ^ (j : ℕ) = r * r ^ (i : ℕ)
      rw [h1, ← pow_succ']
      linear_combination -hr
  have hfl : flow T a v = Complex.exp (r * T) • v := by
    have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => flow t a v - Complex.exp (r * t) • v)
        (comp a (flow t a v - Complex.exp (r * t) • v)) t := fun t => by
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (r * t)) (Complex.exp (r * t) * (r * 1)) t :=
        ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul r).cexp
      refine ((hasDerivAt_flow a v t).sub (h2.smul_const v)).congr_deriv ?_
      rw [map_sub, map_smul, hev, smul_smul, mul_one]
    have h3 : (fun t : ℝ => flow t a v - Complex.exp (r * t) • v) = fun _ => 0 := by
      refine ODE_solution_unique_univ (v := fun _ => comp a) (s := fun _ => univ) (K := ‖comp a‖₊)
        (t₀ := 0) (fun _ => (comp a).lipschitz.lipschitzOnWith) (fun t => ⟨h1 t, mem_univ _⟩)
        (fun t => ⟨?_, mem_univ _⟩) ?_
      · refine (hasDerivAt_const t (0 : V)).congr_deriv ?_
        exact (map_zero (comp a)).symm
      · simp [flow_zero]
    exact sub_eq_zero.1 (congrFun h3 T)
  have h1 := hM v
  rw [hfl, norm_smul, Complex.norm_exp] at h1
  have h2 := le_of_mul_le_mul_right h1 (norm_pos_iff.2 hv0)
  simpa using h2

/-- **Coefficients from a bound on a time interval.** -/
theorem coeff_le {a : V} {T M : ℝ} (hT : 0 < T) (hM1 : 1 ≤ M)
    (hM : ∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖flow t a v‖ ≤ M * ‖v‖) (i : Fin (n + 1)) (hi : (i : ℕ) < n) :
    ‖a i‖ ≤ 4 * M * (1 / T + 2 * (n + 1) * M) * (1 + ‖a (Fin.last n)‖) := by
  -- the largest of the lower coefficients
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) < n) (fun i => ‖a i‖)
    ⟨i, by simpa using hi⟩
  have hj : (j : ℕ) < n := by simpa using hj
  refine (hmax i (by simpa using hi)).trans ?_
  obtain ⟨B, hB⟩ : ∃ B, B = ‖a j‖ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; exact norm_nonneg _
  have hmax' : ∀ i : Fin (n + 1), (i : ℕ) < n → ‖a i‖ ≤ B := fun i hi => by
    rw [hB]; exact hmax i (by simpa using hi)
  rw [← hB]
  obtain ⟨y, hy⟩ : ∃ y : ℝ → V, y = fun t => flow t a (Pi.single j 1) := ⟨_, rfl⟩
  have hyd : ∀ t, HasDerivAt y (comp a (y t)) t := fun t => by rw [hy]; exact hasDerivAt_flow a _ t
  have hv1 : ‖(Pi.single j 1 : V)‖ = 1 := by rw [Pi.norm_single, norm_one]
  have hyb : ∀ t, 0 ≤ t → t ≤ T → ∀ i, ‖y t i‖ ≤ M := fun t h0 h1 i => by
    have := hM t h0 h1 (Pi.single j 1)
    rw [hv1, mul_one] at this
    rw [hy]; exact (norm_le_pi_norm _ i).trans this
  have hy0 : y 0 = Pi.single j 1 := by rw [hy]; exact flow_zero _ _
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨h, hh⟩ : ∃ h, h = min T (1 / (2 * (n + 1) * M)) := ⟨_, rfl⟩
  have hM0 : 0 < M := by linarith
  have hh0 : 0 < h := by rw [hh]; exact lt_min hT (by positivity)
  have hhT : h ≤ T := by rw [hh]; exact min_le_left _ _
  have hh2 : h * (2 * (n + 1) * M) ≤ 1 := by
    have : h ≤ 1 / (2 * (n + 1) * M) := by rw [hh]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have hinv : 1 / h ≤ 1 / T + 2 * (n + 1) * M := by
    rcases min_choice T (1 / (2 * (n + 1) * M)) with h1 | h1
    · rw [hh, h1]; have : 0 < 2 * (n + 1) * M := by positivity
      linarith
    · rw [hh, h1, one_div_one_div]; have : 0 < 1 / T := by positivity
      linarith
  -- deviation from the initial value
  have hdev : ∀ i : Fin (n + 1), (i : ℕ) < n → ∀ t ∈ Icc 0 h, ‖y t i - y 0 i‖ ≤ M * h := by
    intro i hi t ht
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => y t i)
      (f' := fun t => comp a (y t) i) (C := M) (s := Icc 0 t)
      (fun s _ => (hasDerivAt_pi.1 (hyd s) i).hasDerivWithinAt) (fun s hs => by
        show ‖comp a (y s) i‖ ≤ M
        rw [comp_apply_lt _ _ _ hi]
        exact hyb s hs.1 (by linarith [hs.2, ht.2]) _) (convex_Icc 0 t) (left_mem_Icc.2 ht.1)
      (right_mem_Icc.2 ht.1)
    rw [sub_zero, Real.norm_of_nonneg ht.1] at h1
    exact h1.trans (by gcongr; exact ht.2)
  obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1), (m : ℕ) + 1 = n := ⟨⟨n - 1, by omega⟩, by simp; omega⟩
  have hml : (⟨(m : ℕ) + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hm
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, G = fun t => y t (Fin.last n) + a (Fin.last n) * y t m + a j * t :=
    ⟨_, rfl⟩
  have hGd : ∀ t, HasDerivAt G (-∑ i : Fin n, a i.castSucc * (y t i.castSucc - y 0 i.castSucc)) t := by
    intro t
    have h1 := hasDerivAt_pi.1 (hyd t) (Fin.last n)
    have h2 := hasDerivAt_pi.1 (hyd t) m
    have h3 : HasDerivAt (fun t : ℝ => a j * (t : ℂ)) (a j * 1) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (a j)
    rw [hG]
    refine ((h1.add (h2.const_mul (a (Fin.last n)))).add h3).congr_deriv ?_
    rw [comp_apply_last _ _ _ (by simp), comp_apply_lt _ _ _ (by omega), hml, Fin.sum_univ_castSucc]
    have h4 : ∑ i : Fin n, a i.castSucc * y 0 i.castSucc = a j := by
      have h5 : ∑ i : Fin (n + 1), a i * y 0 i = a j := by
        rw [hy0]; simp [Pi.single_apply]
      rw [Fin.sum_univ_castSucc] at h5
      have h6 : y 0 (Fin.last n) = 0 := by
        rw [hy0, Pi.single_apply, if_neg]
        intro h; rw [← h] at hj; simp at hj
      rw [h6, mul_zero, add_zero] at h5
      exact h5
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h4]; ring
  have hGb : ∀ t ∈ Icc 0 h, ‖-∑ i : Fin n, a i.castSucc * (y t i.castSucc - y 0 i.castSucc)‖ ≤
      n * (B * (M * h)) := by
    intro t ht
    rw [norm_neg]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (B * (M * h)) fun i _ => ?_).trans (by simp)
    rw [norm_mul]
    exact mul_le_mul (hmax' _ i.2) (hdev _ i.2 t ht) (norm_nonneg _) hB0
  have h7 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 h)
    (fun t _ => (hGd t).hasDerivWithinAt) hGb (convex_Icc 0 h) (left_mem_Icc.2 hh0.le)
    (right_mem_Icc.2 hh0.le)
  rw [sub_zero, Real.norm_of_nonneg hh0.le] at h7
  obtain ⟨α, hα⟩ : ∃ α, α = ‖a (Fin.last n)‖ := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; exact norm_nonneg _
  have hS : ∀ t, 0 ≤ t → t ≤ T → ‖y t (Fin.last n) + a (Fin.last n) * y t m‖ ≤ M + α * M :=
    fun t h0 h1 => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, ← hα]
      exact add_le_add (hyb t h0 h1 _) (mul_le_mul_of_nonneg_left (hyb t h0 h1 _) hα0)
  have h8 : B * h ≤ n * (B * (M * h)) * h + 2 * (M + α * M) := by
    have h9 : a j * h = (G h - G 0) - (y h (Fin.last n) + a (Fin.last n) * y h m) +
        (y 0 (Fin.last n) + a (Fin.last n) * y 0 m) := by
      rw [hG]; simp only [Complex.ofReal_zero]; ring
    calc B * h = ‖a j * h‖ := by
          rw [norm_mul, hB, Complex.norm_real, Real.norm_of_nonneg hh0.le]
      _ ≤ ‖G h - G 0‖ + ‖y h (Fin.last n) + a (Fin.last n) * y h m‖ +
          ‖y 0 (Fin.last n) + a (Fin.last n) * y 0 m‖ := by
          rw [h9]; exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
      _ ≤ _ := by
          have h10 := hS h hh0.le hhT
          have h11 := hS 0 le_rfl hT.le
          linarith
  have h12 : n * (B * (M * h)) * h ≤ B * h / 2 := by
    have h13 : n * (M * h) ≤ 1 / 2 := by nlinarith [mul_pos hM0 hh0]
    have h14 : 0 ≤ B * h := by positivity
    nlinarith
  have h15 : B * h ≤ 4 * M * (1 + α) := by nlinarith
  rw [← hα]
  calc B = B * h * (1 / h) := by field_simp
    _ ≤ 4 * M * (1 + α) * (1 / T + 2 * (n + 1) * M) := by
        have : 0 < 1 / h := by positivity
        gcongr
    _ = _ := by ring

end Flow

end ReyesMath.GC22
