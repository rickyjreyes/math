import MathProofs.GC134Split
import MathProofs.GC134Grid
import MathProofs.GC16AllMass

/-!
# GC134: confinement at the scale `√m`

* `concentration`: for every `ε > 0` there are `N`, `C`, `η > 0`, `m₀` such that for **every** minimizer of **every** mass
  `m ≥ m₀`, at most `N` discs of radius `C√m`, each carrying at least `η m`, carry together at least `(1 - ε) m`;
* `confinement`: there are `Λ`, `C`, `m₀` such that every interval `[m/Λ, m]` with `m ≥ m₀` contains a mass `m'` at which
  **every** minimizer has nine tenths of its mass in one disc of radius `C√m'`.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
noncomputable section
namespace ReyesMath.GC134
open Sobolev Sobolev.H2 StrictBinding GC47 GC18 GC37

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- The minimal excess energy `I(m) + (3/16) m`. -/
def Jx (k m : ℝ) : ℝ := Imin 1 1 k m + 3 / 16 * m

theorem Jx_eq {k : ℝ} {U : H2 2} (hU : IsMinimizer 1 1 k U) : Jx k (M U) = T k U + P U := by
  rw [Jx, ← hU.2, energy_excess]

theorem Jx_le (k : ℝ) (V : H2 2) : Jx k (M V) ≤ T k V + P V := by
  rw [Jx, ← energy_excess]; exact add_le_add_right (Imin_le_energy one_pos rfl) _

theorem exists_minimizer (k : ℝ) {m : ℝ} (hm : 0 < m) : ∃ U : H2 2, IsMinimizer 1 1 k U ∧ M U = m := by
  obtain ⟨U, h1, h2⟩ := GC16AllMass.minimizer_exists_all (β := 1) (γ := 1) one_pos one_pos k hm
  exact ⟨U, ⟨by rw [h1]; exact hm, by rw [h1]; exact h2⟩, h1⟩

theorem Jx_bounds (k : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m, 12 ≤ m → c * √m ≤ Jx k m ∧ Jx k m ≤ C * √m := by
  obtain ⟨c, C, hc, hC, h⟩ := excess_bounds k
  refine ⟨c, C, hc, hC, fun m hm => ?_⟩
  obtain ⟨U, hU, rfl⟩ := exists_minimizer k (by linarith : 0 < m)
  obtain ⟨h1, h2⟩ := h U hU hm
  rw [Jx_eq hU]
  exact ⟨by linarith [T_nonneg k U], h2⟩

/-- No comparable smaller mass has a noticeably smaller ratio `Jx(m')/√m'`. -/
def Good (k θ κ m : ℝ) : Prop := ∀ m', θ * m ≤ m' → m' ≤ m → (1 - κ) * Jx k m * √m' ≤ Jx k m' * √m

/-- Good masses are syndetic on a logarithmic scale. -/
theorem good_exists (k : ℝ) {θ κ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ m, 12 * Λ ≤ m → ∃ m', m / Λ ≤ m' ∧ m' ≤ m ∧ Good k θ κ m' := by
  obtain ⟨c, C, hc, hC, h⟩ := Jx_bounds k
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < c / C by positivity) (by linarith : 1 - κ < 1)
  have hΛ : 1 ≤ (θ ^ n)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hθ.le hθ1)
  refine ⟨(θ ^ n)⁻¹, hΛ, fun m hm => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hmθ : 12 ≤ θ ^ n * m := by
    have h1 := mul_le_mul_of_nonneg_left hm (pow_pos hθ n).le
    have e : θ ^ n * (12 * (θ ^ n)⁻¹) = 12 := by field_simp
    rwa [e] at h1
  have hm0 : 0 < m := by nlinarith
  have key : ∀ j ≤ n, ∃ m', θ ^ j * m ≤ m' ∧ m' ≤ m ∧ Jx k m' ≤ (1 - κ) ^ j * C * √m' := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨m, by simp, le_rfl, by simpa using (h m (by nlinarith)).2⟩
    | succ j ih =>
      intro hj
      obtain ⟨m', h1, h2, h3⟩ := ih (by omega)
      have h4 : θ ^ n * m ≤ θ ^ j * m := by
        have := pow_le_pow_of_le_one hθ.le hθ1 (by omega : j ≤ n)
        gcongr
      have h5 := hcon m' (by rw [div_inv_eq_mul, mul_comm]; linarith) h2
      rw [Good] at h5
      push_neg at h5
      obtain ⟨m'', h6, h7, h8⟩ := h5
      have hm' : 0 < m' := by linarith
      refine ⟨m'', ?_, h7.trans h2, ?_⟩
      · rw [pow_succ]; nlinarith
      · have hs : 0 < √m' := Real.sqrt_pos.2 hm'
        have h9 : Jx k m'' * √m' ≤ (1 - κ) ^ (j + 1) * C * √m'' * √m' := by
          refine h8.le.trans ?_
          calc (1 - κ) * Jx k m' * √m'' ≤ (1 - κ) * ((1 - κ) ^ j * C * √m') * √m'' := by
                have : 0 ≤ 1 - κ := by linarith
                gcongr
            _ = _ := by ring
        exact le_of_mul_le_mul_right h9 hs
  obtain ⟨m', h1, h2, h3⟩ := key n le_rfl
  have h4 : 12 ≤ m' := hmθ.trans h1
  have h5 := (h m' h4).1.trans h3
  have h6 := le_of_mul_le_mul_right h5 (Real.sqrt_pos.2 (by linarith))
  rw [lt_div_iff₀ hC] at hn
  linarith

theorem no_split {θ c m a b Jm Ja Jb E : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hm : 0 < m) (hJ : c * √m ≤ Jm) (hJ0 : 0 ≤ Jm)
    (ha : (1 - θ / 8) * Jm * √a ≤ Ja * √m) (hb : (1 - θ / 8) * Jm * √b ≤ Jb * √m) (hE : Ja + Jb ≤ Jm + E)
    (ha' : θ * m ≤ a) (hb' : θ * m ≤ b) (hab : (1 - θ / 2) * m ≤ a + b) : θ / 4 * (c * √m) ≤ E := by
  have hsm : 0 < √m := Real.sqrt_pos.2 hm
  have ha0 : 0 ≤ a := (by positivity : 0 ≤ θ * m).trans ha'
  have hb0 : 0 ≤ b := (by positivity : 0 ≤ θ * m).trans hb'
  have h1 : (1 + θ / 2) * √m ≤ √a + √b := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h2 : θ * m ≤ √a * √b := by
      have h3 : √(θ * m) * √(θ * m) ≤ √a * √b :=
        mul_le_mul (Real.sqrt_le_sqrt ha') (Real.sqrt_le_sqrt hb') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt (by positivity)] at h3
    have e1 : ((1 + θ / 2) * √m) ^ 2 = (1 + θ / 2) ^ 2 * m := by rw [mul_pow, Real.sq_sqrt hm.le]
    have e2 : (√a + √b) ^ 2 = a + b + 2 * (√a * √b) := by
      rw [add_sq, Real.sq_sqrt ha0, Real.sq_sqrt hb0]; ring
    rw [e1, e2]
    nlinarith [mul_pos hθ hm]
  have h2 : (1 - θ / 8) * Jm * ((1 + θ / 2) * √m) ≤ (Jm + E) * √m := by
    calc (1 - θ / 8) * Jm * ((1 + θ / 2) * √m) ≤ (1 - θ / 8) * Jm * (√a + √b) := by
          have : 0 ≤ 1 - θ / 8 := by linarith
          gcongr
      _ ≤ (Ja + Jb) * √m := by linarith
      _ ≤ _ := by gcongr
  have h3 : (1 - θ / 8) * Jm * (1 + θ / 2) ≤ Jm + E := by
    refine le_of_mul_le_mul_right ?_ hsm
    linarith
  have h4 : θ / 4 * (c * √m) ≤ θ / 4 * Jm := by gcongr
  nlinarith [mul_nonneg hθ.le hJ0, mul_nonneg (mul_nonneg hθ.le hJ0) (by linarith : 0 ≤ 1 - θ)]

/-- Among `n` disjoint parallel strips one has a small share of any integral. -/
theorem exists_strip (i : Fin 2) (σ : ℝ) {n : ℕ} (hn : 0 < n) {f : R2 → ℝ} (hf : Integrable f) (h0 : ∀ x, 0 ≤ f x) :
    ∃ j < n, ∫ x in {x : R2 | σ + 4 * j ≤ x i ∧ x i ≤ σ + 4 * j + 3}, f x ≤ (∫ x, f x) / n := by
  by_contra hcon
  push_neg at hcon
  have hm : ∀ j : ℕ, MeasurableSet {x : R2 | σ + 4 * j ≤ x i ∧ x i ≤ σ + 4 * j + 3} := fun j =>
    ((isClosed_le continuous_const (continuous_coord i)).inter (isClosed_le (continuous_coord i) continuous_const)).measurableSet
  have hd : ((Finset.range n : Finset ℕ) : Set ℕ).Pairwise fun a b => Disjoint {x : R2 | σ + 4 * a ≤ x i ∧ x i ≤ σ + 4 * a + 3}
      {x : R2 | σ + 4 * b ≤ x i ∧ x i ≤ σ + 4 * b + 3} := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun x ha hb => ?_
    obtain ⟨a1, a2⟩ := ha
    obtain ⟨b1, b2⟩ := hb
    rcases lt_or_gt_of_ne hab with h | h
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      linarith
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      linarith
  have h1 : ∑ j ∈ Finset.range n, ∫ x in {x : R2 | σ + 4 * j ≤ x i ∧ x i ≤ σ + 4 * j + 3}, f x ≤ ∫ x, f x := by
    rw [← integral_biUnion_finset _ (fun j _ => hm j) hd fun j _ => hf.integrableOn]
    exact setIntegral_le_integral hf (Eventually.of_forall h0)
  have h2 : ∑ j ∈ Finset.range n, (∫ x, f x) / n < ∑ j ∈ Finset.range n, ∫ x in {x : R2 | σ + 4 * j ≤ x i ∧ x i ≤ σ + 4 * j + 3}, f x :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hn⟩ fun j hj => hcon j (Finset.mem_range.1 hj)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)] at h2
  linarith

/-- One can cut a minimizer inside any slab of width `4n` so that the strip has local size at most `C m / n`. -/
theorem exists_cut_strip (k : ℝ) {U : H2 2} (hU : IsMinimizer 1 1 k U) (i : Fin 2) (σ : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ s, σ + 1 ≤ s ∧ s + 2 ≤ σ + 4 * n ∧ X i s U ≤ (4 + 4 * k ^ 4) * M U / n := by
  obtain ⟨j, hj, h⟩ := exists_strip i σ hn ((int_sq (LU k U)).add (int_sq U.val)) fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  refine ⟨σ + 4 * j + 1, by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
                            linarith, by linarith, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : Set R2, A = {x : R2 | σ + 4 * j ≤ x i ∧ x i ≤ σ + 4 * j + 3} := ⟨_, rfl⟩
  have e : X i (σ + 4 * j + 1) U = SI A U.lap + SI A U.val := by
    have : {x : R2 | σ + 4 * (j : ℝ) + 1 - 1 ≤ x i ∧ x i ≤ σ + 4 * (j : ℝ) + 1 + 2} = A := by
      rw [hA]; ext x; simp only [mem_setOf_eq]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [X, this]
  simp only [Pi.add_apply] at h
  rw [← hA, integral_add (int_sq _).integrableOn (int_sq _).integrableOn, integral_add (int_sq _) (int_sq _),
    ← normSq_eq_integral, ← normSq_eq_integral, ← T_eq_LU] at h
  have h1 : SI A (LU k U) + SI A U.val ≤ 2 * M U / n := by
    refine le_trans h ?_
    gcongr
    have := (quartic_le hU).2.2
    unfold M at this ⊢; linarith
  have h2 := SI_lap_le k A U
  have h3 := SI_nonneg A (LU k U)
  have h4 := SI_nonneg A U.val
  have h5 : 0 ≤ k ^ 4 * SI A (LU k U) := by positivity
  rw [e]
  calc SI A U.lap + SI A U.val ≤ (2 + 2 * k ^ 4) * (SI A (LU k U) + SI A U.val) := by nlinarith
    _ ≤ (2 + 2 * k ^ 4) * (2 * M U / n) := by gcongr
    _ = _ := by ring

theorem SI_eq_mas (U : H2 2) {A : Set R2} : SI A U.val = mas U (J ⁻¹' A) :=
  (J_mp.setIntegral_preimage_emb J_emb (fun x => ‖U.val x‖ ^ 2) A).symm

/-- The index of a cell in the direction `i`. -/
def idx (i : Fin 2) (c : ℤ × ℤ) : ℤ := if i = 0 then c.1 else c.2

theorem J_coord (x : ℝ × ℝ) (i : Fin 2) : (J x) i = if i = 0 then x.1 else x.2 := by
  rw [J_apply]; fin_cases i <;> simp

theorem cell_coord {l : ℝ} {c : ℤ × ℤ} {x : ℝ × ℝ} (hx : x ∈ cell l c) (i : Fin 2) :
    idx i c * l ≤ (J x) i ∧ (J x) i ≤ idx i c * l + l := by
  rw [J_coord, idx]
  split_ifs
  · exact ⟨hx.1.1, hx.1.2.le⟩
  · exact ⟨hx.2.1, hx.2.2.le⟩

theorem total_le (U : H2 2) (i : Fin 2) (s : ℝ) :
    M U ≤ SI {x | x i ≤ s} U.val + SI {x | s + 1 ≤ x i} U.val + X i s U := by
  have h1 : M U = SI univ U.val := by rw [M, normSq_eq_integral, SI, setIntegral_univ]
  have hc1 : MeasurableSet {x : R2 | x i ≤ s} := (isClosed_le (continuous_coord i) continuous_const).measurableSet
  have hc2 : MeasurableSet {x : R2 | s + 1 ≤ x i} := (isClosed_le continuous_const (continuous_coord i)).measurableSet
  have hc3 : MeasurableSet {x : R2 | s - 1 ≤ x i ∧ x i ≤ s + 2} :=
    ((isClosed_le continuous_const (continuous_coord i)).inter (isClosed_le (continuous_coord i) continuous_const)).measurableSet
  have h2 : SI univ U.val ≤ SI (({x : R2 | x i ≤ s} ∪ {x | s + 1 ≤ x i}) ∪ {x | s - 1 ≤ x i ∧ x i ≤ s + 2}) U.val := by
    refine SI_mono (fun x _ => ?_) _
    rcases le_total (x i) s with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (s + 1) (x i) with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨by linarith, by linarith⟩
  have h3 := SI_union_le hc3 (hc1.union hc2) U.val
  have h4 := SI_union_le hc2 hc1 U.val
  have h5 : SI {x | s - 1 ≤ x i ∧ x i ≤ s + 2} U.val ≤ X i s U := le_add_of_nonneg_left (SI_nonneg _ _)
  rw [h1]
  exact h2.trans (h3.trans (add_le_add h4 h5))

theorem strip_share {D m g n μ x : ℝ} (hD : 0 < D) (hm : 0 < m) (hg : 0 < g) (hn : g * m ≤ n) (hμ : m ^ 2 = μ) (hx : x ≤ D * μ / n) :
    x ≤ D * m / g := by
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  refine hx.trans ?_
  rw [← hμ, div_le_div_iff₀ hnpos hg]
  have : D * m * (g * m) ≤ D * m * n := by gcongr
  linarith

/-- The numerical core of `close_cells`. -/
theorem close_numeric {η c C₁ C D δ g m μ x a b Jm Ja Jb Tm : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hc : 0 < c) (hC₁ : 0 < C₁)
    (hC : 0 < C) (hD : 0 < D) (hδ : 0 < δ) (hδ2 : δ * C₁ ≤ η * c / 32) (hg : 32 * C * D / (δ * η * c) + D ≤ g)
    (hr : 32 * C / (δ * η * c) ≤ m) (hηm : 12 ≤ η * m) (hm : m = √μ) (hμ : 0 < μ) (hx : x ≤ D * m / g)
    (hsum : μ ≤ a + b + x + 2) (ha : η * μ - 1 ≤ a) (hb : η * μ - 1 ≤ b) (hJ1 : c * √μ ≤ Jm) (hJ2 : Jm ≤ C₁ * √μ)
    (hT : Tm ≤ Jm) (ga : (1 - η / 16) * Jm * √a ≤ Ja * √μ) (gb : (1 - η / 16) * Jm * √b ≤ Jb * √μ)
    (hE : Ja + Jb ≤ Jm + δ * Tm + C / δ * (x + 1)) : False := by
  have hm2 : m ^ 2 = μ := by rw [hm]; exact Real.sq_sqrt hμ.le
  have hm0 : 0 < m := by rw [hm]; exact Real.sqrt_pos.2 hμ
  have hm12 : 12 ≤ m := by nlinarith
  have hηM : 12 * m ≤ η * μ := by rw [← hm2]; nlinarith
  have h0 : 0 < 32 * C * D / (δ * η * c) := by positivity
  have hgp : 0 < g := by linarith
  have hDg : D * m / g ≤ m := by
    rw [div_le_iff₀ hgp]
    have : D ≤ g := by linarith
    nlinarith
  rw [show η / 16 = η / 2 / 8 by ring] at ga gb
  have h4 : δ * Tm ≤ η * c / 32 * m := by
    calc δ * Tm ≤ δ * (C₁ * m) := by rw [hm]; gcongr; exact hT.trans hJ2
      _ = δ * C₁ * m := by ring
      _ ≤ _ := by gcongr
  have h7 : C / δ * x ≤ η * c / 32 * m := by
    calc C / δ * x ≤ C / δ * (D * m / g) := by gcongr
      _ ≤ η * c / 32 * m := by
        rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
        have h8 : 32 * C * D / (δ * η * c) ≤ g := by linarith
        rw [div_le_iff₀ (by positivity)] at h8
        have h9 := mul_le_mul_of_nonneg_right h8 hm0.le
        linarith
  have h9 : C / δ ≤ η * c / 32 * m := by
    rw [div_le_iff₀ (by positivity)] at hr
    rw [div_le_iff₀ hδ]
    linarith
  have hfin := no_split (θ := η / 2) (c := c) (E := δ * Tm + C / δ * (x + 1)) (by positivity) (by linarith) hμ hJ1
    ((by positivity : 0 ≤ c * √μ).trans hJ1) ga gb (by linarith) (by linarith) (by linarith) (by linarith)
  rw [← hm] at hfin
  have h12 : 0 < η * c * m := by positivity
  linarith

/-- The constant in the splitting inequality. -/
def SplitConst (k L C : ℝ) : Prop := ∀ U : H2 2, (∀ᵐ x, ‖U.val x‖ ^ 2 ≤ L) → ∀ (i : Fin 2) (s δ : ℝ), 0 < δ → δ ≤ 1 →
    ∃ V W : H2 2, (T k V + P V) + (T k W + P W) ≤ (1 + δ) * T k U + P U + C / δ * (X i s U + 1) ∧ M V + M W ≤ M U ∧
      SI {x | x i ≤ s} U.val - 1 ≤ M V ∧ SI {x | s + 1 ≤ x i} U.val - 1 ≤ M W

/-- Cutting a minimizer between two heavy regions, in terms of the minimal excess energy. -/
theorem cut_pair {k L C : ℝ} (hsplit : SplitConst k L C) {U : H2 2} (hU : IsMinimizer 1 1 k U) (hL : ∀ᵐ x, ‖U.val x‖ ^ 2 ≤ L)
    {i : Fin 2} {p q h δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {n : ℕ} (hn : 0 < n) (hpq : p + 4 * n ≤ q)
    (hp : h ≤ SI {x | x i ≤ p} U.val) (hq : h ≤ SI {x | q ≤ x i} U.val) :
    ∃ x a b : ℝ, x ≤ (4 + 4 * k ^ 4) * M U / n ∧ a + b ≤ M U ∧ M U ≤ a + b + x + 2 ∧ h - 1 ≤ a ∧ h - 1 ≤ b ∧
      Jx k a + Jx k b ≤ Jx k (M U) + δ * T k U + C / δ * (x + 1) := by
  obtain ⟨s, hs1, hs2, hX⟩ := exists_cut_strip k hU i p hn
  have hps : p ≤ s := by linarith
  have hsq : s + 1 ≤ q := by linarith
  obtain ⟨V, W, hen, hMs, hV, hW⟩ := hsplit U hL i s δ hδ hδ1
  have h1 : SI {x : R2 | x i ≤ p} U.val ≤ SI {x | x i ≤ s} U.val := SI_mono (fun x (hx : x i ≤ p) => hx.trans hps) _
  have h2 : SI {x : R2 | q ≤ x i} U.val ≤ SI {x | s + 1 ≤ x i} U.val := SI_mono (fun x (hx : q ≤ x i) => hsq.trans hx) _
  have h3 := total_le U i s
  refine ⟨X i s U, M V, M W, hX, hMs, by linarith, by linarith, by linarith, ?_⟩
  rw [Jx_eq hU]
  linarith [Jx_le k V, Jx_le k W]

theorem slab_numbers {g : ℕ} {m p q : ℝ} (hg : 0 < (g : ℝ)) (hm : 12 ≤ m) (h : p + (8 * g + 8) * m ≤ q) :
    ∃ n : ℕ, 0 < n ∧ (g : ℝ) * m ≤ n ∧ p + 4 * n ≤ q := by
  have hn1 : ((⌊(2 * g + 1 : ℝ) * m⌋₊ : ℕ) : ℝ) ≤ (2 * g + 1) * m := Nat.floor_le (by positivity)
  have hn3 := Nat.lt_floor_add_one ((2 * g + 1 : ℝ) * m)
  have hn2 : g * m ≤ ((⌊(2 * g + 1 : ℝ) * m⌋₊ : ℕ) : ℝ) := by nlinarith
  exact ⟨_, by exact_mod_cast lt_of_lt_of_le (by positivity : 0 < (g : ℝ) * m) hn2, hn2, by nlinarith⟩

/-- **Two heavy regions of a minimizer of good mass are close.** -/
theorem close_cells (k : ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : ∃ (G : ℕ) (m₁ : ℝ), 12 ≤ m₁ ∧ ∀ U : H2 2, IsMinimizer 1 1 k U →
    m₁ ≤ M U → Good k (η / 2) (η / 16) (M U) → ∀ (i : Fin 2) (p q : ℝ),
      η * M U ≤ SI {x | x i ≤ p} U.val → η * M U ≤ SI {x | q ≤ x i} U.val → q < p + G * √(M U) := by
  obtain ⟨c, C₁, hc, hC₁, hJ⟩ := Jx_bounds k
  obtain ⟨L, hL, hsup⟩ := sup_bound k
  obtain ⟨C, hC, hsplit⟩ := split L
  have hs : SplitConst k L C := hsplit k
  clear hsplit
  obtain ⟨D, hD⟩ : ∃ D, D = 4 + 4 * k ^ 4 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (η * c / (32 * C₁)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδ2 : δ * C₁ ≤ η * c / 32 := by
    have : δ ≤ η * c / (32 * C₁) := by rw [hδ]; exact min_le_right _ _
    calc δ * C₁ ≤ η * c / (32 * C₁) * C₁ := by gcongr
      _ = _ := by field_simp
  obtain ⟨g, hg⟩ := exists_nat_ge (32 * C * D / (δ * η * c) + D)
  obtain ⟨r, hr⟩ : ∃ r, r = 32 * C / (δ * η * c) + 12 / η + 12 := ⟨_, rfl⟩
  have e1 : 0 < 32 * C / (δ * η * c) := by positivity
  have e2 : 0 < 12 / η := by positivity
  refine ⟨8 * g + 8, r ^ 2, by nlinarith, fun U hU hM hgood i p q hp hq => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hJm := hJ (M U)
  have hT : T k U ≤ Jx k (M U) := by rw [Jx_eq hU]; linarith [P_nonneg U]
  have hpair := fun n hn h => cut_pair hs hU (hsup U hU) hδ0 hδ1 (n := n) hn h hp hq
  have hμ : 0 < M U := hU.1
  obtain ⟨μ, hμe⟩ : ∃ μ, μ = M U := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = T k U := ⟨_, rfl⟩
  rw [← hD] at hpair
  rw [← hμe] at hJm hT hpair hμ hcon hM hgood
  rw [← ht] at hpair hT
  clear hp hq ht hμe hU hsup hs hJ
  obtain ⟨m, hm⟩ : ∃ m, m = √μ := ⟨_, rfl⟩
  have hm2 : m ^ 2 = μ := by rw [hm]; exact Real.sq_sqrt hμ.le
  have hmr : r ≤ m := by rw [hm]; exact Real.le_sqrt_of_sq_le hM
  have hm12 : 12 ≤ m := by linarith
  have hM12 : 12 ≤ μ := by nlinarith
  have hηm : 12 ≤ η * m := by
    have h1 : 12 / η ≤ m := by linarith
    rwa [div_le_iff₀ hη, mul_comm] at h1
  rw [← hm] at hcon
  push_cast at hcon
  have hgp : 0 < (g : ℝ) := lt_of_lt_of_le (by positivity) hg
  obtain ⟨n, hn, hn2, hpq⟩ := slab_numbers hgp hm12 hcon
  obtain ⟨x, a, b, hx, hab, hsum, ha, hb, hE⟩ := hpair n hn hpq
  have hX' := strip_share hD0 (by linarith) hgp hn2 hm2 hx
  have hηM : 12 * m ≤ η * μ := by rw [← hm2]; nlinarith
  have ga := hgood a (by linarith) (by linarith)
  have gb := hgood b (by linarith) (by linarith)
  exact close_numeric hη hη1 hc hC₁ hC hD0 hδ0 hδ2 hg (by linarith) hηm hm hμ hX' hsum ha hb (hJm hM12).1 (hJm hM12).2
    hT ga gb hE

theorem cell_subset_ball {l : ℝ} (hl : 0 < l) {c c₀ : ℤ × ℤ} {D : ℝ} (h : ∀ i, |((idx i c : ℤ) : ℝ) * l - (idx i c₀ : ℤ) * l| ≤ D) :
    cell l c ⊆ J ⁻¹' Metric.closedBall (J (c₀.1 * l, c₀.2 * l)) (2 * (D + l)) := by
  intro x hx
  rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm, J_sub]
  have hD : 0 ≤ D := (abs_nonneg _).trans (h 0)
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  simp only [idx, if_true, if_false, one_ne_zero, ↓reduceIte] at h0 h1
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_J]
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hx
  have e1 : (x.1 - c₀.1 * l) ^ 2 ≤ (D + l) ^ 2 := by
    rw [sq_le_sq, abs_of_pos (by positivity : 0 < D + l), abs_le]; constructor <;> linarith
  have e2 : (x.2 - c₀.2 * l) ^ 2 ≤ (D + l) ^ 2 := by
    rw [sq_le_sq, abs_of_pos (by positivity : 0 < D + l), abs_le]; constructor <;> linarith
  calc _ ≤ (D + l) ^ 2 + (D + l) ^ 2 := add_le_add e1 e2
    _ ≤ _ := by nlinarith [sq_nonneg (D + l)]

theorem mas_mono (U : H2 2) {A B : Set (ℝ × ℝ)} (h : A ⊆ B) : mas U A ≤ mas U B :=
  setIntegral_mono_set (integrable_mas U).integrableOn (Eventually.of_forall fun _ => sq_nonneg _) h.eventuallyLE

theorem mas_compl (U : H2 2) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) : mas U A + mas U Aᶜ = M U := by
  rw [← mas_univ U]; exact integral_add_compl hA (integrable_mas U)

theorem measurableSet_cells (l : ℝ) (H : Finset (ℤ × ℤ)) : MeasurableSet (⋃ i ∈ H, cell l i) :=
  H.measurableSet_biUnion fun i _ => measurableSet_cell l i

/-- **Concentration at every mass, for every minimizer.** -/
theorem concentration (k : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (N : ℕ) (C η m₀ : ℝ), 0 < C ∧ 0 < η ∧ ∀ U : H2 2, IsMinimizer 1 1 k U →
    m₀ ≤ M U → ∃ A : Finset R2, A.card ≤ N ∧
      (∀ a ∈ A, η * M U ≤ ∫ x in Metric.closedBall a (C * √(M U)), ‖U.val x‖ ^ 2) ∧
      (1 - ε) * M U ≤ ∫ x in ⋃ a ∈ A, Metric.closedBall a (C * √(M U)), ‖U.val x‖ ^ 2 := by
  obtain ⟨N, η, m₀, hη, hm₀, h⟩ := mass_cells k hε
  refine ⟨N, 10, η, m₀, by norm_num, hη, fun U hU hM => ?_⟩
  obtain ⟨H, h1, h2, h3⟩ := h U hU hM
  have hl : 0 < 5 * √(M U) := by have := Real.sqrt_pos.2 hU.1; positivity
  have hsub : ∀ c : ℤ × ℤ, cell (5 * √(M U)) c ⊆
      J ⁻¹' Metric.closedBall (J (c.1 * (5 * √(M U)), c.2 * (5 * √(M U)))) (10 * √(M U)) := fun c => by
    have := cell_subset_ball hl (c := c) (c₀ := c) (D := 0) fun i => by simp
    rwa [show 2 * (0 + 5 * √(M U)) = 10 * √(M U) by ring] at this
  classical
  refine ⟨H.image fun c => J (c.1 * (5 * √(M U)), c.2 * (5 * √(M U))), Finset.card_image_le.trans h1, ?_, ?_⟩
  · intro a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
    exact (h2 c hc).trans ((mas_mono U (hsub c)).trans (le_of_eq (SI_eq_mas U).symm))
  · have h4 := mas_compl U (measurableSet_cells (5 * √(M U)) H)
    have h5 : mas U (⋃ i ∈ H, cell (5 * √(M U)) i) ≤ SI (⋃ a ∈ H.image fun c => J (c.1 * (5 * √(M U)), c.2 * (5 * √(M U))),
        Metric.closedBall a (10 * √(M U))) U.val := by
      rw [SI_eq_mas]
      refine mas_mono U fun x hx => ?_
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hc, hsub c hxc⟩
    have h6 : SI (⋃ a ∈ H.image fun c => J (c.1 * (5 * √(M U)), c.2 * (5 * √(M U))), Metric.closedBall a (10 * √(M U))) U.val =
      ∫ x in ⋃ a ∈ H.image fun c => J (c.1 * (5 * √(M U)), c.2 * (5 * √(M U))), Metric.closedBall a (10 * √(M U)), ‖U.val x‖ ^ 2 := rfl
    rw [← h6]
    linarith

/-- **Confinement in one disc on a syndetic set of masses, for every minimizer.** -/
theorem confinement (k : ℝ) : ∃ Λ C m₀ : ℝ, 1 ≤ Λ ∧ 0 < C ∧ ∀ m, m₀ ≤ m → ∃ m', m / Λ ≤ m' ∧ m' ≤ m ∧
    ∀ U : H2 2, IsMinimizer 1 1 k U → M U = m' →
      ∃ a : R2, 9 / 10 * M U ≤ ∫ x in Metric.closedBall a (C * √(M U)), ‖U.val x‖ ^ 2 := by
  obtain ⟨N, η₀, m₀, hη₀, hm₀, hcells⟩ := mass_cells k (show (0 : ℝ) < 1 / 10 by norm_num)
  obtain ⟨η, hη⟩ : ∃ η, η = min η₀ 1 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by rw [hη]; exact min_le_right _ _
  have hηη : η ≤ η₀ := by rw [hη]; exact min_le_left _ _
  obtain ⟨G, m₁, hm₁, hclose⟩ := close_cells k hη0 hη1
  obtain ⟨Λ, hΛ, hgood⟩ := good_exists k (θ := η / 2) (κ := η / 16) (by positivity) (by linarith) (by positivity) (by linarith)
  refine ⟨Λ, 2 * (G + 10 + 5), Λ * (m₀ + m₁), hΛ, by positivity, fun m hm => ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨m', h1, h2, h3⟩ := hgood m (by nlinarith)
  refine ⟨m', h1, h2, fun U hU hUm => ?_⟩
  have hm' : m₀ + m₁ ≤ M U := by
    rw [hUm]; refine le_trans ?_ h1; rw [le_div_iff₀ hΛ0]; linarith
  rw [← hUm] at h3
  obtain ⟨H, -, hH1, hH2⟩ := hcells U hU (by linarith)
  have hsq : 0 < √(M U) := Real.sqrt_pos.2 hU.1
  have hl : 0 < 5 * √(M U) := by positivity
  have hne : H.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have := mas_compl U (measurableSet_cells (5 * √(M U)) H)
    rw [hc] at this hH2
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at this hH2
    have h0 : mas U ∅ = 0 := by simp [mas]
    rw [h0] at this
    linarith [hU.1]
  obtain ⟨c₀, hc₀⟩ := hne
  have hdist : ∀ c ∈ H, ∀ c' ∈ H, ∀ i, ((idx i c' : ℤ) : ℝ) * (5 * √(M U)) - (idx i c : ℤ) * (5 * √(M U)) ≤ (G + 10) * √(M U) := by
    intro c hc c' hc' i
    have hmass : ∀ c ∈ H, η * M U ≤ mas U (cell (5 * √(M U)) c) := fun c hc =>
      (mul_le_mul_of_nonneg_right hηη hU.1.le).trans (hH1 c hc)
    have k1 := hclose U hU (by linarith) h3 i ((idx i c : ℤ) * (5 * √(M U)) + 5 * √(M U)) ((idx i c' : ℤ) * (5 * √(M U)))
      ((hmass c hc).trans (by rw [SI_eq_mas]; exact mas_mono U fun x hx => (cell_coord hx i).2))
      ((hmass c' hc').trans (by rw [SI_eq_mas]; exact mas_mono U fun x hx => (cell_coord hx i).1))
    linarith
  refine ⟨J (c₀.1 * (5 * √(M U)), c₀.2 * (5 * √(M U))), ?_⟩
  have h4 := mas_compl U (measurableSet_cells (5 * √(M U)) H)
  have h5 : mas U (⋃ i ∈ H, cell (5 * √(M U)) i) ≤ SI (Metric.closedBall (J (c₀.1 * (5 * √(M U)), c₀.2 * (5 * √(M U))))
      (2 * (G + 10 + 5) * √(M U))) U.val := by
    rw [SI_eq_mas]
    refine mas_mono U (iUnion₂_subset fun c hc => ?_)
    have := cell_subset_ball hl (c := c) (c₀ := c₀) (D := (G + 10) * √(M U)) fun i => abs_le.2 ⟨by
      linarith [hdist c hc c₀ hc₀ i], hdist c₀ hc₀ c hc i⟩
    rwa [show 2 * ((G + 10) * √(M U) + 5 * √(M U)) = 2 * (G + 10 + 5) * √(M U) by ring] at this
  have h6 : SI (Metric.closedBall (J (c₀.1 * (5 * √(M U)), c₀.2 * (5 * √(M U)))) (2 * (G + 10 + 5) * √(M U))) U.val =
    ∫ x in Metric.closedBall (J (c₀.1 * (5 * √(M U)), c₀.2 * (5 * √(M U)))) (2 * (G + 10 + 5) * √(M U)), ‖U.val x‖ ^ 2 := rfl
  rw [← h6]
  linarith

end ReyesMath.GC134
