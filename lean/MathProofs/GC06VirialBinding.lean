import MathProofs.GC06NearZeroShell
import MathProofs.GC16ShellFourier
import MathProofs.OrbitalStability

/-!
GC06 / GC16: a larger all-split strict-binding interval obtained by combining
the virial identity with the Fourier sup bound, then chaining local amplitude
comparisons. No minimizer existence is assumed. Candidate until kernel checked.
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped Topology

namespace ReyesMath.GC06VirialBinding
open Sobolev Sobolev.H2 StrictBinding
variable {β γ k : ℝ}

/-- A self-consistent bound on the ratio S/Q, retaining the virial sign. -/
theorem stationary_ratio (hβ : 0 < β) (hγ : 0 < γ) {m c : ℝ}
    (hc : 0 < c) (hB : 0 < β / 4 - γ / 3 * c)
    (hmargin : k ^ 2 * m / 4 + (β / 4 - γ / 3 * c) * m ^ 2 / 16 ≤ c)
    (W : H2 2) (hM : 0 < M W) (hMm : M W ≤ m)
    (hW : IsStationary β γ k W) : S W ≤ c * Q W := by
  let x := Real.sqrt (M W * D W)
  let B := β / 4 - γ / 3 * c
  have hB0 : 0 ≤ B := hB.le
  have hx2 : x ^ 2 = M W * D W := Real.sq_sqrt (mul_nonneg hM.le (D_nonneg W))
  have hQ := Q_le_of_ae_bound W (ae_sup_bound_opt W)
  change Q W ≤ x / 4 * M W at hQ
  have hSQ := S_le W
  change S W ≤ x / 4 * Q W at hSQ
  have hK := K_le_sqrt W
  change K W ≤ x at hK
  by_contra! hbad
  have hqpos := Q_pos W hM
  have hcx : c < x / 4 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h hqpos.le
    linarith only [hh, hbad, hSQ]
  have hxpos : 0 < x := by linarith
  have hSlo := mul_lt_mul_of_pos_left hbad (show 0 < γ / 3 by positivity)
  have hKmul := mul_le_mul_of_nonneg_left hK (sq_nonneg k)
  have hD : D W ≤ k ^ 2 * x + B * Q W := by
    unfold IsStationary at hW
    dsimp [B]
    nlinarith only [hW, hSlo, hKmul]
  have hDm := mul_le_mul_of_nonneg_right hD hM.le
  have hQm := mul_le_mul_of_nonneg_left hQ (mul_nonneg (show 0 ≤ B from hB0) hM.le)
  have hprod : x * x ≤ (k ^ 2 * M W + B * M W ^ 2 / 4) * x := by
    nlinarith only [hx2, hDm, hQm]
  have hxup : x ≤ k ^ 2 * M W + B * M W ^ 2 / 4 := by
    by_contra! hh
    have hp := mul_lt_mul_of_pos_right hh hxpos
    nlinarith only [hp, hprod]
  have hkM := mul_le_mul_of_nonneg_left hMm (sq_nonneg k)
  have hMsq := pow_le_pow_left₀ hM.le hMm 2
  have hBM := mul_le_mul_of_nonneg_left hMsq hB0
  change k ^ 2 * m / 4 + B * m ^ 2 / 16 ≤ c at hmargin
  nlinarith only [hxup, hkM, hBM, hmargin, hcx]

/-- The uniform ratio bound can be chosen strictly below the amplitude-scaling
critical ratio whenever k²m < 3β/γ. -/
theorem exists_ratio (hβ : 0 < β) (hγ : 0 < γ) {m : ℝ}
    (hm : 0 < m) (hk : k ^ 2 * m < 3 * β / γ) :
    ∃ c : ℝ, 0 < c ∧ c < 3 * β / (4 * γ) ∧
      ∀ W : H2 2, 0 < M W → M W ≤ m → IsStationary β γ k W → S W ≤ c * Q W := by
  let r := 3 * β / (4 * γ)
  let den := 2 + γ * m ^ 2 / 48
  let d := (r - k ^ 2 * m / 4) / den
  let c := r - d
  have hr4 : 4 * r = 3 * β / γ := by dsimp [r]; ring
  have hr_eq : γ / 3 * r = β / 4 := by
    dsimp [r]
    field_simp [hγ.ne']
    <;> ring
  have hgap : 0 < r - k ^ 2 * m / 4 := by linarith only [hk, hr4]
  have hden : 0 < den := by dsimp [den]; positivity
  have hd : 0 < d := div_pos hgap hden
  have hdeq : d * den = r - k ^ 2 * m / 4 := by
    dsimp only [d]
    field_simp [hden.ne']
  have hden1 : 1 < den := by
    dsimp [den]
    have hh : 0 ≤ γ * m ^ 2 / 48 := by positivity
    linarith
  have hdd := mul_lt_mul_of_pos_left hden1 hd
  have hkm : 0 ≤ k ^ 2 * m / 4 := by positivity
  have hc : 0 < c := by dsimp [c]; linarith only [hdd, hdeq, hkm]
  have hcr : c < r := by dsimp [c]; linarith
  have hcoefeq : β / 4 - γ / 3 * c = γ / 3 * d := by
    dsimp only [c]
    nlinarith only [hr_eq]
  have hcoef : 0 < β / 4 - γ / 3 * c := by rw [hcoefeq]; positivity
  have hceq : c = k ^ 2 * m / 4 + d * (1 + γ * m ^ 2 / 48) := by
    change d * (2 + γ * m ^ 2 / 48) = r - k ^ 2 * m / 4 at hdeq
    dsimp only [c]
    nlinarith only [hdeq]
  have hmargin : k ^ 2 * m / 4 + (β / 4 - γ / 3 * c) * m ^ 2 / 16 ≤ c := by
    rw [hcoefeq, hceq]
    nlinarith only [hd.le]
  refine ⟨c, hc, hcr, ?_⟩
  intro W hWm hWmm hW
  exact stationary_ratio hβ hγ hc hcoef hmargin W hWm hWmm hW

/-- Strict decrease for a small amplitude increment, using a uniform ratio
bound on dilation-stationary fields. -/
theorem local_comparison (hβ : 0 < β) (hγ : 0 < γ) {a b c : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hratio : ∀ W : H2 2, M W = a → IsStationary β γ k W → S W ≤ c * Q W)
    (hstep : γ * (b / a + 1) / 3 * c < β / 2) :
    Imin β γ k b / b < Imin β γ k a / a := by
  let t := b / a
  have ht : 1 < t := (one_lt_div ha).2 hab
  have ht0 : 0 < t := by linarith
  have hb : 0 < b := ha.trans hab
  have hta : t * a = b := by dsimp [t]; field_simp [ha.ne']
  let h := 1 - (γ * (t + 1) / 3 * c) / (β / 2)
  have hh : 0 < h := by
    dsimp only [h]
    apply sub_pos.mpr
    exact (div_lt_one (by positivity)).2 hstep
  have hhalf : β / 2 * h = β / 2 - γ * (t + 1) / 3 * c := by
    dsimp only [h]
    field_simp [hβ.ne']
    <;> ring
  let C := 1 + (t - 1) * h
  have hCgt : 1 < C := by
    dsimp [C]
    have hp := mul_pos (sub_pos.mpr ht) hh
    linarith
  have hC : 0 < C := by linarith
  let J := Imin β γ k a
  have hJ : J < 0 := (NegativeEnergy.negative_constrained_energy (k := k) hβ hγ ha).2
  have hkey : Imin β γ k b / t ≤ C * J := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨U, hUm, hUlt⟩ := exists_energy_lt (γ := γ) (k := k) hβ ha
      (ε := ε / (2 * C)) (by positivity)
    change energy β γ k U < J + ε / (2 * C) at hUlt
    obtain ⟨W, hWm, hWle, hWst⟩ := exists_stationary_dil k hβ hγ U (by rw [hUm]; exact ha)
    rw [hUm] at hWm
    obtain ⟨V, hVm, hVE⟩ := exists_scaled (β := β) (γ := γ) (k := k) W (t := t) ht0.le
    have hSQ := hratio W hWm hWst
    have hcoef : 0 ≤ γ * (t + 1) / 3 := by positivity
    have hSQ' := mul_le_mul_of_nonneg_left hSQ hcoef
    have hhalfQ := congrArg (fun z : ℝ => z * Q W) hhalf
    have hbound : -β / 2 * Q W + γ * (t + 1) / 3 * S W ≤ -(β / 2 * h) * Q W := by
      nlinarith only [hSQ', hhalfQ]
    have hEW : -β / 2 * Q W ≤ energy β γ k W := by
      rw [energy_eq]
      have hS : 0 ≤ γ / 3 * S W := mul_nonneg (by positivity) (S_nonneg W)
      linarith only [T_nonneg k W, hS]
    have hEW' := mul_le_mul_of_nonneg_left hEW hh.le
    have hbound' : -β / 2 * Q W + γ * (t + 1) / 3 * S W ≤ h * energy β γ k W := by
      nlinarith only [hbound, hEW']
    have hmul := mul_le_mul_of_nonneg_left hbound'
      (mul_nonneg ht0.le (sub_nonneg.mpr ht.le))
    have heq : energy β γ k V - t * energy β γ k W =
        t * (t - 1) * (-β / 2 * Q W + γ * (t + 1) / 3 * S W) := by
      rw [hVE, energy_eq β γ k W]
      ring
    have hscaled : energy β γ k V / t ≤ C * energy β γ k W := by
      apply (div_le_iff₀ ht0).2
      dsimp only [C]
      nlinarith only [heq, hmul]
    have hIb : Imin β γ k b ≤ energy β γ k V :=
      Imin_le_energy hγ (by rw [hVm, hWm, hta])
    have h1 := div_le_div_of_nonneg_right hIb ht0.le
    have h2 : C * energy β γ k W ≤ C * (J + ε / (2 * C)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hWle, hUlt]) hC.le
    have h3 : C * (J + ε / (2 * C)) = C * J + ε / 2 := by
      field_simp [hC.ne']
    linarith only [h1, hscaled, h2, h3, hε]
  have hCJ : C * J < J := by
    have hp := mul_pos (sub_pos.mpr hCgt) (neg_pos.mpr hJ)
    nlinarith only [hp]
  have hbdiv : Imin β γ k b / b = Imin β γ k b / t / a := by
    rw [div_div, hta]
  rw [hbdiv]
  exact div_lt_div_of_pos_right (hkey.trans_lt hCJ) ha

/-- Finite chaining of uniform local strict comparisons on a real interval. -/
theorem chain_strict (f : ℝ → ℝ) {a b d : ℝ} (hab : a < b) (hd : 0 < d)
    (hlocal : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → y - x ≤ d → f y < f x) :
    f b < f a := by
  have hchain : ∀ n : ℕ, ∀ y : ℝ, a < y → y ≤ b → y - a ≤ (n : ℝ) * d → f y < f a := by
    intro n
    induction n with
    | zero =>
      intro y hay hy hdist
      norm_num at hdist
      linarith
    | succ n ih =>
      intro y hay hy hdist
      by_cases hstep : y - a ≤ d
      · exact hlocal a y le_rfl hay hy hstep
      · let z := y - d
        have haz : a < z := by dsimp [z]; linarith
        have hzy : z < y := by dsimp [z]; linarith
        have hzd : z - a ≤ (n : ℝ) * d := by
          push_cast at hdist
          dsimp [z]
          nlinarith only [hdist]
        have hf := hlocal z y haz.le hzy hy (by dsimp [z]; linarith)
        exact hf.trans (ih z haz (hzy.le.trans hy) hzd)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / d)
  exact hchain n b hab le_rfl ((div_lt_iff₀ hd).mp hn).le

theorem strict_of_ratio (hβ : 0 < β) (hγ : 0 < γ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hr : ∃ c : ℝ, 0 < c ∧ c < 3 * β / (4 * γ) ∧
      ∀ W : H2 2, 0 < M W → M W ≤ b → IsStationary β γ k W → S W ≤ c * Q W) :
    Imin β γ k b / b < Imin β γ k a / a := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨c, hc, hcr, hratio⟩ := hr
  let r := 3 * β / (4 * γ)
  let l := r / c
  have hl : 1 < l := (one_lt_div hc).2 hcr
  let d := (l - 1) * a
  have hd : 0 < d := mul_pos (sub_pos.mpr hl) ha
  apply chain_strict (fun x => Imin β γ k x / x) hab hd
  intro x y hax hxy hyb hdist
  have hx : 0 < x := ha.trans_le hax
  have hxm : x ≤ b := hxy.le.trans hyb
  have hm := mul_le_mul_of_nonneg_left hax (sub_nonneg.mpr hl.le)
  have hyl : y ≤ l * x := by
    dsimp only [d] at hdist
    nlinarith only [hm, hdist]
  have htl : y / x ≤ l := (div_le_iff₀ hx).2 hyl
  have hlc : l * c = r := by dsimp only [l]; field_simp [hc.ne']
  have htc := mul_le_mul_of_nonneg_right htl hc.le
  have htr : (y / x + 1) * c < 2 * r := by
    change c < r at hcr
    nlinarith only [htc, hlc, hcr]
  have hr_eq : γ / 3 * (2 * r) = β / 2 := by
    dsimp [r]
    field_simp [hγ.ne']
    <;> ring
  have hstep := mul_lt_mul_of_pos_left htr (show 0 < γ / 3 by positivity)
  apply local_comparison (c := c) hβ hγ hx hxy
  · intro W hWm hWst
    exact hratio W (by rw [hWm]; exact hx) (by rw [hWm]; exact hxm) hWst
  · nlinarith only [hstep, hr_eq]

theorem energy_per_mass_strict (hβ : 0 < β) (hγ : 0 < γ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hk : k ^ 2 * b < 3 * β / γ) :
    Imin β γ k b / b < Imin β γ k a / a := by
  exact strict_of_ratio hβ hγ ha hab (exists_ratio hβ hγ (ha.trans hab) hk)

theorem strict_binding_virial (hβ : 0 < β) (hγ : 0 < γ) {m a : ℝ}
    (hm : 0 < m) (hk : k ^ 2 * m < 3 * β / γ) (ha : 0 < a) (ham : a < m) :
    Imin β γ k m < Imin β γ k a + Imin β γ k (m - a) := by
  have hb : 0 < m - a := by linarith
  have e1 := energy_per_mass_strict hβ hγ ha ham hk
  have e2 := energy_per_mass_strict hβ hγ hb (show m - a < m by linarith) hk
  have f1 : a * (Imin β γ k m / m) < Imin β γ k a := by
    have h := mul_lt_mul_of_pos_left e1 ha
    rwa [mul_div_cancel₀ _ ha.ne'] at h
  have f2 : (m - a) * (Imin β γ k m / m) < Imin β γ k (m - a) := by
    have h := mul_lt_mul_of_pos_left e2 hb
    rwa [mul_div_cancel₀ _ hb.ne'] at h
  have hsum : a * (Imin β γ k m / m) + (m - a) * (Imin β γ k m / m) =
      Imin β γ k m := by field_simp; ring
  linarith

theorem compactness_virial (hβ : 0 < β) (hγ : 0 < γ) {m : ℝ}
    (hm : 0 < m) (hk : k ^ 2 * m < 3 * β / γ) {u : ℕ → H2 2}
    (hM : ∀ n, M (u n) = m)
    (hE : Tendsto (fun n => energy β γ k (u n)) atTop (𝓝 (Imin β γ k m))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℕ → EuclideanSpace ℝ (Fin 2),
      ∃ U : H2 2, M U = m ∧ energy β γ k U = Imin β γ k m ∧
      Tendsto (fun n => distH2 (translate (y n) (u (φ n))) U) atTop (𝓝 0) :=
  WholeSpace.compactness_of_binding hβ hγ hm
    (fun a ha ham => strict_binding_virial hβ hγ hm hk ha ham) hM hE

theorem exists_minimizer_virial (hβ : 0 < β) (hγ : 0 < γ) {m : ℝ}
    (hm : 0 < m) (hk : k ^ 2 * m < 3 * β / γ) :
    ∃ U : H2 2, M U = m ∧ energy β γ k U = Imin β γ k m :=
  WholeSpace.exists_minimizer_of_binding hβ hγ hm
    (fun a ha ham => strict_binding_virial hβ hγ hm hk ha ham)

theorem exists_minimizer_zero_all_mass (hβ : 0 < β) (hγ : 0 < γ) {m : ℝ}
    (hm : 0 < m) : ∃ U : H2 2, M U = m ∧ energy β γ 0 U = Imin β γ 0 m :=
  exists_minimizer_virial hβ hγ hm (by simp; positivity)


/-- Upper comparison at the boundary, using actual near-minimizers of masses
approaching the target and the established bounded mass-correction lemma. -/
theorem le_of_interior (hβ : 0 < β) (hγ : 0 < γ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hinterior : ∀ q : ℝ, a < q → q < b →
      Imin β γ k q / q < Imin β γ k a / a) :
    Imin β γ k b / b ≤ Imin β γ k a / a := by
  have hb : 0 < b := ha.trans hab
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let q : ℕ → ℝ := fun n => b - (b - a) / 2 * e n
  let j := Imin β γ k a / a
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hepos : ∀ n, 0 < e n := fun n => by dsimp [e]; positivity
  have hele : ∀ n, e n ≤ 1 := by
    intro n
    dsimp [e]
    apply (div_le_one (by positivity)).2
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hqa : ∀ n, a < q n := by
    intro n
    have h := mul_le_mul_of_nonneg_left (hele n) (show 0 ≤ (b - a) / 2 by linarith)
    dsimp only [q]
    linarith only [h, hab]
  have hqb : ∀ n, q n < b := by
    intro n
    have h := mul_pos (show 0 < (b - a) / 2 by linarith) (hepos n)
    dsimp only [q]
    linarith only [h]
  have hqp : ∀ n, 0 < q n := fun n => ha.trans (hqa n)
  have hlimq : Tendsto q atTop (𝓝 b) := by
    have hh := (tendsto_const_nhds (x := b)).sub (he.const_mul ((b - a) / 2))
    simpa [q, e] using hh
  have htrial : ∀ n, ∃ U : H2 2, M U = q n ∧
      energy β γ k U < Imin β γ k (q n) + e n := by
    intro n
    exact exists_energy_lt (γ := γ) (k := k) hβ (hqp n) (hepos n)
  choose U hUm hUe using htrial
  have hEupper : ∀ n, energy β γ k (U n) ≤ q n * j + e n := by
    intro n
    have hc := hinterior _ (hqa n) (hqb n)
    have hh := (div_lt_iff₀ (hqp n)).mp hc
    change Imin β γ k (q n) < j * q n at hh
    nlinarith only [hh, hUe n]
  have hE1 : ∀ n, energy β γ k (U n) ≤ 1 := by
    intro n
    have hn := (NegativeEnergy.negative_constrained_energy (k := k) hβ hγ (hqp n)).2
    linarith only [hn, hUe n, hele n]
  let L := Real.sqrt (1 + 3 * β ^ 2 / (16 * γ) * b) + k ^ 2 * Real.sqrt b
  have hD : ∀ n, D (U n) ≤ L ^ 2 := by
    intro n
    have hh := (bounded_of_energy_le hγ (hUm n) (hE1 n)).1
    have hc : 0 ≤ 3 * β ^ 2 / (16 * γ) := by positivity
    have h1 := Real.sqrt_le_sqrt (show 1 + 3 * β ^ 2 / (16 * γ) * q n ≤
        1 + 3 * β ^ 2 / (16 * γ) * b by
      linarith only [mul_le_mul_of_nonneg_left (hqb n).le hc])
    have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hqb n).le) (sq_nonneg k)
    have hsum : Real.sqrt (1 + 3 * β ^ 2 / (16 * γ) * q n) + k ^ 2 * Real.sqrt (q n) ≤ L := by
      dsimp only [L]
      linarith only [h1, h2]
    exact hh.trans (pow_le_pow_left₀ (by positivity) hsum 2)
  have hbd : ∀ n, D (U n) + M (U n) ≤ L ^ 2 + b := by
    intro n
    rw [hUm n]
    linarith only [hD n, hqb n]
  have hMlim : Tendsto (fun n => M (U n)) atTop (𝓝 b) := by
    simpa only [hUm] using hlimq
  obtain ⟨err, herr, hcorr⟩ := exists_energy_ge_Imin β γ k hγ U hb hMlim hbd
  have hlim : Tendsto (fun n => q n * j + e n + err n) atTop (𝓝 (b * j)) := by
    simpa using ((hlimq.mul (tendsto_const_nhds (x := j))).add he).add herr
  have hI : Imin β γ k b ≤ b * j := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hcorr] with n hn
    linarith only [hn, hEupper n]
  exact (div_le_iff₀ hb).2 (by simpa [j, mul_comm] using hI)

theorem energy_per_mass_le_endpoint (hβ : 0 < β) (hγ : 0 < γ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hk : k ^ 2 * b ≤ 3 * β / γ) :
    Imin β γ k b / b ≤ Imin β γ k a / a := by
  apply le_of_interior hβ hγ ha hab
  intro q haq hqb
  apply energy_per_mass_strict hβ hγ ha haq
  by_cases h : k = 0
  · rw [h]; simp; positivity
  exact (mul_lt_mul_of_pos_left hqb (show 0 < k ^ 2 by positivity)).trans_le hk

/-- Strict comparison including equality at the new mass ceiling. -/
theorem energy_per_mass_strict_closed (hβ : 0 < β) (hγ : 0 < γ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hk : k ^ 2 * b ≤ 3 * β / γ) :
    Imin β γ k b / b < Imin β γ k a / a := by
  by_cases hz : k = 0
  · apply energy_per_mass_strict hβ hγ ha hab
    rw [hz]
    simp
    positivity
  let c := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hkpos : 0 < k ^ 2 := by positivity
  have hkc := (mul_lt_mul_of_pos_left hcb hkpos).trans_le hk
  exact (energy_per_mass_le_endpoint hβ hγ (ha.trans hac) hcb hk).trans_lt
    (energy_per_mass_strict hβ hγ ha hac hkc)

theorem strict_binding_closed (hβ : 0 < β) (hγ : 0 < γ) {m a : ℝ}
    (hm : 0 < m) (hk : k ^ 2 * m ≤ 3 * β / γ) (ha : 0 < a) (ham : a < m) :
    Imin β γ k m < Imin β γ k a + Imin β γ k (m - a) := by
  have hb : 0 < m - a := by linarith
  have e1 := energy_per_mass_strict_closed hβ hγ ha ham hk
  have e2 := energy_per_mass_strict_closed hβ hγ hb (show m - a < m by linarith) hk
  have f1 : a * (Imin β γ k m / m) < Imin β γ k a := by
    have h := mul_lt_mul_of_pos_left e1 ha
    rwa [mul_div_cancel₀ _ ha.ne'] at h
  have f2 : (m - a) * (Imin β γ k m / m) < Imin β γ k (m - a) := by
    have h := mul_lt_mul_of_pos_left e2 hb
    rwa [mul_div_cancel₀ _ hb.ne'] at h
  have hsum : a * (Imin β γ k m / m) + (m - a) * (Imin β γ k m / m) =
      Imin β γ k m := by field_simp; ring
  linarith

theorem compactness_closed (hβ : 0 < β) (hγ : 0 < γ) {m : ℝ}
    (hm : 0 < m) (hk : k ^ 2 * m ≤ 3 * β / γ) {u : ℕ → H2 2}
    (hM : ∀ n, M (u n) = m)
    (hE : Tendsto (fun n => energy β γ k (u n)) atTop (𝓝 (Imin β γ k m))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℕ → EuclideanSpace ℝ (Fin 2),
      ∃ U : H2 2, M U = m ∧ energy β γ k U = Imin β γ k m ∧
      Tendsto (fun n => distH2 (translate (y n) (u (φ n))) U) atTop (𝓝 0) :=
  WholeSpace.compactness_of_binding hβ hγ hm
    (fun a ha ham => strict_binding_closed hβ hγ hm hk ha ham) hM hE

theorem exists_minimizer_closed (hβ : 0 < β) (hγ : 0 < γ) {m : ℝ}
    (hm : 0 < m) (hk : k ^ 2 * m ≤ 3 * β / γ) :
    ∃ U : H2 2, M U = m ∧ energy β γ k U = Imin β γ k m :=
  WholeSpace.exists_minimizer_of_binding hβ hγ hm
    (fun a ha ham => strict_binding_closed hβ hγ hm hk ha ham)

/-- Simultaneous Fourier estimates at the origin and at the selected shell.
The virial identity pays for both kinetic costs from a single budget. -/
theorem joint_ratio {m c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hB : 0 ≤ β / 4 - γ / 3 * c)
    (hslope : (β / 4 - γ / 3 * c) * m ^ 2 / 2 < 4 * c)
    (hmargin : k ^ 4 * m ^ 2 + 2 * (β / 4 - γ / 3 * c) * m ^ 2 * c < 20 * c ^ 2)
    (W : H2 2) (hM : 0 < M W) (hMm : M W ≤ m)
    (hW : IsStationary β γ k W) : S W ≤ c * Q W := by
  by_contra! hbad
  let x := Real.sqrt (M W * D W)
  have hx2 : x ^ 2 = M W * D W := Real.sq_sqrt (mul_nonneg hM.le (D_nonneg W))
  have hq := (Q_pos W hM).le
  have hx : 4 * c < x := by
    have h := S_le W
    change S W ≤ x / 4 * Q W at h
    by_contra! hn
    exact hbad.not_ge (h.trans (mul_le_mul_of_nonneg_right (by linarith) hq))
  let s := 2 * c / M W
  have hs : 0 < s := div_pos (by positivity) hM
  have hsm : s * M W = 2 * c := div_mul_cancel₀ _ hM.ne'
  have hbound := ae_sup_bound_shell W k (show 0 < s ^ 2 by positivity)
  rw [Real.sqrt_sq hs.le] at hbound
  have ht : 4 * c ^ 2 < M W * T k W := by
    have hlt : c < (T k W + s ^ 2 * M W) / (4 * s) := by
      by_contra! hn
      apply hbad.not_ge
      unfold S Q
      rw [← integral_const_mul]
      refine integral_mono_ae (integrable_S W) ((integrable_Q W).const_mul _) ?_
      filter_upwards [hbound] with z hz
      calc
        ‖W.val z‖ ^ 6 = ‖W.val z‖ ^ 2 * ‖W.val z‖ ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hz.trans hn) (by positivity)
    have hp := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity : 0 < 4 * s)).mp hlt) hM
    nlinarith only [hp, congrArg (fun y : ℝ => y ^ 2) hsm,
      congrArg (fun y : ℝ => c * y) hsm]
  let B := β / 4 - γ / 3 * c
  have hv : D W + T k W ≤ k ^ 4 * M W + 2 * B * Q W := by
    rw [T_eq]
    unfold IsStationary at hW
    dsimp only [B]
    nlinarith only [hW, mul_lt_mul_of_pos_left hbad hγ]
  have hQ := Q_le_of_ae_bound W (ae_sup_bound_opt W)
  change Q W ≤ x / 4 * M W at hQ
  have hmx := pow_le_pow_left₀ hM.le hMm 2
  have h1 := mul_le_mul_of_nonneg_left hv hM.le
  have h2 := mul_le_mul_of_nonneg_left hQ (mul_nonneg hM.le hB)
  have h3 := mul_le_mul_of_nonneg_left hmx (show 0 ≤ k ^ 4 by positivity)
  have h4 := mul_le_mul_of_nonneg_left hmx
    (mul_nonneg hB (show 0 ≤ x by linarith only [hx, hc]))
  change B * m ^ 2 / 2 < 4 * c at hslope
  change k ^ 4 * m ^ 2 + 2 * B * m ^ 2 * c < 20 * c ^ 2 at hmargin
  have h5 := mul_lt_mul_of_pos_right hslope (sub_pos.mpr hx)
  have h6 := mul_pos (sub_pos.mpr hx) (show 0 < x by linarith only [hx,hc])
  dsimp only [B] at h1 h5 hmargin
  nlinarith only [hx2, ht, h1, h2, h3, h4, h5, h6]

theorem joint_exists_ratio (hβ : 0 < β) (hγ : 0 < γ) {m : ℝ}
    (hk : k ^ 4 * m ^ 2 < 20 * (3 * β / (4 * γ)) ^ 2) :
    ∃ c : ℝ, 0 < c ∧ c < 3 * β / (4 * γ) ∧
      ∀ W : H2 2, 0 < M W → M W ≤ m → IsStationary β γ k W → S W ≤ c * Q W := by
  let r := 3 * β / (4 * γ)
  have hr : 0 < r := by dsimp [r]; positivity
  have he : γ / 3 * r = β / 4 := by dsimp [r]; field_simp <;> ring
  let B := fun c : ℝ => β / 4 - γ / 3 * c
  have hz : B r = 0 := sub_eq_zero.mpr he.symm
  have hA : ∀ᶠ c in 𝓝 r, B c * m ^ 2 / 2 < 4 * c := by
    refine (isOpen_lt (f := fun c : ℝ => B c * m ^ 2 / 2) (g := fun c : ℝ => 4 * c)
      (by unfold B; fun_prop) (by fun_prop)).mem_nhds ?_
    change B r * m ^ 2 / 2 < 4 * r
    rw [hz]
    linarith
  have hD : ∀ᶠ c in 𝓝 r, k ^ 4 * m ^ 2 + 2 * B c * m ^ 2 * c < 20 * c ^ 2 := by
    refine (isOpen_lt (f := fun c : ℝ => k ^ 4 * m ^ 2 + 2 * B c * m ^ 2 * c)
      (g := fun c : ℝ => 20 * c ^ 2) (by unfold B; fun_prop) (by fun_prop)).mem_nhds ?_
    change k ^ 4 * m ^ 2 + 2 * B r * m ^ 2 * r < 20 * r ^ 2
    rw [hz]
    simpa using (show k ^ 4 * m ^ 2 < 20 * r ^ 2 from hk)
  have hall := ((eventually_gt_nhds hr).and (hA.and hD)).filter_mono
    (show 𝓝[<] r ≤ 𝓝 r from nhdsWithin_le_nhds)
  obtain ⟨c, ⟨hc, h1, h2⟩, hcr⟩ := (hall.and (show ∀ᶠ c in 𝓝[<] r, c < r from self_mem_nhdsWithin)).exists
  have hle : c < r := hcr
  exact ⟨c, hc, hle, joint_ratio hγ hc (by
    nlinarith only [he, mul_lt_mul_of_pos_left hle hγ]) h1 h2⟩

theorem joint_strict_closed (hβ : 0 < β) (hγ : 0 < γ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hk : k ^ 4 * b ^ 2 ≤ 20 * (3 * β / (4 * γ)) ^ 2) :
    Imin β γ k b / b < Imin β γ k a / a := by
  by_cases hz : k = 0
  · apply energy_per_mass_strict hβ hγ ha hab
    rw [hz]; simp; positivity
  have step : ∀ x y : ℝ, 0 < x → x < y → y < b →
      Imin β γ k y / y < Imin β γ k x / x := by
    intro x y hx hxy hy
    have hs : y ^ 2 < b ^ 2 := by
      have hpos := hx.trans hxy
      nlinarith only [mul_pos (sub_pos.mpr hy) (add_pos (hpos.trans hy) hpos)]
    exact strict_of_ratio hβ hγ hx hxy (joint_exists_ratio hβ hγ
      ((mul_lt_mul_of_pos_left hs (show 0 < k ^ 4 by positivity)).trans_le hk))
  let z := (a + b) / 2
  have haz : a < z := by dsimp [z]; linarith
  have hzb : z < b := by dsimp [z]; linarith
  exact (le_of_interior hβ hγ (ha.trans haz) hzb (fun q => step z q (ha.trans haz))).trans_lt
    (step a z ha haz hzb)

theorem strict_binding_joint (hβ : 0 < β) (hγ : 0 < γ) {m a : ℝ}
    (hm : 0 < m) (hk : k ^ 4 * m ^ 2 ≤ 20 * (3 * β / (4 * γ)) ^ 2) (ha : 0 < a) (ham : a < m) :
    Imin β γ k m < Imin β γ k a + Imin β γ k (m - a) := by
  have hb : 0 < m - a := by linarith
  have e1 := joint_strict_closed hβ hγ ha ham hk
  have e2 := joint_strict_closed hβ hγ hb (show m - a < m by linarith) hk
  have f1 : a * (Imin β γ k m / m) < Imin β γ k a := by
    have h := mul_lt_mul_of_pos_left e1 ha
    rwa [mul_div_cancel₀ _ ha.ne'] at h
  have f2 : (m - a) * (Imin β γ k m / m) < Imin β γ k (m - a) := by
    have h := mul_lt_mul_of_pos_left e2 hb
    rwa [mul_div_cancel₀ _ hb.ne'] at h
  have hsum : a * (Imin β γ k m / m) + (m - a) * (Imin β γ k m / m) =
      Imin β γ k m := by field_simp; ring
  linarith

theorem compactness_joint (hβ : 0 < β) (hγ : 0 < γ) {m : ℝ}
    (hm : 0 < m) (hk : k ^ 4 * m ^ 2 ≤ 20 * (3 * β / (4 * γ)) ^ 2) {u : ℕ → H2 2}
    (hM : ∀ n, M (u n) = m)
    (hE : Tendsto (fun n => energy β γ k (u n)) atTop (𝓝 (Imin β γ k m))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℕ → EuclideanSpace ℝ (Fin 2),
      ∃ U : H2 2, M U = m ∧ energy β γ k U = Imin β γ k m ∧
      Tendsto (fun n => distH2 (translate (y n) (u (φ n))) U) atTop (𝓝 0) :=
  WholeSpace.compactness_of_binding hβ hγ hm
    (fun a ha ham => strict_binding_joint hβ hγ hm hk ha ham) hM hE

theorem exists_minimizer_joint (hβ : 0 < β) (hγ : 0 < γ) {m : ℝ}
    (hm : 0 < m) (hk : k ^ 4 * m ^ 2 ≤ 20 * (3 * β / (4 * γ)) ^ 2) :
    ∃ U : H2 2, M U = m ∧ energy β γ k U = Imin β γ k m :=
  WholeSpace.exists_minimizer_of_binding hβ hγ hm
    (fun a ha ham => strict_binding_joint hβ hγ hm hk ha ham)

open OrbitalStability in
theorem orbital_stability_joint {m ε : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hm : 0 < m) (hk : k ^ 4 * m ^ 2 ≤ 20 * (3 * β / (4 * γ)) ^ 2) (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : ℝ → H2 2, IsSolution β γ k u →
      distX (u 0) (Gset β γ k m) < δ →
      BddAbove (Set.range fun t => distX (u t) (Gset β γ k m)) ∧
      ⨆ t, distX (u t) (Gset β γ k m) < ε :=
  OrbitalStability.orbital_stability_of_binding hβ hγ hm
    (fun a ha ham => strict_binding_joint hβ hγ hm hk ha ham) hε

end ReyesMath.GC06VirialBinding

#print axioms ReyesMath.GC06VirialBinding.stationary_ratio
#print axioms ReyesMath.GC06VirialBinding.exists_ratio
#print axioms ReyesMath.GC06VirialBinding.local_comparison
#print axioms ReyesMath.GC06VirialBinding.chain_strict
#print axioms ReyesMath.GC06VirialBinding.energy_per_mass_strict
#print axioms ReyesMath.GC06VirialBinding.strict_binding_virial
#print axioms ReyesMath.GC06VirialBinding.compactness_virial
#print axioms ReyesMath.GC06VirialBinding.exists_minimizer_virial
#print axioms ReyesMath.GC06VirialBinding.exists_minimizer_zero_all_mass
#print axioms ReyesMath.GC06VirialBinding.energy_per_mass_le_endpoint
#print axioms ReyesMath.GC06VirialBinding.energy_per_mass_strict_closed
#print axioms ReyesMath.GC06VirialBinding.strict_binding_closed
#print axioms ReyesMath.GC06VirialBinding.compactness_closed
#print axioms ReyesMath.GC06VirialBinding.exists_minimizer_closed
#print axioms ReyesMath.GC06VirialBinding.strict_of_ratio
#print axioms ReyesMath.GC06VirialBinding.le_of_interior
#print axioms ReyesMath.GC06VirialBinding.joint_ratio
#print axioms ReyesMath.GC06VirialBinding.joint_exists_ratio
#print axioms ReyesMath.GC06VirialBinding.joint_strict_closed
#print axioms ReyesMath.GC06VirialBinding.strict_binding_joint
#print axioms ReyesMath.GC06VirialBinding.compactness_joint
#print axioms ReyesMath.GC06VirialBinding.exists_minimizer_joint
#print axioms ReyesMath.GC06VirialBinding.orbital_stability_joint
