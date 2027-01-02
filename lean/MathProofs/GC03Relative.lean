import MathProofs.GC03Estimate

/-!
# Absorption of the commutator by the energy
-/

open Filter Topology Complex InnerProductSpace MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate ENNReal
noncomputable section
namespace ReyesMath.GC03
open Sobolev SpectralConc GC10

variable {d : ℕ}
local notation "Rd" => EuclideanSpace ℝ (Fin d)

/-- A reference profile `a ≥ 0` for which `a` and `a^{s-1}` are test functions. -/
structure Prof (d : ℕ) (s : ℝ) where
  a : EuclideanSpace ℝ (Fin d) → ℝ
  φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ
  ψ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ
  a0 : ∀ x, 0 ≤ a x
  hφ : ∀ x, φ x = (a x : ℂ)
  hψ : ∀ x, ψ x = ((a x ^ (s - 1) : ℝ) : ℂ)
  cφ : HasCompactSupport φ
  cψ : HasCompactSupport ψ

namespace Prof
variable {s : ℝ} (P : Prof d s)

theorem real (x : Rd) : conj (P.ψ x) = P.ψ x := by rw [P.hψ, Complex.conj_ofReal]

theorem norm_ae : ∀ᵐ x ∂(volume : Measure Rd), ‖toL2 P.φ x‖ = P.a x := by
  filter_upwards [coeFn_toL2 P.φ] with x hx
  rw [hx, P.hφ, Complex.norm_real, Real.norm_of_nonneg (P.a0 x)]

theorem nw_int (f : L2 d) : Integrable (fun x => P.a x ^ (s - 1) * ‖f x‖ ^ 2) ∧
    Nw P.ψ f = ∫ x, P.a x ^ (s - 1) * ‖f x‖ ^ 2 := by
  have h1 := L2.integrable_inner (𝕜 := ℂ) (mulS P.ψ f) f
  have e : (fun x => inner ℂ (mulS P.ψ f x) (f x)) =ᵐ[volume]
      fun x => ((P.a x ^ (s - 1) * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [coeFn_mulS P.ψ f] with x hx
    rw [hx, RCLike.inner_apply, map_mul, P.real, P.hψ, mul_left_comm, RCLike.mul_conj]
    push_cast; rfl
  have h2 := (h1.congr e).re
  refine ⟨h2, ?_⟩
  rw [Nw, L2.inner_def, integral_congr_ae e, integral_complex_ofReal, Complex.ofReal_re]

/-- The relative energy of `f` with respect to the profile. -/
def Rl (f : L2 d) : ℝ := ∫ x, rel s ‖f x‖ (P.a x)

theorem rel_eq {p : ℕ} (hs : 1 < s) {f : L2 d} (hf : InX p s f) :
    Integrable (fun x => rel s ‖f x‖ (P.a x)) ∧
      P.Rl f = Pw (s + 1) f - Pw (s + 1) (toL2 P.φ) -
        (s + 1) / 2 * (Nw P.ψ f - Nw P.ψ (toL2 P.φ)) := by
  obtain ⟨n1, n2⟩ := P.nw_int f
  obtain ⟨n3, n4⟩ := P.nw_int (toL2 P.φ)
  have h0 := (inX_toL2 p hs P.φ).pow
  have e : (fun x => rel s ‖f x‖ (P.a x)) =ᵐ[volume] fun x =>
      ‖f x‖ ^ (s + 1) - ‖toL2 P.φ x‖ ^ (s + 1) -
        (s + 1) / 2 * (P.a x ^ (s - 1) * ‖f x‖ ^ 2 - P.a x ^ (s - 1) * ‖toL2 P.φ x‖ ^ 2) := by
    filter_upwards [P.norm_ae] with x hx
    rw [hx, rel]; ring
  have i1 : Integrable fun x => ‖f x‖ ^ (s + 1) - ‖toL2 P.φ x‖ ^ (s + 1) := hf.pow.sub h0
  have i2 : Integrable fun x => P.a x ^ (s - 1) * ‖f x‖ ^ 2 -
      P.a x ^ (s - 1) * ‖toL2 P.φ x‖ ^ 2 := n1.sub n3
  refine ⟨(i1.sub (i2.const_mul _)).congr e.symm, ?_⟩
  rw [Rl, integral_congr_ae e, integral_sub i1 (i2.const_mul _), integral_const_mul,
    integral_sub hf.pow h0, integral_sub n1 n3, ← n2, ← n4]
  rfl

theorem Rl_nonneg (hs : 1 < s) (f : L2 d) : 0 ≤ P.Rl f :=
  integral_nonneg fun x => rel_nonneg hs (norm_nonneg _) (P.a0 x)

end Prof

theorem Pw_mid {p : ℕ} {r s : ℝ} (hr : 1 < r) (hrs : r < s) {f : L2 d} (hf : InX p s f) :
    Pw (r + 1) f ≤ ‖f‖ ^ 2 + Pw (s + 1) f := by
  have h1 : Integrable fun x => ‖f x‖ ^ 2 + ‖f x‖ ^ (s + 1) := (integrable_norm_sq_L2 f).add hf.pow
  have h2 : Integrable fun x => ‖f x‖ ^ (r + 1) := by
    refine h1.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const _).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact mid_pow hr hrs (norm_nonneg _)
  calc Pw (r + 1) f ≤ ∫ x, (‖f x‖ ^ 2 + ‖f x‖ ^ (s + 1)) :=
        integral_mono h2 h1 fun x => mid_pow hr hrs (norm_nonneg _)
    _ = _ := by rw [integral_add (integrable_norm_sq_L2 f) hf.pow, ← SpectralConc.norm_sq_L2]; rfl

/-- First use of the energy inequality. -/
theorem first_bound {p : ℕ} {δ β γ r s T : ℝ} {v : ℝ → L2 d} (hr : 1 < r) (hrs : r < s)
    (hγ : 0 < γ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : |β| ≤ γ / (2 * (s + 1)))
    (h : WeakSol p δ β γ r s T v) {φ : L2 d} (hφ : InX p s φ) (h0 : v 0 = φ) :
    ∀ t ∈ Icc 0 T, δ / 2 * Kin p (v t) + γ / (2 * (s + 1)) * Pw (s + 1) (v t) ≤
      Kin p φ + γ * (2 * ‖φ‖ ^ 2 + 2 * Pw (s + 1) φ) := by
  intro t ht
  have h1 := h.energy t ht
  have h2 := h.mass t ht
  have hX := h.mem t ht
  rw [h0] at h1 h2
  rw [energy, energy] at h1
  have h3 := Pw_mid hr hrs hX
  have h4 := Pw_mid hr hrs hφ
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have p1 := Pw_nonneg (r + 1) (v t)
  have p2 := Pw_nonneg (r + 1) φ
  have p3 := Pw_nonneg (s + 1) (v t)
  have p4 := Pw_nonneg (s + 1) φ
  have p5 := Kin_nonneg p φ
  have p6 := sq_nonneg ‖φ‖
  obtain ⟨c, hc⟩ : ∃ c, c = γ / (2 * (s + 1)) := ⟨_, rfl⟩
  have hc2 : γ / (s + 1) = 2 * c := by rw [hc]; field_simp
  have hs2 : 2 < s + 1 := by linarith
  have hcγ : c ≤ γ / 4 := by
    rw [hc]; exact div_le_div_of_nonneg_left hγ.le (by norm_num) (by linarith)
  have hc0 : 0 < c := by rw [hc]; positivity
  have h6 : ∀ q : ℝ, 0 ≤ q → |β / (r + 1) * q| ≤ c * q := by
    intro q hq
    rw [abs_mul, abs_of_nonneg hq, abs_div, abs_of_pos (by linarith : 0 < r + 1)]
    refine mul_le_mul_of_nonneg_right ((div_le_self (abs_nonneg _) (by linarith)).trans ?_) hq
    rw [hc]; exact hβ
  have h7 := (abs_le.1 (h6 _ p1)).2
  have h8 := (abs_le.1 (h6 _ p2)).1
  rw [hc2] at h1
  rw [← hc]
  have h9 : c * Pw (r + 1) (v t) ≤ c * (‖φ‖ ^ 2 + Pw (s + 1) (v t)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have h10 : c * Pw (r + 1) φ ≤ c * (‖φ‖ ^ 2 + Pw (s + 1) φ) := mul_le_mul_of_nonneg_left h4 hc0.le
  have h11 : δ / 2 * Kin p φ ≤ Kin p φ := by nlinarith
  have h12 : c * (2 * ‖φ‖ ^ 2 + 3 * Pw (s + 1) φ) ≤ γ / 4 * (2 * ‖φ‖ ^ 2 + 3 * Pw (s + 1) φ) :=
    mul_le_mul_of_nonneg_right hcγ (by positivity)
  nlinarith [mul_nonneg hγ.le p6, mul_nonneg hγ.le p4]

theorem aux_sum {K X Y b x : ℝ} (hK : 0 ≤ K) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    K * x + X * x + b * Y ≤ (K + X + Y) * (x + b) := by
  nlinarith [mul_nonneg hK hb, mul_nonneg hX hb, mul_nonneg hY hx]

theorem aux_half {δ K x : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hx : 1 ≤ x) : δ / 2 * K ≤ K * (δ * x) := by
  nlinarith [mul_nonneg hδ hK, mul_le_mul_of_nonneg_left hx (mul_nonneg hδ hK)]

theorem aux_quarter {δ a κ : ℝ} (hδ : 0 ≤ δ) (ha : a ≤ 1 / 4) (hκ : 0 ≤ κ) :
    δ * (a * κ) ≤ δ * κ / 4 := by
  nlinarith [mul_le_mul_of_nonneg_right ha (mul_nonneg hδ hκ)]

theorem aux_neg {g x y : ℝ} (hg : 0 ≤ g) (h : |x| ≤ y) : -(g / 2 * x) ≤ g / 2 * y := by
  have := mul_le_mul_of_nonneg_left (neg_le.1 (abs_le.1 h).1) (by linarith : 0 ≤ g / 2)
  linarith

set_option maxHeartbeats 600000 in
/-- **Relative energy estimate.** -/
theorem relative_bound {p : ℕ} (hp : 1 ≤ p) {γ r s : ℝ} (hr : 1 < r) (hrs : r < s) (hγ : 0 < γ)
    (P : Prof d s) : ∃ C : ℝ, 0 < C ∧ ∀ (δ β T : ℝ) (v : ℝ → L2 d), 0 < δ → δ ≤ 1 →
      |β| ≤ γ / (2 * (s + 1)) → 1 ≤ T → WeakSol p δ β γ r s T v → v 0 = toL2 P.φ →
        ∀ t ∈ Icc 0 T, δ * Kin p (v t) + P.Rl (v t) ≤ C * (δ * T ^ (2 * p) + |β|) ∧
          Pw (s + 1) (v t) ≤ C := by
  have hs := hr.trans hrs
  obtain ⟨φ, hφ⟩ : ∃ φ : L2 d, φ = toL2 P.φ := ⟨_, rfl⟩
  have hφX : InX p s φ := hφ ▸ inX_toL2 p hs P.φ
  obtain ⟨C₁, hC₁, hcomm⟩ := im_form_le hp P.cψ P.real
  obtain ⟨E, hE⟩ : ∃ E, E = Kin p φ + γ * (2 * ‖φ‖ ^ 2 + 2 * Pw (s + 1) φ) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    have := Kin_nonneg p φ; have := Pw_nonneg (s + 1) φ; rw [hE]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * (s + 1) / γ * E := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨ε₀, hε₀, hε₁, hε₂⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ γ * C₁ * ε₀ ≤ 1 / 4 := by
    refine ⟨1 / (4 * (γ * C₁ + 1)), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; nlinarith [mul_nonneg hγ.le hC₁]
    · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [mul_nonneg hγ.le hC₁]
  obtain ⟨D, hD⟩ : ∃ D, D = (ε₀⁻¹) ^ (2 * p - 1) := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = ‖φ‖ ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ sq_nonneg _
  obtain ⟨A, hA⟩ : ∃ A, A = Kin p φ + γ * C₁ * D * M + (2 * M + L + Pw (s + 1) φ) := ⟨_, rfl⟩
  have hK0 := Kin_nonneg p φ
  have hP0 := Pw_nonneg (s + 1) φ
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨(4 + 2 * (s + 1) / γ) * (A + 1) + L, by positivity,
    fun δ β T v hδ hδ1 hβ hT h h0 t ht => ?_⟩
  rw [← hφ] at h0
  have hT0 : 0 < T := by linarith
  have hfb := first_bound hr hrs hγ hδ hδ1 hβ h hφX h0
  rw [← hE] at hfb
  have hPw : ∀ t ∈ Icc 0 T, Pw (s + 1) (v t) ≤ L := by
    intro t ht
    have h1 := hfb t ht
    have h2 := Kin_nonneg p (v t)
    have h3 : γ / (2 * (s + 1)) * Pw (s + 1) (v t) ≤ E := by
      have : 0 ≤ δ / 2 * Kin p (v t) := mul_nonneg (by linarith) h2
      linarith
    rw [hL]
    calc Pw (s + 1) (v t) = 2 * (s + 1) / γ * (γ / (2 * (s + 1)) * Pw (s + 1) (v t)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hKin : ∀ t ∈ Icc 0 T, Kin p (v t) ≤ 2 * E / δ := by
    intro t ht
    have h1 := hfb t ht
    have h2 : 0 ≤ γ / (2 * (s + 1)) * Pw (s + 1) (v t) :=
      mul_nonneg (by positivity) (Pw_nonneg _ _)
    rw [le_div_iff₀ hδ]; linarith
  have hmass : ∀ t ∈ Icc 0 T, ‖v t‖ ^ 2 ≤ M := by
    intro t ht
    have := h.mass t ht
    rw [h0] at this
    rw [hM]; exact pow_le_pow_left₀ (norm_nonneg _) this 2
  obtain ⟨B, hB⟩ : ∃ B, ∀ t ∈ Icc 0 T, v t ∈ Bd (d := d) p s B := by
    refine ⟨‖φ‖ + 2 * E / δ + L, fun t ht => ⟨h.mem t ht, ?_, ?_, ?_⟩⟩
    · have := h.mass t ht; rw [h0] at this
      have : 0 ≤ 2 * E / δ := by positivity
      linarith
    · have := hKin t ht; linarith [norm_nonneg φ]
    · have := hPw t ht
      have : 0 ≤ 2 * E / δ := by positivity
      linarith [norm_nonneg φ]
  -- the energy inequality in relative form, given any bound for the kinetic energy
  obtain ⟨e, he⟩ : ∃ e, e = δ * T ^ (2 * p) + |β| := ⟨_, rfl⟩
  have hTp : 1 ≤ T ^ (2 * p) := one_le_pow₀ hT
  have hestep : ∀ κ : ℝ, (∀ t ∈ Icc 0 T, Kin p (v t) ≤ κ) → ∀ t ∈ Icc 0 T,
      δ / 2 * Kin p (v t) + γ / (s + 1) * P.Rl (v t) ≤ A * e + δ * κ / 4 := by
    intro κ hκ t ht
    have hκ0 : 0 ≤ κ := (Kin_nonneg p _).trans (hκ 0 ⟨le_rfl, hT0.le⟩)
    obtain ⟨ε, hε⟩ : ∃ ε, ε = ε₀ / T := ⟨_, rfl⟩
    have hε0 : 0 < ε := by rw [hε]; positivity
    have hε1 : ε ≤ 1 := by rw [hε, div_le_one hT0]; linarith
    obtain ⟨J, hJ⟩ : ∃ J, J = C₁ * (ε * κ + (ε⁻¹) ^ (2 * p - 1) * M) := ⟨_, rfl⟩
    have hJ0 : 0 ≤ J := by rw [hJ]; positivity
    have hJb : ∀ t ∈ Icc 0 T, |(form p (v t) (mulS P.ψ (v t))).im| ≤ J := by
      intro t ht
      refine (hcomm (v t) ε hε0 hε1 (h.mem t ht).kin).trans ?_
      have := hκ t ht
      have := hmass t ht
      rw [hJ]; gcongr
    have hJT : T * J = C₁ * (ε₀ * κ) + C₁ * (D * T ^ (2 * p) * M) := by
      have e1 : T * ε = ε₀ := by rw [hε]; field_simp
      have e2 : T * (ε⁻¹) ^ (2 * p - 1) = D * T ^ (2 * p) := by
        rw [hε, inv_div, div_eq_mul_inv, mul_pow, hD]
        have : 2 * p = (2 * p - 1) + 1 := by omega
        rw [show T ^ (2 * p) = T ^ (2 * p - 1) * T by rw [← pow_succ, ← this]]
        ring
      calc T * J = C₁ * ((T * ε) * κ) + C₁ * ((T * (ε⁻¹) ^ (2 * p - 1)) * M) := by rw [hJ]; ring
        _ = _ := by rw [e1, e2]
    have hN : |Nw P.ψ (v t) - Nw P.ψ (v 0)| ≤ 2 * δ * (T * J) := by
      rcases ht.1.eq_or_lt with h1 | h1
      · rw [← h1, sub_self, abs_zero]; positivity
      · have := weighted_mass hr hrs (h.restrict ht.1 ht.2) h1
          (fun τ hτ => hB τ ⟨hτ.1, hτ.2.trans ht.2⟩) P.cψ P.real
          (fun τ hτ => hJb τ ⟨hτ.1, hτ.2.trans ht.2⟩)
        rw [abs_of_pos hδ] at this
        refine this.trans ?_
        calc 2 * δ * J * t ≤ 2 * δ * J * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
          _ = _ := by ring
    have hR := (P.rel_eq hs (h.mem t ht)).2
    have hen := h.energy t ht
    rw [h0] at hen hN
    rw [energy, energy] at hen
    rw [← hφ] at hR
    have b1 := Pw_mid hr hrs (h.mem t ht)
    have b2 := Pw_mid hr hrs hφX
    have b3 := hPw t ht
    have b4 := hmass t ht
    have b5 := Pw_nonneg (r + 1) (v t)
    have b6 := Pw_nonneg (r + 1) φ
    have hβr : ∀ q : ℝ, 0 ≤ q → |β / (r + 1) * q| ≤ |β| * q := by
      intro q hq
      rw [abs_mul, abs_of_nonneg hq, abs_div, abs_of_pos (by linarith : 0 < r + 1)]
      exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) (by linarith)) hq
    have b7 := (abs_le.1 (hβr _ b5)).2
    have b8 := (abs_le.1 (hβr _ b6)).1
    have b9 : |β| * (Pw (r + 1) (v t) + Pw (r + 1) φ) ≤ |β| * (2 * M + L + Pw (s + 1) φ) := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← hM] at b2; linarith
    have hs1 : 0 < s + 1 := by linarith
    have c1 : γ / (s + 1) * P.Rl (v t) = γ / (s + 1) * Pw (s + 1) (v t) - γ / (s + 1) * Pw (s + 1) φ -
        γ / 2 * (Nw P.ψ (v t) - Nw P.ψ φ) := by rw [hR]; field_simp
    have c2 : -(γ / 2 * (Nw P.ψ (v t) - Nw P.ψ φ)) ≤ γ / 2 * (2 * δ * (T * J)) :=
      aux_neg hγ.le hN
    have c3 : γ / 2 * (2 * δ * (T * J)) = δ * (γ * C₁ * ε₀ * κ) + γ * C₁ * D * M * (δ * T ^ (2 * p)) := by
      rw [hJT]; ring
    have c4 : δ * (γ * C₁ * ε₀ * κ) ≤ δ * κ / 4 := aux_quarter hδ.le hε₂ hκ0
    have c5 : δ / 2 * Kin p φ ≤ Kin p φ * (δ * T ^ (2 * p)) :=
      aux_half hδ.le hK0 hTp
    have c6 : Kin p φ * (δ * T ^ (2 * p)) + γ * C₁ * D * M * (δ * T ^ (2 * p)) +
        |β| * (2 * M + L + Pw (s + 1) φ) ≤ A * e := by
      have d1 : 0 ≤ δ * T ^ (2 * p) := by positivity
      have d2 := abs_nonneg β
      have d3 : 0 ≤ γ * C₁ * D * M := by positivity
      have d4 : 0 ≤ 2 * M + L + Pw (s + 1) φ := by positivity
      rw [hA, he]
      exact aux_sum hK0 d3 d4 d2 d1
    linarith
  -- absorption
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = sSup ((fun t => Kin p (v t)) '' Icc 0 T) := ⟨_, rfl⟩
  have hbdd : BddAbove ((fun t => Kin p (v t)) '' Icc 0 T) := by
    refine ⟨2 * E / δ, ?_⟩
    rintro _ ⟨t, ht, rfl⟩; exact hKin t ht
  have hκb : ∀ t ∈ Icc 0 T, Kin p (v t) ≤ κ := fun t ht => hκ ▸ le_csSup hbdd ⟨t, ht, rfl⟩
  have hstep := hestep κ hκb
  have hκle : δ * κ ≤ 4 * (A * e) := by
    have h1 : κ ≤ (2 * (A * e) + δ * κ / 2) / δ := by
      conv_lhs => rw [hκ]
      refine csSup_le ⟨_, 0, ⟨le_rfl, hT0.le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have h2 := hstep t ht
      have h3 : 0 ≤ γ / (s + 1) * P.Rl (v t) := mul_nonneg (by positivity) (P.Rl_nonneg hs _)
      simp only
      rw [le_div_iff₀ hδ]; linarith
    rw [le_div_iff₀ hδ] at h1
    linarith
  have h1 := hstep t ht
  have h2 : 0 ≤ γ / (s + 1) * P.Rl (v t) := mul_nonneg (by positivity) (P.Rl_nonneg hs _)
  have h3 := Kin_nonneg p (v t)
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hAe : 0 ≤ A * e := mul_nonneg hA0 he0
  have h4 : δ * Kin p (v t) ≤ 4 * (A * e) := by linarith
  have h5 : P.Rl (v t) ≤ 2 * (s + 1) / γ * (A * e) := by
    have h6 : γ / (s + 1) * P.Rl (v t) ≤ 2 * (A * e) := by
      have : 0 ≤ δ / 2 * Kin p (v t) := mul_nonneg (by linarith) h3
      linarith
    calc P.Rl (v t) = (s + 1) / γ * (γ / (s + 1) * P.Rl (v t)) := by field_simp
      _ ≤ (s + 1) / γ * (2 * (A * e)) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  rw [← he]
  refine ⟨?_, ?_⟩
  · have h7 : (4 + 2 * (s + 1) / γ) * (A * e) ≤ ((4 + 2 * (s + 1) / γ) * (A + 1) + L) * e := by
      have h8 : 0 ≤ (4 + 2 * (s + 1) / γ) * e := by positivity
      have h9 := mul_nonneg hL0 he0
      calc _ ≤ (4 + 2 * (s + 1) / γ) * (A * e) + ((4 + 2 * (s + 1) / γ) * e + L * e) := by linarith
        _ = _ := by ring
    linarith
  · have h8 : 0 ≤ (4 + 2 * (s + 1) / γ) * (A + 1) := by positivity
    linarith [hPw t ht]

end ReyesMath.GC03
