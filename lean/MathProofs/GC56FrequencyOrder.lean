import MathProofs.GC17NonUnique
import MathProofs.GC16ShellBinding

/-! Frequency ordering for constrained ground states. The mass interval
is uniform in the shell parameter. No regular branch is assumed. -/

open Filter Topology Set MeasureTheory
namespace ReyesMath.GC56
open Sobolev Sobolev.H2 StrictBinding GC06SpectralMerging GC16AllMass GC16Shell GC37
open GC17 GC17Rot GC17Small GC17Radial GC16Tube

variable {β γ k : ℝ}

/-- The closed mass window is independent of k. -/
noncomputable def ceilingMass (β γ : ℝ) : ℝ := 2 * β / (γ * sigmaShell β γ)

theorem ceilingMass_pos (hβ : 0 < β) (hγ : 0 < γ) : 0 < ceilingMass β γ :=
  div_pos (by positivity) (mul_pos hγ (sigmaShell_pos hβ hγ))

/-- The remainder of the amplitude polynomial has a strict sign for every
distinct pair in the window, even for arbitrarily large mass ratios. -/
theorem shell_tangent (hβ : 0 < β) (hγ : 0 < γ) {U : H2 2} (hU : IsMinimizer β γ k U)
    (hu : M U ≤ ceilingMass β γ) {m : ℝ} (hm : 0 < m)
    (hm' : m ≤ ceilingMass β γ) (hne : m ≠ M U) :
    Imin β γ k m < Imin β γ k (M U) + multiplier β γ k U * (m - M U) := by
  obtain ⟨hM, hE⟩ := hU
  have hneg := (NegativeEnergy.negative_constrained_energy (k := k) hβ hγ hM).2
  rw [← hE] at hneg
  have hs := sigmaShell_pos hβ hγ
  have hp := mul_pos hγ hs
  have hsum : m + 2 * M U < 3 * ceilingMass β γ := by
    rcases lt_or_gt_of_ne hne with h | h <;> linarith
  have hcap : (m + 2 * M U) * (γ * sigmaShell β γ) < 6 * β := by
    have h := mul_lt_mul_of_pos_right hsum hp
    rw [mul_assoc, show ceilingMass β γ * (γ * sigmaShell β γ) = 2 * β from
      div_mul_cancel₀ _ hp.ne'] at h
    linarith
  have hQ := Q_pos U hM
  have hS := S_le_of_negative hβ hγ U hneg
  obtain ⟨t, ht⟩ : ∃ t, t = m / M U := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have hmt : m = t * M U := by rw [ht]; field_simp
  have ht1 : t ≠ 1 := fun h => hne (by rw [hmt, h, one_mul])
  obtain ⟨V, hVm, hVe⟩ := exists_scaled (β := β) (γ := γ) (k := k) U ht0.le
  change energy β γ k V = amp β γ k U t at hVe
  have hi := Imin_le_energy (β := β) (k := k) hγ hVm
  rw [hVe, ← hmt] at hi
  have hlam : multiplier β γ k U * (m - M U) = (t - 1) * (T k U - β * Q U + γ * S U) := by
    unfold multiplier
    rw [hmt]
    field_simp
  have key : amp β γ k U t = energy β γ k U + (t - 1) * (T k U - β * Q U + γ * S U) +
      (t - 1) ^ 2 * (-(β / 2) * Q U + γ / 3 * (t + 2) * S U) := by
    rw [← amp_one]
    unfold amp
    ring
  have h6 : γ / 3 * (t + 2) * S U < β / 2 * Q U := by
    have hcoef : γ / 3 * (t + 2) * (sigmaShell β γ / 4 * M U) < β / 2 := by
      rw [hmt] at hcap
      nlinarith only [hcap]
    have hh := mul_le_mul_of_nonneg_left hS (show 0 ≤ γ / 3 * (t + 2) by positivity)
    exact hh.trans_lt (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hcoef hQ)
  have h7 : 0 < (t - 1) ^ 2 := by
    have := sub_ne_zero.2 ht1
    positivity
  have h8 : (t - 1) ^ 2 * (-(β / 2) * Q U + γ / 3 * (t + 2) * S U) < 0 :=
    mul_neg_of_pos_of_neg h7 (by linarith)
  rw [hlam, ← hE]
  linarith


theorem ordered (hβ : 0 < β) (hγ : 0 < γ) {U V : H2 2}
    (hU : IsMinimizer β γ k U) (hV : IsMinimizer β γ k V)
    (hlt : M U < M V) (hv : M V ≤ ceilingMass β γ) :
    multiplier β γ k V < multiplier β γ k U := by
  have h1 := shell_tangent hβ hγ hU (hlt.le.trans hv) hV.1 hv hlt.ne'
  have h2 := shell_tangent hβ hγ hV hv hU.1 (hlt.le.trans hv) hlt.ne
  nlinarith

theorem strict_chord (hβ : 0 < β) (hγ : 0 < γ) {a b m : ℝ}
    (ha : 0 < a) (ham : a < m) (hmb : m < b) (hb : b ≤ ceilingMass β γ) :
    (b - m) * Imin β γ k a + (m - a) * Imin β γ k b < (b - a) * Imin β γ k m := by
  have hm := ha.trans ham
  obtain ⟨U, hM, hE⟩ := minimizer_exists_all hβ hγ k hm
  have hU : IsMinimizer β γ k U := ⟨by rwa [hM], by rw [hM]; exact hE⟩
  have hu : M U ≤ ceilingMass β γ := hM.le.trans (hmb.le.trans hb)
  have h1 := shell_tangent hβ hγ hU hu ha (ham.le.trans (hmb.le.trans hb)) (by rw [hM]; exact ham.ne)
  have h2 := shell_tangent hβ hγ hU hu (hm.trans hmb) hb (by rw [hM]; exact hmb.ne')
  rw [hM] at h1 h2
  nlinarith only [mul_lt_mul_of_pos_left h1 (sub_pos.mpr hmb),
    mul_lt_mul_of_pos_left h2 (sub_pos.mpr ham)]

/-- Subtracting a universal cubic gives a strict supporting line at every
positive mass, for every minimizer. No differentiability of I is used. -/
noncomputable def corrected (β γ k m : ℝ) := Imin β γ k m - β ^ 2 / 64 * m ^ 3

noncomputable def slope (β γ k : ℝ) (U : H2 2) :=
  multiplier β γ k U - 3 * (β ^ 2 / 64) * (M U) ^ 2

theorem global_tangent (hβ : 0 < β) (hγ : 0 < γ) {U : H2 2}
    (hU : IsMinimizer β γ k U) {m : ℝ} (hm : 0 < m) (hne : m ≠ M U) :
    corrected β γ k m < corrected β γ k (M U) + slope β γ k U * (m - M U) := by
  obtain ⟨hM, hE⟩ := hU
  have hneg := (NegativeEnergy.negative_constrained_energy (k := k) hβ hγ hM).2
  rw [← hE] at hneg
  have hQ := Q_le_of_ae_bound U (ae_bound_of_negative hβ hγ U hneg)
  have hs := sigmaShell_pos hβ hγ
  have hS := (S_le_of_negative hβ hγ U hneg).trans
    (mul_le_mul_of_nonneg_left hQ (by positivity))
  have hsig : γ / 3 * (sigmaShell β γ / 4) ^ 2 = β ^ 2 / 64 := by
    unfold sigmaShell
    rw [div_pow, mul_pow, Real.sq_sqrt (bulk_pos hβ hγ).le]
    unfold bulk
    field_simp <;> ring
  have hsext : γ / 3 * S U ≤ β ^ 2 / 64 * M U ^ 3 := by
    rw [← hsig]
    nlinarith only [mul_le_mul_of_nonneg_left hS (show 0 ≤ γ / 3 by positivity)]
  obtain ⟨t, ht⟩ : ∃ t, t = m / M U := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have hmt : m = t * M U := by rw [ht]; field_simp
  have ht1 : t ≠ 1 := fun h => hne (by rw [hmt, h, one_mul])
  obtain ⟨V, hVm, hVe⟩ := exists_scaled (β := β) (γ := γ) (k := k) U ht0.le
  change energy β γ k V = amp β γ k U t at hVe
  have hi := Imin_le_energy (β := β) (k := k) hγ hVm
  rw [hVe, ← hmt] at hi
  have hlam : multiplier β γ k U * (m - M U) = (t - 1) * (T k U - β * Q U + γ * S U) := by
    unfold multiplier
    rw [hmt]
    field_simp
  have key : amp β γ k U t = energy β γ k U + (t - 1) * (T k U - β * Q U + γ * S U) +
      (t - 1) ^ 2 * (-(β / 2) * Q U + γ / 3 * (t + 2) * S U) := by
    rw [← amp_one]
    unfold amp
    ring
  have ht1sq := sq_pos_of_ne_zero (sub_ne_zero.mpr ht1)
  have hgap : (t - 1) ^ 2 * (-(β / 2) * Q U + γ / 3 * (t + 2) * S U) <
      (t - 1) ^ 2 * ((t + 2) * (β ^ 2 / 64 * M U ^ 3)) := by
    apply mul_lt_mul_of_pos_left _ ht1sq
    nlinarith only [mul_le_mul_of_nonneg_left hsext (show 0 ≤ t + 2 by positivity),
      mul_pos hβ (Q_pos U hM)]
  have hid : (t - 1) ^ 2 * ((t + 2) * (β ^ 2 / 64 * M U ^ 3)) =
      β ^ 2 / 64 * (m ^ 3 - M U ^ 3 - 3 * M U ^ 2 * (m - M U)) := by
    rw [hmt]
    ring
  unfold corrected slope
  nlinarith only [hi, key, hE, hlam, hid, hgap]

theorem global_order (hβ : 0 < β) (hγ : 0 < γ) {U V : H2 2}
    (hU : IsMinimizer β γ k U) (hV : IsMinimizer β γ k V) (hlt : M U < M V) :
    slope β γ k V < slope β γ k U := by
  have h1 := global_tangent hβ hγ hU hV.1 hlt.ne'
  have h2 := global_tangent hβ hγ hV hU.1 hlt.ne
  nlinarith

theorem global_strict_chord (hβ : 0 < β) (hγ : 0 < γ) {a b m : ℝ}
    (ha : 0 < a) (ham : a < m) (hmb : m < b) :
    (b - m) * corrected β γ k a + (m - a) * corrected β γ k b <
      (b - a) * corrected β γ k m := by
  have hm := ha.trans ham
  obtain ⟨U, hM, hE⟩ := minimizer_exists_all hβ hγ k hm
  have hU : IsMinimizer β γ k U := ⟨by rwa [hM], by rw [hM]; exact hE⟩
  have h1 := global_tangent hβ hγ hU ha (by rw [hM]; exact ham.ne)
  have h2 := global_tangent hβ hγ hU (hm.trans hmb) (by rw [hM]; exact hmb.ne')
  rw [hM] at h1 h2
  nlinarith only [mul_lt_mul_of_pos_left h1 (sub_pos.mpr hmb),
    mul_lt_mul_of_pos_left h2 (sub_pos.mpr ham)]

/-- A mass is exceptional if two of its minimizing profiles have
different frequencies. This concerns the scalar frequency, not the profile. -/
def exceptional (β γ k : ℝ) : Set ℝ :=
  {m | ∃ U V : H2 2,
    IsMinimizer β γ k U ∧ IsMinimizer β γ k V ∧ M U = m ∧ M V = m ∧
    multiplier β γ k U < multiplier β γ k V}

theorem countable_exceptional (hβ : 0 < β) (hγ : 0 < γ) (k : ℝ) :
    (exceptional β γ k).Countable := by
  have pick : ∀ m : exceptional β γ k, ∃ q : ℚ, ∃ U V : H2 2,
      IsMinimizer β γ k U ∧ IsMinimizer β γ k V ∧ M U = m.val ∧ M V = m.val ∧
      slope β γ k U < (q : ℝ) ∧ (q : ℝ) < slope β γ k V := by
    intro m
    obtain ⟨U,V,hu,hv,hm,hn,hlt⟩ := m.property
    obtain ⟨q,h1,h2⟩ := exists_rat_btwn (show slope β γ k U < slope β γ k V by
      unfold slope; rw [hm, hn]; exact sub_lt_sub_right hlt _)
    exact ⟨q,U,V,hu,hv,hm,hn,h1,h2⟩
  choose q hq using pick
  have anti : ∀ a b : exceptional β γ k, a.val < b.val → (q b : ℝ) < (q a : ℝ) := by
    intro a b hab
    obtain ⟨U,_,hu,_,hm,_,hl,_⟩ := hq a
    obtain ⟨_,V,_,hv,_,hn,_,hr⟩ := hq b
    exact hr.trans ((global_order hβ hγ hu hv (by rwa [hm, hn])).trans hl)
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := q)
  intro a b he
  rcases lt_trichotomy a.val b.val with h | h | h
  · have hh := anti a b h
    rw [he] at hh
    exact (lt_irrefl _ hh).elim
  · exact Subtype.ext h
  · have hh := anti b a h
    rw [he] at hh
    exact (lt_irrefl _ hh).elim

theorem rotation_frequency (a : ℝ) (U : H2 2) :
    multiplier β γ k (rotU a U) = multiplier β γ k U := by
  unfold multiplier
  rw [T_rotU, M_rotU]
  unfold Q S
  rw [integral_rotU, integral_rotU]

/-- Every sufficiently light minimizing standing wave has an inequivalent
partner at exactly the same frequency and mass. -/
theorem partner_at_frequency (hβ : 0 < β) (hγ : 0 < γ) (hk : k ≠ 0) :
    ∃ m₀ > 0, ∀ U : H2 2, IsMinimizer β γ k U → M U < m₀ →
      ∃ V : H2 2, IsMinimizer β γ k V ∧ M V = M U ∧
        multiplier β γ k V = multiplier β γ k U ∧ ¬ PhaseTranslationEquiv U V := by
  obtain ⟨m₀, hm₀, h⟩ := small_mass_not_radial hβ hγ hk
  refine ⟨m₀, hm₀, ?_⟩
  intro U hU hmlt
  have hnr := h U hU hmlt
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ¬ ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), mF U (rotE a ξ) = mF U ξ := by
    by_contra hcon
    push_neg at hcon
    exact hnr hcon
  refine ⟨rotU a U, isMinimizer_rotU hU a, M_rotU a U, rotation_frequency a U, ?_⟩
  rintro ⟨c, hc, y, hV⟩
  apply ha
  have h1 := mF_rotU a U
  rw [hV] at h1
  filter_upwards [h1, mF_equiv hc y U] with ξ h2 h3
  rw [← h2, h3]

/-- On a punctured interval of masses, except for a countable set, there
is a single minimizing frequency but at least two different orbits. -/
theorem unique_frequency_multiple_orbits (hβ : 0 < β) (hγ : 0 < γ) (hk : k ≠ 0) :
    ∃ m₀ > 0, ∃ E : Set ℝ, E.Countable ∧ ∀ m : ℝ, 0 < m → m < m₀ → m ∉ E →
      ∃ ω : ℝ, ω < 0 ∧
        (∀ W : H2 2, IsMinimizer β γ k W → M W = m → multiplier β γ k W = ω) ∧
        ∃ U V : H2 2, IsMinimizer β γ k U ∧ IsMinimizer β γ k V ∧
          M U = m ∧ M V = m ∧ ¬ PhaseTranslationEquiv U V := by
  obtain ⟨b,hb,hpair⟩ := partner_at_frequency hβ hγ hk
  refine ⟨b, hb,
    exceptional β γ k, countable_exceptional hβ hγ k, ?_⟩
  intro m hm hlt hout
  obtain ⟨U,hM,hE⟩ := minimizer_exists_all hβ hγ k hm
  have hU : IsMinimizer β γ k U := ⟨by rwa [hM], by rw [hM]; exact hE⟩
  obtain ⟨V,hV,hMV,_,hne⟩ := hpair U hU (hM.trans_lt hlt)
  refine ⟨_, multiplier_neg_all hβ hγ hU, ?_, U,V,hU,hV,hM,hMV.trans hM,hne⟩
  intro W hW hMW
  by_contra hn
  apply hout
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨W,U,hW,hU,hMW,hM,h⟩
  · exact ⟨U,W,hU,hW,hM,hMW,h⟩

end ReyesMath.GC56

#print axioms ReyesMath.GC56.ceilingMass_pos
#print axioms ReyesMath.GC56.shell_tangent
#print axioms ReyesMath.GC56.ordered
#print axioms ReyesMath.GC56.strict_chord
#print axioms ReyesMath.GC56.global_tangent
#print axioms ReyesMath.GC56.global_order
#print axioms ReyesMath.GC56.global_strict_chord
#print axioms ReyesMath.GC56.countable_exceptional
#print axioms ReyesMath.GC56.rotation_frequency
#print axioms ReyesMath.GC56.partner_at_frequency
#print axioms ReyesMath.GC56.unique_frequency_multiple_orbits
