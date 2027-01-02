import MathProofs.GC06Classification
import MathProofs.GC08Freedom
import MathProofs.GC13BandTransfer
import MathProofs.GC14Localization
import MathProofs.GC16AllMass
import MathProofs.GC17NonUnique
import MathProofs.GC21Classification
import MathProofs.GC23MinimalOrder
import MathProofs.GC24Constraints
import MathProofs.GC25Parent
import MathProofs.GC26Capstone
import MathProofs.GC27Minimal
import MathProofs.GC37Spectrum
import MathProofs.GC38Winding
import MathProofs.GC46VerifiedEvolution
import MathProofs.GC29Holder
import MathProofs.GC30Isospectral
import MathProofs.GC48Semigroup
import MathProofs.GC47ConcentrationCompactness
import MathProofs.GC12FloquetGap
import MathProofs.GC09Topology
import MathProofs.GC22Classification
import MathProofs.GC10Classification
import MathProofs.GC55Universality
import MathProofs.GC41Undecidable
import MathProofs.GC18StrongShell
import MathProofs.GC134Asymptotics
import MathProofs.GC134Confine
import MathProofs.GC134Growth
import MathProofs.GC03Loss
import MathProofs.GC03Global
import MathProofs.GC03Sobolev
import MathProofs.GC03Sharp
import MathProofs.GC03Classify
import MathProofs.GC03Full
import MathProofs.FourierLeakageWellPosed

/-!
Axiom audit of the theorems that answer whole GC problems.  The command checks that every listed
name is a theorem and prints the union of the axioms they depend on.
Run: `lake env lean scripts_audit/ProblemCapstoneAudit.lean`, and check the output with
`scripts_audit/check_problem_capstones.py`, which holds the list of required theorems.
-/

open Lean Elab Command

elab "#audit_capstones " roots:ident* : command => do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut out := m!""
  for root in roots do
    let some (.thmInfo _) := env.find? root.getId | throwErrorAt root "not a theorem"
    state := ((CollectAxioms.collect root.getId).run env |>.run state).2
    out := out ++ m!"ROOT {root.getId}\n"
  logInfo (out ++ m!"axioms: {state.axioms.toList}")

#audit_capstones
  ReyesMath.GC16AllMass.no_equality_pair
  ReyesMath.GC16AllMass.strict_binding_all
  ReyesMath.GC16AllMass.minimizer_exists_all
  ReyesMath.GC16AllMass.compactness_all
  ReyesMath.GC16AllMass.set_stability_all
  ReyesMath.GC06Classification.strict_binding_masses
  ReyesMath.GC06Classification.minimizing_precompact
  ReyesMath.GC06Classification.compact_masses
  ReyesMath.GC06Classification.no_convergent_subsequence_iff
  ReyesMath.GC06Classification.escaping_minimizing_sequence
  ReyesMath.GC06Classification.attained_masses
  ReyesMath.GC06Classification.parameter_classification
  ReyesMath.GC06Classification.outcomes_constant
  ReyesMath.GC06Classification.Imin_normal_form
  ReyesMath.GC37.standing_wave
  ReyesMath.GC37.multiplier_neg_all
  ReyesMath.GC37.minimizer_masses
  ReyesMath.GC37.frequencies_accumulate
  ReyesMath.GC37.frequencies_infinite
  ReyesMath.GC46.verified_evolution
  ReyesMath.GC17.two_inequivalent_minimizers
  ReyesMath.GC17.uniqueness_fails
  ReyesMath.GC17.not_radial
  ReyesMath.GC17.no_radial_phase_below
  ReyesMath.GC13.no_universal_bound
  ReyesMath.GC13.no_universal_bound_T2
  ReyesMath.GC14.fourier_eq_zero
  ReyesMath.GC14.eq_zero_of_bounded_spectrum
  ReyesMath.GC14.annulus_classification
  ReyesMath.GC38.winding_conserved
  ReyesMath.GC38.winding_changes
  ReyesMath.GC26.gc26_model
  ReyesMath.GC26.gc26_rank
  ReyesMath.GC27.gc27_minimal
  ReyesMath.GC08.Classification.classification
  ReyesMath.GC08.Classification.vanish_iff
  ReyesMath.GC08.Classification.not_unique
  ReyesMath.GC08.Classification.family_injective
  ReyesMath.GC08.Classification.unique_of_phase_response
  ReyesMath.GC08.Classification.phase_response_irredundant
  ReyesMath.GC08.Classification.real_normalization_irredundant
  ReyesMath.GC21.energy_unbounded
  ReyesMath.GC21.fourth_order_iff
  ReyesMath.GC21.gc21
  ReyesMath.GC21.gc21_polynomial
  ReyesMath.GC23.minimal_order
  ReyesMath.GC23.order_one
  ReyesMath.GC23.minimal_order_branch
  ReyesMath.GC24.auxiliary_solution
  ReyesMath.GC24.legendre_bijective
  ReyesMath.GC24.legendre_transform₁
  ReyesMath.GC24.primary_constraints
  ReyesMath.GC24.legendre_transform₂
  ReyesMath.GC24.bracket_constraints
  ReyesMath.GC24.multipliers_unique
  ReyesMath.GC24.hamiltonian₁_unbounded
  ReyesMath.GC24.hamiltonian₂_unbounded
  ReyesMath.GC25.masses_finite
  ReyesMath.GC25.no_quartic
  ReyesMath.GC25.parent_lorentz
  ReyesMath.GC25.parent_expansion
  ReyesMath.GC25.quad_wave
  ReyesMath.GC25.parent_modes
  ReyesMath.GC25.parent_energy
  ReyesMath.GC25.unstable_of_negative
  ReyesMath.GC25.gc25
  ReyesMath.GC37.frequencies_not_discrete
  ReyesMath.GC29.gc29
  ReyesMath.GC30.gc30
  ReyesMath.GC48.gc48
  ReyesMath.GC47.gc47
  ReyesMath.GC12.gap_persists
  ReyesMath.GC12.bloch_wave
  ReyesMath.GC12.gc12
  ReyesMath.GC09.gc09
  ReyesMath.GC22.gc22
  ReyesMath.GC22.gc22_on
  ReyesMath.GC22.gc22_petrowsky
  ReyesMath.GC22.gc22_degenerate
  ReyesMath.GC10.gc10
  ReyesMath.GC55.gc55
  ReyesMath.GC55.exponent_injective
  ReyesMath.GC55.exists_optimizer
  ReyesMath.GC41.gc41
  ReyesMath.GC41.reduction
  ReyesMath.GC41.stable_iff
  ReyesMath.MRDP.mrdp
  ReyesMath.GC18.strong_shell
  ReyesMath.GC18.radial_lower
  ReyesMath.GC18.droplet_upper
  ReyesMath.GC134.excess_bounds
  ReyesMath.GC134.amplitude
  ReyesMath.GC134.multiplier_asymp
  ReyesMath.GC134.radius_lower
  ReyesMath.GC134.concentration
  ReyesMath.GC134.confinement
  ReyesMath.GC134.radii_finite
  ReyesMath.GC134.growth
  ReyesMath.GC03.loss_of_regularity
  ReyesMath.GC03.norm_inflation
  ReyesMath.GC03.no_energy_space_bound
  ReyesMath.GC03.exists_global
  ReyesMath.GC03.sobolev
  ReyesMath.GC03.sobolev_real
  ReyesMath.GC03.sharp_classification
  ReyesMath.GC03.supercritical_solutions
  ReyesMath.GC03.apriori_bound
  ReyesMath.GC03.every_datum_global
  ReyesMath.GC03.generic_high
  ReyesMath.GC03.generic_low
  ReyesMath.GC03.generic_Hp
  ReyesMath.GC03.generic_trace
  ReyesMath.GC03.classification
  ReyesMath.GC03.full_classification
  ReyesMath.GC03.generic_Lq
  ReyesMath.GC03.generic_trace_Lq
  ReyesMath.GC03.every_datum_Lq
  ReyesMath.GC03.classification_bounded
  ReyesMath.GC03.classification_schrodinger
  ReyesMath.GC03.dense_data
  ReyesMath.GC03.single_datum_loss
  ReyesMath.FourierLeakage.classification
