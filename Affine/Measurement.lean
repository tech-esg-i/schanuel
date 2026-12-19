module

public import Affine.Estimates
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Contradiction
public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Rigidity
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Generation
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Separation
public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Packing
public import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.DegreeSum

public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Codimension
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Length
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Profile
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Rank
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.TwoStep
public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Evaluation
public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Matching
public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Transport

public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Diagrams
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Moment
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Weights
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Center
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Mass
public import OAI.NumberTheory.Transcendence.Schanuel.Osculation.IntegralDiagram

@[expose] public section

/-! Only the existence of measurement systems remains as an input here. -/
namespace Schanuel.Measurement
open OAI.NumberTheory.Transcendence.Schanuel

theorem at_rate (power : Specialization.AtRate) : Specialization.FixedBudget :=
  @Specialization.fixed_budget
    (@StateSpace.Proof.proveCalculus)
    (@Flags.Generation.of_estimates (@Holonomy.ScalarRigidity.of_estimates))
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@MomentPacking.PackingBound.of_estimates)
    power

theorem budget (power : Specialization.SystemExistence) : Specialization.UniformBudget :=
  @Specialization.uniform_budget
    (@StateSpace.Proof.proveCalculus)
    (@Flags.Generation.of_estimates (@Holonomy.ScalarRigidity.of_estimates))
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@MomentPacking.PackingBound.of_estimates)
    power

theorem of_budget (h : Specialization.UniformBudget) : ArithmeticPlane.NoApproxData :=
  Specialization.exclude_of_budget h

theorem exclusion (power : Specialization.SystemExistence) : ArithmeticPlane.NoApproxData :=
  of_budget (budget power)

theorem both (power : Specialization.SystemExistence) :
    SchanuelStatement ∧ DifferentialStatement :=
  Estimates.both (exclusion power)

end Schanuel.Measurement
#print axioms Schanuel.Measurement.exclusion
#print axioms Schanuel.Measurement.both
#print axioms Schanuel.Measurement.budget
#print axioms Schanuel.Measurement.of_budget
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Flags.Generation.of_estimates
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Flags.assemble
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Flags.levels
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Flags.logFrame_weighs
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Certificate.length_lt
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Focus.center_linear
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Focus.center_near
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Focus.from_lower
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Focus.pull_graded
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Focus.split_momentMap
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.Rate.initial
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.adapt
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.arrow_of_mem
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.certificateOfExcess
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.count
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.degree_mass
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.frame_back
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.frame_forward
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.induce
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.jet_lower
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.jet_width
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.layer_cake
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.map_step
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.missed_ge
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.native_base
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.native_pull
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.near_affine
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.over_budget
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.over_three
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.pay_rate
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.preimage_step
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.price_graded
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.real_mass
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.shiftCount
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.simultaneous
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.step_codim
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.tame_graded
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.terminal_le
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.total_ge
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Osculation.FiniteTests.exists_diagram
#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.sub_log_small
#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.length_of_section
#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.divide_int
#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.lift_bits
#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.section_iAct
#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.divide_bits
#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.divide_digits
#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.sample_inverse
#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.sampleCost_sub
#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.sampleCost_rate
#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.PackingBound.of_estimates
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.plane_budget
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.uniform_budget
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.exclude_of_budget
#print axioms Schanuel.Measurement.at_rate
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.from_schedule
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.fixed_budget
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.FixedBudget.uniform
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.AtRate.forget
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.choose_width
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.separate
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.slice_count
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.columns
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.column_count
