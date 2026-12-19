module

public import Affine.Targets
public import ArithmeticAssembly
public import Affine.SingleTest
public import Affine.Terminal
public import Affine.FlatEnd
public import Affine.AuxEnd
public import Affine.AnalyticComparison
public import Affine.SharpFamily

public section
namespace Schanuel.Affine
open OAI.NumberTheory.Transcendence.Schanuel
open KaehlerDifferential

/-- A uniform multiplier from the auxiliary simplex. -/
theorem via_aux : Conjecture := AuxEnd.statement

theorem aux_differential : DifferentialStatement := AuxEnd.differential

/-- Flat comparison at the same terminal parameters. -/
theorem via_flat : Conjecture := FlatEnd.statement

theorem flat_differential : DifferentialStatement := FlatEnd.differential

/-- Graded comparison using one terminal jet. -/
theorem via_terminal : Conjecture := Terminal.statement

theorem terminal_differential : DifferentialStatement := Terminal.differential

theorem systems : Specialization.SystemExistence :=
  Specialization.SystemExistence.holds

/-- Arithmetic estimate with a change of polynomial degree. -/
theorem quotient_budget : Sheet.UniformCut :=
  Sheet.full_quotient Specialization.AtRate.holds

/-- Any one of the original families, without passing to a chosen subsequence. -/
theorem original71 : Sheet.Paper.Original71 := Sheet.Paper.full quotient_budget

/-- In the selected-point formulation the supplied exponent is unchanged. -/
theorem selected71 : Sheet.Paper.Selected71 := Sheet.Paper.transfer_exact

/-- The same initial tuple and a prescribed moving endpoint. -/
theorem marked71 : Sheet.Paper.Marked71 := Sheet.Paper.mark original71

/-- A stronger estimate from the explicit joint local-ideal identification. -/
theorem sharp71 : Sheet.Paper.Sharp71 := Sheet.Paper.sharpen quotient_budget

/-- One sequence handles all fixed tests and conjugates. -/
theorem receiving_mean : Sheet.ReceivingBound := Sheet.receiving quotient_budget

/-- The arbitrary-point estimate for families with the stated geometric data. -/
theorem proposition71 : Sheet.Upper71 := Sheet.transfer quotient_budget

/-- Continuous test families on connected sheets, under the stated gap and refinement. -/
theorem connected71 : Sheet.Connected71 := Sheet.connected proposition71

/-- The ordinary tail estimate for the original arithmetic samples and their conjugates. -/
theorem packet71 : Sheet.Packet71 := Sheet.packet quotient_budget

/-- It is enough to match the original generating coordinates at one point. -/
theorem coordinate71 : Sheet.Coordinate71 := Sheet.coordinates packet71

/-- Every point of the constructed fine sheets, in normalized jet coordinates. -/
theorem fine71 : Sheet.Fine71 := Sheet.fine quotient_budget

/-- Additional integrated proof via the diagonal case of the stronger bound. -/
theorem via_quotient : SchanuelStatement ∧ DifferentialStatement :=
  Estimates.both (Measurement.of_budget
    (Specialization.FixedBudget.uniform (Sheet.recover quotient_budget)))

/-- Full analytic orders on the same planes as the arithmetic packets. -/
theorem matched71 : Sheet.Matched71 := Sheet.matched quotient_budget

theorem analytic71 : Sheet.Analytic71 := Sheet.analytic matched71

/-- The scalar-order comparison and the finite obstruction are sufficient.
The arithmetic assembly enters only through analytic71. -/
theorem via_analytic : SchanuelStatement ∧ DifferentialStatement :=
  MovingEnd.both (Sheet.analytic_exclusion analytic71)

/-- Shorter route with the same two degrees. -/
theorem via_finite : SchanuelStatement ∧ DifferentialStatement :=
  MovingEnd.both (Sheet.no_moving matched71)

/-- Direct elimination of any rank drop with a marked period. -/
theorem period_lower {n : ℕ} (z : Fin n → ℂ) (h : LinearIndependent ℚ (periodTuple z)) :
    ((n+1:ℕ):Cardinal) ≤ Algebra.trdeg ℚ (generatedField (periodTuple z)) := by
  by_contra! drop
  obtain ⟨r,_,_,K,y,w,adv⟩ := MovingEnd.from_drop z h drop
  exact Sheet.analytic_exclusion analytic71 (Fin r) K y w adv

theorem analytic_statement : Conjecture := via_analytic.1

theorem via_single : Conjecture := SingleTest.statement

theorem fixed_budget : Specialization.FixedBudget :=
  Measurement.at_rate Specialization.AtRate.holds

theorem arithmetic_budget : Specialization.UniformBudget :=
  Specialization.FixedBudget.uniform fixed_budget

theorem schanuel : SchanuelStatement :=
  (Estimates.both (Measurement.of_budget arithmetic_budget)).1

theorem differential : DifferentialStatement :=
  (Estimates.both (Measurement.of_budget arithmetic_budget)).2

theorem independent_tuple (n : ℕ) (z : Fin n → ℂ) (hz : LinearIndependent ℚ z) :
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) :=
  schanuel n z hz

theorem universal_differentials (n : ℕ) (z : Fin n → ℂ) (hz : LinearIndependent ℚ z) :
    LinearIndependent ℂ (fun i =>
      D ℚ ℂ (z i) - (Complex.exp (z i))⁻¹ • D ℚ ℂ (Complex.exp (z i))) :=
  differential n z hz

theorem rank_bound {n : ℕ} (z : Fin n → ℂ) :
    Module.rank ℚ (Submodule.span ℚ (Set.range z)) ≤ Algebra.trdeg ℚ (generatedField z) :=
  Consequences.rank_bound differential z

theorem discrepancy_rank (I : Type) (z : I → ℂ) :
    Module.rank ℂ (Submodule.span ℂ (Set.range (discrepancy ∘ z))) =
      Module.rank ℚ (Submodule.span ℚ (Set.range z)) :=
  Consequences.rank differential z

theorem realizes (f : ℂ →+ ℂ) :
    ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ, δ z - δ (Complex.exp z) / Complex.exp z = f z :=
  Consequences.exists_derivation_discrepancy_eq differential f

theorem published_statement : Conjecture := schanuel

end Schanuel.Affine

#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.SystemExistence.holds
#print axioms Schanuel.Affine.systems
#print axioms Schanuel.Affine.published_statement

#print axioms Schanuel.Affine.schanuel
#print axioms Schanuel.Affine.differential
#print axioms Schanuel.Affine.independent_tuple
#print axioms Schanuel.Affine.universal_differentials
#print axioms Schanuel.Affine.rank_bound
#print axioms Schanuel.Affine.discrepancy_rank
#print axioms Schanuel.Affine.realizes

#check (Schanuel.Affine.schanuel : Schanuel.SchanuelStatement)
#check (Schanuel.Affine.differential : Schanuel.DifferentialStatement)
#check (Schanuel.Affine.published_statement : OAI.NumberTheory.Transcendence.Schanuel.Conjecture)
#print axioms Schanuel.Affine.arithmetic_budget
#print axioms Schanuel.Affine.fixed_budget
#print axioms Schanuel.Affine.quotient_budget
#print axioms Schanuel.Affine.receiving_mean
#print axioms Schanuel.Affine.proposition71
#print axioms Schanuel.Affine.connected71
#print axioms Schanuel.Affine.packet71
#print axioms Schanuel.Affine.coordinate71
#print axioms Schanuel.Affine.via_quotient
#print axioms Schanuel.Affine.fine71
#print axioms Schanuel.Affine.matched71
#print axioms Schanuel.Affine.analytic71
#print axioms Schanuel.Affine.via_finite
#print axioms Schanuel.Affine.via_analytic
#print axioms Schanuel.Affine.period_lower
#print axioms Schanuel.Affine.analytic_statement
#check (Schanuel.Affine.analytic_statement : OAI.NumberTheory.Transcendence.Schanuel.Conjecture)
#print axioms Schanuel.Affine.via_single

#print axioms Schanuel.Affine.original71
#print axioms Schanuel.Affine.selected71
#print axioms Schanuel.Affine.marked71
#check (Schanuel.Affine.original71 : Schanuel.Sheet.Paper.Original71)
#check (Schanuel.Affine.selected71 : Schanuel.Sheet.Paper.Selected71)
#check (Schanuel.Affine.marked71 : Schanuel.Sheet.Paper.Marked71)

#print axioms Schanuel.Sheet.Paper.Chain.all_points
#print axioms Schanuel.Affine.sharp71
#check (Schanuel.Affine.sharp71 : Schanuel.Sheet.Paper.Sharp71)

#print axioms Schanuel.Affine.via_terminal
#print axioms Schanuel.Affine.terminal_differential
#check (Schanuel.Affine.via_terminal : OAI.NumberTheory.Transcendence.Schanuel.Conjecture)
#check (Schanuel.Affine.terminal_differential : Schanuel.DifferentialStatement)

#print axioms Schanuel.Affine.via_aux
#print axioms Schanuel.Affine.aux_differential
#check (Schanuel.Affine.via_aux : OAI.NumberTheory.Transcendence.Schanuel.Conjecture)
#check (Schanuel.Affine.aux_differential : Schanuel.DifferentialStatement)
#print axioms Schanuel.Affine.via_flat
#print axioms Schanuel.Affine.flat_differential
#check (Schanuel.Affine.via_flat : OAI.NumberTheory.Transcendence.Schanuel.Conjecture)
#check (Schanuel.Affine.flat_differential : Schanuel.DifferentialStatement)
