module

public import Affine.Agreement
public import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

@[expose] public section

/-! Apply the companion result to the actual endpoint proposition.
This file does not require the exclusion of moving counterexamples. -/
namespace Schanuel.Logarithms
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 600000

theorem log_independence : ReuseInputs.logAI :=
  OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{0}

theorem endpoint : AlgebraicEndpointGoal :=
  PrimitiveBridge.log_endpoints log_independence

variable {n k : ℕ}

theorem differential (v : Fin k → ℂ) (hv : LinearIndependent ℚ v)
    (ha : ∀ i, IsAlgebraic ℚ (Complex.exp (v i))) :
    LinearIndependent ℂ (fun i => discrepancy (v i)) :=
  Agreement.differential log_independence v hv ha

theorem span_bound (z : Fin n → ℂ) (v : Fin k → ℂ)
    (hv : LinearIndependent ℚ v) (ha : ∀ i, IsAlgebraic ℚ (Complex.exp (v i)))
    (hin : ∀ i, v i ∈ Submodule.span ℚ (Set.range z)) :
    (k : Cardinal) ≤ Algebra.trdeg ℚ (generatedField z) :=
  Agreement.span_bound z v (differential v hv ha) hin

theorem schanuel_for_logs (z : Fin n → ℂ) (hz : LinearIndependent ℚ z)
    (ha : ∀ i, IsAlgebraic ℚ (Complex.exp (z i))) :
    (n : Cardinal) ≤ Algebra.trdeg ℚ (generatedField z) :=
  span_bound z z hz ha (fun i => Submodule.subset_span (Set.mem_range_self i))

theorem moving (z : Fin n → ℂ) (h : Minimality.MinimalPeriodFailure z) :
    ∃ j, ¬ IsAlgebraic ℚ (Complex.exp (z j)) :=
  EndpointReduction.transcendental_endpoint endpoint z h

theorem reduce (hn : OAI.NumberTheory.Transcendence.Schanuel.NoCounterexample) :
    SchanuelStatement ∧ DifferentialStatement :=
  LocalReduction.both log_independence hn

end
end Schanuel.Logarithms
#print axioms Schanuel.Logarithms.log_independence
#print axioms Schanuel.Logarithms.endpoint
#print axioms Schanuel.Logarithms.differential
#print axioms Schanuel.Logarithms.span_bound
#print axioms Schanuel.Logarithms.schanuel_for_logs
#print axioms Schanuel.Logarithms.moving
#print axioms Schanuel.Logarithms.reduce
