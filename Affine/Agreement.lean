module

public import Affine.LocalReduction
public import OAI.NumberTheory.Transcendence.Schanuel.Statement

@[expose] public section

/-! The closed conclusion has the original type. Equality here is definitional. -/
namespace Schanuel.Agreement
open OAI.NumberTheory.Transcendence.Schanuel
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 600000

theorem statement_eq : SchanuelStatement = Conjecture := rfl

theorem matches_logs : ReuseInputs.logAI =
    OAI.NumberTheory.Transcendence.Exponential.LogAI.{0} := rfl

variable {n k : ℕ}

/-- A collection of logarithms in the rational span already gives a lower
bound, even when the original entries need not be logarithms of algebraic numbers. -/
theorem span_bound (z : Fin n → ℂ) (v : Fin k → ℂ)
    (hv : LinearIndependent ℂ (fun i => discrepancy (v i)))
    (hin : ∀ i, v i ∈ Submodule.span ℚ (Set.range z)) :
    (k : Cardinal) ≤ Algebra.trdeg ℚ (generatedField z) := by
  have hs : Submodule.span ℚ (Set.range z) ≤
      ((generatedDifferentialSpan z).restrictScalars ℚ).comap discrepancyLinear := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact discrepancy_mem_generatedDifferentialSpan z i
  let w : Fin k → generatedDifferentialSpan z := fun i => ⟨discrepancy (v i),hs (hin i)⟩
  have hw : LinearIndependent ℂ w := LinearIndependent.of_comp
    (generatedDifferentialSpan z).subtype hv
  exact (show (k : Cardinal) ≤ Module.rank ℂ (generatedDifferentialSpan z)
    by simpa using hw.cardinal_le_rank).trans (dimensionBridge_proved n z)

theorem differential (hl : ReuseInputs.logAI) (v : Fin k → ℂ)
    (hv : LinearIndependent ℚ v) (ha : ∀ i, IsAlgebraic ℚ (Complex.exp (v i))) :
    LinearIndependent ℂ (fun i => discrepancy (v i)) := by
  have h : AlgebraicIndependent ℚ v :=
    AlgebraicIndependent.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
      (hl _ _ (fun i => mem_algebraicClosure_iff.mpr (ha i)) hv)
  have he : (fun i => discrepancy (v i)) = fun i => universalD (v i) := by
    funext i
    simp only [discrepancy, AlgebraicDerivations.kills_algebraic universalD _ (ha i),
      smul_zero, sub_zero]
  rw [he]
  exact DifferentialBasis.independent v h

end
end Schanuel.Agreement
#print axioms Schanuel.Agreement.statement_eq
#print axioms Schanuel.Agreement.matches_logs
#print axioms Schanuel.Agreement.span_bound
#print axioms Schanuel.Agreement.differential
