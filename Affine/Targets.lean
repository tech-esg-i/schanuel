module

public import Affine.Consequences
public import Affine.Measurement

public section
namespace Schanuel.FromSystems
open OAI.NumberTheory.Transcendence.Schanuel
open KaehlerDifferential

variable (systems : Specialization.SystemExistence)
include systems

theorem schanuel : SchanuelStatement :=
  (Measurement.both systems).1

theorem differential : DifferentialStatement :=
  (Measurement.both systems).2

theorem independent_tuple (n : ℕ) (z : Fin n → ℂ) (hz : LinearIndependent ℚ z) :
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) :=
  schanuel systems n z hz

theorem universal_differentials (n : ℕ) (z : Fin n → ℂ) (hz : LinearIndependent ℚ z) :
    LinearIndependent ℂ (fun i =>
      D ℚ ℂ (z i) - (Complex.exp (z i))⁻¹ • D ℚ ℂ (Complex.exp (z i))) :=
  differential systems n z hz

theorem rank_bound {n : ℕ} (z : Fin n → ℂ) :
    Module.rank ℚ (Submodule.span ℚ (Set.range z)) ≤ Algebra.trdeg ℚ (generatedField z) :=
  Consequences.rank_bound (differential systems) z

theorem discrepancy_rank (I : Type) (z : I → ℂ) :
    Module.rank ℂ (Submodule.span ℂ (Set.range (discrepancy ∘ z))) =
      Module.rank ℚ (Submodule.span ℚ (Set.range z)) :=
  Consequences.rank (differential systems) z

theorem realizes (f : ℂ →+ ℂ) :
    ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ, δ z - δ (Complex.exp z) / Complex.exp z = f z :=
  Consequences.exists_derivation_discrepancy_eq (differential systems) f

end Schanuel.FromSystems

#print axioms Schanuel.FromSystems.schanuel
#print axioms Schanuel.FromSystems.differential
#print axioms Schanuel.FromSystems.independent_tuple
#print axioms Schanuel.FromSystems.universal_differentials
#print axioms Schanuel.FromSystems.rank_bound
#print axioms Schanuel.FromSystems.discrepancy_rank
#print axioms Schanuel.FromSystems.realizes
