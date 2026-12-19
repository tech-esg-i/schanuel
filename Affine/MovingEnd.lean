module
public import Affine.Logarithms

/-! Reduction before using the arithmetic inequality. A drop in rank
at any size gives a moving witness of at most that size. -/
@[expose] public noncomputable section
namespace Schanuel.MovingEnd
open OAI.NumberTheory.Transcendence.Schanuel
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 750000

def Witness (r : ℕ) :=
  ∃ (K : IntermediateField ℚ ℂ) (y z : Option (Fin r) → K),
    Counterexample y z K.val.toRingHom

theorem descend {n : ℕ} (z : Fin n → ℂ) (h : PeriodFailure z) :
    ∃ r, 0 < r ∧ r ≤ n ∧ Witness r := by
  classical
  let p := fun r => ∃ v : Fin r → ℂ, PeriodFailure v
  have ex : ∃ r, p r := ⟨n,z,h⟩
  obtain ⟨v,hv⟩ := Nat.find_spec ex
  have f : Minimality.MinimalPeriodFailure v :=
    ⟨hv,fun m hm u hu => (Nat.find_min ex hm) ⟨u,hu⟩⟩
  have pos := PeriodBasis.minimal_period_positive
    (EndpointReduction.period_differential_ne_zero Logarithms.endpoint) v f
  refine ⟨Nat.find ex,pos,Nat.find_min' ex ⟨z,h⟩,?_⟩
  suffices ∀ r, 0 < r → ∀ u : Fin r → ℂ, Minimality.MinimalPeriodFailure u → Witness r from
    this _ pos v f
  rintro (_|r) hr u hu
  · exact (lt_irrefl _ hr).elim
  obtain ⟨K,y,w,seed⟩ := ReuseReduction.seed u hu (Logarithms.moving u hu)
  exact ⟨K,y,w,LocalReduction.counterexample seed⟩

/-- Only independence and the rank drop are needed, including for
nonminimal data. The new witness need not have the original coordinates. -/
theorem from_drop {n : ℕ} (z : Fin n → ℂ) (hi : LinearIndependent ℚ (periodTuple z))
    (drop : Algebra.trdeg ℚ (generatedField (periodTuple z)) < ((n+1:ℕ):Cardinal)) :
    ∃ r, 0 < r ∧ r ≤ n ∧ Witness r := by
  apply descend z
  refine ⟨hi,fun bad => drop.not_ge ?_⟩
  let u := periodTuple z
  let f : Fin (n+1) → generatedDifferentialSpan u := fun i =>
    ⟨discrepancy (u i),discrepancy_mem_generatedDifferentialSpan u i⟩
  have li : LinearIndependent ℂ f :=
    LinearIndependent.of_comp (generatedDifferentialSpan u).subtype bad
  exact (show ((n+1:ℕ):Cardinal) ≤ Module.rank ℂ (generatedDifferentialSpan u)
    from by simpa using li.cardinal_le_rank).trans (dimensionBridge_proved _ u)

theorem differential (bound : NoCounterexample) : DifferentialStatement := by
  by_contra bad
  obtain ⟨n,z,h⟩ := PeriodBasis.minimal_period_of_failure bad
  obtain ⟨r,_,_,K,y,w,adv⟩ := descend z h.1
  exact bound (Fin r) K y w adv

theorem both (bound : NoCounterexample) : SchanuelStatement ∧ DifferentialStatement :=
  ⟨schanuel_of_differential (differential bound),differential bound⟩

end Schanuel.MovingEnd

#print axioms Schanuel.MovingEnd.Witness
#print axioms Schanuel.MovingEnd.descend
#print axioms Schanuel.MovingEnd.from_drop
#print axioms Schanuel.MovingEnd.differential
#print axioms Schanuel.MovingEnd.both
