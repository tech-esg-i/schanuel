module
public import Affine.LocalReduction

/-! Lift the given minimal failure into its own generated field.
Both coordinate maps and the specified moving index survive the lift. -/
@[expose] public noncomputable section
namespace Schanuel.ReuseReduction
open Minimality PrimitiveBridge ReuseInputs
open OAI.NumberTheory.Transcendence.Schanuel
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 800000

theorem preserve {n : ℕ} (u : Fin (n+1) → ℂ) (hu : MinimalPeriodFailure u)
    (j : Fin (n+1)) (hj : Transcendental ℚ (Complex.exp (u j))) :
    ∃ (K : IntermediateField ℚ ℂ) (y z : Option (Fin (n+1)) → K),
      (∀ i, (z i : ℂ) = args u i) ∧
      (∀ i, (y i : ℂ) = Complex.exp (args u i)) ∧
      Counterexample y z K.val.toRingHom ∧ Transcendental ℚ (y (some j) : ℂ) := by
  obtain ⟨y,z,hz,hy,hg⟩ := lift (args u)
  let K := fieldOf (args u)
  have h₁ (i) : (z i : ℂ) = args u i := congrFun hz i
  have h₂ (i) : (y i : ℂ) = Complex.exp (args u i) := congrFun hy i
  have moves : Transcendental ℚ (y (some j) : ℂ) := by
    rw [h₂,agree]
    exact hj
  refine ⟨K,y,z,h₁,h₂,LocalReduction.counterexample ?_,moves⟩
  refine ⟨?_,?_,?_,⟨some j,moves⟩,hg,?_,?_⟩
  · rw [h₁,agree]; rfl
  · intro i; rw [h₁,h₂]
  · apply LinearIndependent.of_comp K.val.toLinearMap
    change LinearIndependent ℚ ((fieldOf (args u)).val ∘ z)
    rw [hz]
    exact hu.1.1.comp index index.injective
  · rw [field_eq,Fintype.card_fin]
    exact MinimalRank.exact_rank u hu
  · rw [show K.val ∘ z = args u from hz]
    exact primitive_image u hu

end Schanuel.ReuseReduction

#print axioms Schanuel.ReuseReduction.preserve
