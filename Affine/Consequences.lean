module

public import Affine.Agreement
public import OAI.NumberTheory.Transcendence.Fields.Kaehler

@[expose] public section

/-! Consequences of the local differential statement. These arguments use
the projection proof through an explicit input and never use an upstream
Schanuel conclusion. The linear extension lemma is from OpenAI Fields.
The finite rank and derivation targets also occur in the OpenAI challenges. -/
namespace Schanuel.Consequences
noncomputable section
open KaehlerDifferential
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 750000
variable (hd : DifferentialStatement)
include hd

theorem finite_independent {I : Type} [Finite I] (z : I → ℂ) (hz : LinearIndependent ℚ z) :
    LinearIndependent ℂ (discrepancy ∘ z) := by
  classical
  let := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  have h := hd _ (z ∘ e) (hz.comp e e.injective)
  simpa [Function.comp_def] using h.comp e.symm e.symm.injective

theorem independent {I : Type} (z : I → ℂ) (hz : LinearIndependent ℚ z) :
    LinearIndependent ℂ (discrepancy ∘ z) := by
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  exact finite_independent hd (z ∘ (Subtype.val : s → I))
    (hz.comp _ Subtype.val_injective)

omit hd in
theorem transport_span {I : Type} (z : I → ℂ) :
    Submodule.span ℂ (Set.range (discrepancy ∘ z)) =
      Submodule.span ℂ ((Submodule.span ℚ (Set.range z)).map discrepancyLinear :
        Set ComplexDifferentials) := by
  rw [Submodule.map_span, Submodule.span_span_of_tower, ← Set.range_comp]
  rfl

/-- An arbitrary (possibly infinite) family has the same cardinal rank
before and after taking discrepancies, over its respective scalar fields. -/
theorem rank {I : Type} (z : I → ℂ) :
    Module.rank ℂ (Submodule.span ℂ (Set.range (discrepancy ∘ z))) =
      Module.rank ℚ (Submodule.span ℚ (Set.range z)) := by
  obtain ⟨J, j, _, hs, h⟩ := exists_linearIndependent' ℚ z
  have hi := independent hd _ h
  rw [transport_span, ← hs, ← transport_span, rank_span hi, rank_span h]
  simpa only [Cardinal.lift_id] using (Cardinal.mk_range_eq_of_injective hi.injective).trans
    (Cardinal.mk_range_eq_of_injective h.injective).symm

theorem finrank_span_discrepancy (I : Type) (z : I → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (discrepancy ∘ z))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range z)) :=
  congrArg Cardinal.toNat (rank hd z)

theorem exists_derivation_discrepancy_eq (f : ℂ →+ ℂ) :
    ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ, δ z - δ (Complex.exp z) / Complex.exp z = f z := by
  let b := Module.Free.chooseBasis ℚ ℂ
  have hi := independent hd b b.linearIndependent
  obtain ⟨g,hg⟩ := OAI.NumberTheory.Transcendence.Fields.exists_linearMap hi (fun i => f (b i))
  have he : (g.restrictScalars ℚ).comp discrepancyLinear = f.toRatLinearMap :=
    b.ext (fun i => hg i)
  refine ⟨linearMapEquivDerivation ℚ ℂ g, fun z => ?_⟩
  have hz : g (discrepancy z) = f z := LinearMap.congr_fun he z
  rw [← hz, discrepancy, map_sub, map_smul, smul_eq_mul, div_eq_inv_mul]
  rfl

theorem rank_bound {n : ℕ} (z : Fin n → ℂ) :
    Module.rank ℚ (Submodule.span ℚ (Set.range z)) ≤ Algebra.trdeg ℚ (generatedField z) := by
  rw [← rank hd z]
  apply le_trans _ (dimensionBridge_proved n z)
  apply Submodule.rank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact discrepancy_mem_generatedDifferentialSpan z i

end
end Schanuel.Consequences
#print axioms Schanuel.Consequences.finite_independent
#print axioms Schanuel.Consequences.independent
#print axioms Schanuel.Consequences.transport_span
#print axioms Schanuel.Consequences.rank
#print axioms Schanuel.Consequences.finrank_span_discrepancy
#print axioms Schanuel.Consequences.exists_derivation_discrepancy_eq
#print axioms Schanuel.Consequences.rank_bound
