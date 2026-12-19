module
public import Affine.Logarithms

/-! Work in the ambient complex differential space. The zero-plane case
of the same integer-direction lemma used in the overfield argument
gives the dimension of the generated field. No separate residue proof
for the identity projection or passage from relative forms is needed. -/
@[expose] public noncomputable section
namespace Schanuel.Direct
open OAI.NumberTheory.Transcendence.Schanuel
open PrimitiveBridge ReuseReduction
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 1000000

variable {n : ℕ}

/-- An annihilator of the discrepancies is constant on the generated field. -/
theorem constants (z : Fin (n+1) → ℂ) (h : Minimality.MinimalPeriodFailure z)
    (D : Derivation ℚ ℂ ℂ) (hd : ReuseInputs.disc (args z) D = 0) :
    fieldOf (args z) ≤ AlgebraicDerivations.constantField D := by
  let u := args z
  let y := Complex.exp ∘ u
  have h₀ : y none = 1 := (primitive_image z h).1
  have hy (i) : D (y i) = 0 := by
    cases i with
    | none => rw [h₀,D.map_one_eq_zero]
    | some j =>
      by_contra hj
      have hz : disc y u D = 0 := hd
      obtain ⟨m,hm,hj',mem⟩ := ConstantPlane.integral y u h₀
        (fun i => Complex.exp_ne_zero (u i)) D (fun _ : Unit => 0) (by simp)
        (by rw [hz]; exact zero_mem _) j hj
      apply outside z h m hm (fun e => hj' (congrFun e (some j)))
      change (fun i => (m i : ℂ)) ∈ LinearMap.range (disc y u)
      simpa [Set.range_const] using mem
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact hy i
  · have he : D (u i) - D (y i) / y i = 0 := congrFun hd i
    rw [hy,zero_div,sub_zero] at he
    exact he

theorem saturation (z : Fin (n+1) → ℂ) (h : Minimality.MinimalPeriodFailure z) :
    generatedDifferentialSpan (periodTuple z) =
      Submodule.span ℂ (Set.range (fun j => discrepancy (periodTuple z j))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    apply ProjectedResidues.mem_of_annihilators
    intro l hl
    let D := l.compDer universalD
    have hd : ReuseInputs.disc (args z) D = 0 := by
      funext i
      have hi := hl _ (Submodule.subset_span ⟨index i,rfl⟩)
      change l (discrepancy (args z i)) = 0 at hi
      rw [discrepancy,map_sub,map_smul,smul_eq_mul] at hi
      change l (universalD (args z i)) -
        l (universalD (Complex.exp (args z i))) / Complex.exp (args z i) = 0
      rw [div_eq_inv_mul]
      exact hi
    have hg := constants z h D hd
    rw [field_eq] at hg
    exact hg x.property
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact discrepancy_mem_generatedDifferentialSpan (periodTuple z) j

theorem degree (z : Fin (n+1) → ℂ) (h : Minimality.MinimalPeriodFailure z) :
    ExactRankAmbient.intermediateTrdeg (generatedField (periodTuple z)) =
      ((n+1 : ℕ) : Cardinal) := by
  rw [ExactRankAmbient.generated_trdeg_eq_rank, saturation z h]
  exact ExactRankAmbient.discrepancy_span_rank_eq z h

theorem witness (z : Fin (n+1) → ℂ) (hz : Minimality.MinimalPeriodFailure z)
    (hm : ∃ i, ¬ IsAlgebraic ℚ (Complex.exp (z i))) :
    ∃ (K : IntermediateField ℚ ℂ) (y v : Option (Fin (n+1)) → K), ReuseInputs.Seed K y v := by
  obtain ⟨y,v,hv,hy,hg⟩ := ReuseReduction.lift (args z)
  let K := fieldOf (args z)
  have h₁ (i) : (v i : ℂ) = args z i := congrFun hv i
  have h₂ (i) : (y i : ℂ) = Complex.exp (args z i) := congrFun hy i
  refine ⟨K,y,v,?_,?_,?_,?_,hg,?_,?_⟩
  · rw [h₁,agree]; rfl
  · intro i; rw [h₁,h₂]
  · apply LinearIndependent.of_comp K.val.toLinearMap
    change LinearIndependent ℚ ((fieldOf (args z)).val ∘ v)
    rw [hv]
    exact hz.1.1.comp index index.injective
  · obtain ⟨i,hi⟩ := hm
    refine ⟨some i,?_⟩
    rw [h₂,agree]
    exact hi
  · change Algebra.trdeg ℚ ↥(fieldOf (args z)) = (Fintype.card (Fin (n+1)) : Cardinal)
    rw [field_eq,Fintype.card_fin]
    exact Direct.degree z hz
  · rw [show K.val ∘ v = args z from hv]
    exact primitive_image z hz

/-- The moving index itself rules out the zero-length case. -/
theorem differential (bound : NoCounterexample) : DifferentialStatement := by
  by_contra bad
  obtain ⟨n,z,h⟩ := PeriodBasis.minimal_period_of_failure bad
  have moving := Logarithms.moving z h
  cases n with
  | zero =>
    obtain ⟨i,_⟩ := moving
    exact Fin.elim0 i
  | succ n =>
    obtain ⟨K,y,w,seed⟩ := witness z h moving
    exact bound (Fin (n+1)) K y w (LocalReduction.counterexample seed)

end Schanuel.Direct

#print axioms Schanuel.Direct.constants
#print axioms Schanuel.Direct.saturation
#print axioms Schanuel.Direct.degree
#print axioms Schanuel.Direct.witness
#print axioms Schanuel.Direct.differential
