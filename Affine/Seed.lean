module

public import Affine.Rank

@[expose] public section

/-! Minimal tuples with a marked period.
The period and point maps are the coordinate maps of EndpointOrbit and FixedLineRow. -/
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 700000
namespace Schanuel

def EndpointOrbit.periodIndex {n : ℕ} : Fin (n+1) → Option (Fin n) := Fin.cases none some

def FixedLineRow.point {ι R : Type*} (a : R) (b : ι → R) : Option ι → R
  | none => a
  | some i => b i

end Schanuel
#print axioms Schanuel.EndpointOrbit.periodIndex
#print axioms Schanuel.FixedLineRow.point

/-! Exact dimensions of the Zariski tangent space and its image under
the logarithmic differentials. -/
namespace Schanuel.TangentRank
noncomputable section

variable {ι V' : Type} [AddCommGroup V'] [Module ℂ V']

def rows (f : ι → V') :
    Module.Dual ℂ (Submodule.span ℂ (Set.range f)) →ₗ[ℂ] (ι → ℂ) where
  toFun l i := l ⟨f i,Submodule.subset_span (Set.mem_range_self i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rows_injective (f : ι → V') : Function.Injective (rows f) := by
  rw [injective_iff_map_eq_zero]
  intro l hl
  obtain ⟨g,hg⟩ := l.exists_extend
  subst l
  have hle : Submodule.span ℂ (Set.range f) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact congrFun hl i
  exact LinearMap.ext fun x => hle x.property

theorem range (f : ι → V') (w : ι → ℂ) :
    w ∈ LinearMap.range (rows f) ↔ ∃ l : V' →ₗ[ℂ] ℂ, ∀ i, l (f i) = w i := by
  constructor
  · rintro ⟨l,rfl⟩
    obtain ⟨g,hg⟩ := l.exists_extend
    subst l
    exact ⟨g,fun _ => rfl⟩
  · rintro ⟨l,h⟩
    exact ⟨l.comp (Submodule.span ℂ (Set.range f)).subtype,funext h⟩


end
end Schanuel.TangentRank
#print axioms Schanuel.TangentRank.rows
#print axioms Schanuel.TangentRank.rows_injective
#print axioms Schanuel.TangentRank.range

/-! Two portable interfaces to OpenAI's Lean library. The first matches
Exponential.LogAI at universe zero. The second restricts the arithmetic
exclusion to generated fields with a primitive discrepancy image.
Neither proposition is assumed globally. -/
namespace Schanuel.ReuseInputs
noncomputable section
set_option maxHeartbeats 1500000

def logAI : Prop := ∀ (ι : Type) (u : ι → ℂ),
  (∀ i, Complex.exp (u i) ∈ algebraicClosure ℚ ℂ) → LinearIndependent ℚ u →
    AlgebraicIndependent (algebraicClosure ℚ ℂ) u

variable {ι : Type}

def disc (u : ι → ℂ) : Derivation ℚ ℂ ℂ →ₗ[ℂ] (ι → ℂ) where
  toFun D i := D (u i) - D (Complex.exp (u i)) / Complex.exp (u i)
  map_add' D E := by
    funext i
    simp only [Derivation.add_apply,Pi.add_apply,add_div]
    ring
  map_smul' c D := by
    funext i
    simp only [Derivation.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def primitive (u : Option ι → ℂ) : Prop :=
  Complex.exp (u none) = 1 ∧ LinearMap.range (disc u) ≠ ⊤ ∧
    ∀ m : Option ι → ℤ, m none = 0 → m ≠ 0 →
      LinearMap.range (disc u) ⊔ Submodule.span ℂ {fun i => (m i : ℂ)} = ⊤

/-- All fields except the primitive condition refer to the actual
intermediate field of the complex numbers. The upstream tangents
theorems turn this condition into the overfield test. -/
structure Seed [Fintype ι] (K : IntermediateField ℚ ℂ) (y z : Option ι → K) : Prop where
  period : (z none : ℂ) = 2 * (Real.pi : ℂ) * Complex.I
  exp : ∀ i, Complex.exp (z i : ℂ) = (y i : ℂ)
  independent : LinearIndependent ℚ z
  moves : ∃ i, Transcendental ℚ (y i : ℂ)
  generates : IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z) = ⊤
  rank : Algebra.trdeg ℚ K = (Fintype.card ι : Cardinal)
  image : primitive (K.val ∘ z)

def exclude : Prop := ∀ (n : ℕ) (K : IntermediateField ℚ ℂ)
  (y z : Option (Fin n) → K), Seed K y z → False
end
end Schanuel.ReuseInputs

#print axioms Schanuel.ReuseInputs.logAI
#print axioms Schanuel.ReuseInputs.disc
#print axioms Schanuel.ReuseInputs.primitive
#print axioms Schanuel.ReuseInputs.Seed
#print axioms Schanuel.ReuseInputs.exclude

/-! Express the project's minimal tuple as a primitive tuple in the
indexing used by the upstream arithmetic theorem. The rank and all
integral translation directions are established here. -/
namespace Schanuel.PrimitiveBridge
noncomputable section
open ReuseInputs Minimality ExactRankAmbient
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 750000

variable {n : ℕ}

def index : Option (Fin n) ≃ Fin (n+1) where
  toFun := fun i => Option.elim i 0 Fin.succ
  invFun := EndpointOrbit.periodIndex
  left_inv i := by cases i <;> simp [EndpointOrbit.periodIndex]
  right_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [EndpointOrbit.periodIndex]

def args (z : Fin n → ℂ) := periodTuple z ∘ index

theorem agree (z : Fin n → ℂ) (i : Option (Fin n)) :
    args z i = FixedLineRow.point period z i := by
  cases i <;> simp [args,index,periodTuple,FixedLineRow.point]

theorem log_endpoints (h : logAI) : AlgebraicEndpointGoal := by
  intro m z hz he
  have hal (i : Fin (m+1)) : Complex.exp (periodTuple z i) ∈ algebraicClosure ℚ ℂ := by
    refine mem_algebraicClosure_iff.mpr ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · change IsAlgebraic ℚ (Complex.exp period)
      rw [period_exp]
      exact isAlgebraic_one
    · simpa only [periodTuple,Fin.cons_succ] using he j
  exact AlgebraicIndependent.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
    (h _ _ hal hz)

theorem values {I : Type} (u : I → ℂ) (D : Derivation ℚ ℂ ℂ) (i : I) :
    disc u D i = D.liftKaehlerDifferential (discrepancy (u i)) := by
  simp only [disc,LinearMap.coe_mk,AddHom.coe_mk,discrepancy,universalD,map_sub,map_smul,
    Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul,div_eq_inv_mul]

theorem range_eq {I : Type} (u : I → ℂ) :
    LinearMap.range (disc u) = LinearMap.range (TangentRank.rows (fun i => discrepancy (u i))) := by
  ext v
  rw [TangentRank.range]
  constructor
  · rintro ⟨D,rfl⟩
    exact ⟨D.liftKaehlerDifferential,fun i => (values u D i).symm⟩
  · rintro ⟨l,hl⟩
    refine ⟨l.compDer universalD,funext fun i => ?_⟩
    rw [← hl i]
    change l (universalD (u i)) - l (universalD (Complex.exp (u i))) / Complex.exp (u i) = _
    rw [discrepancy,map_sub,map_smul,smul_eq_mul,div_eq_inv_mul]

variable (z : Fin (n+1) → ℂ) (hz : MinimalPeriodFailure z)
include hz

theorem rank : Module.finrank ℂ (LinearMap.range (disc (args z))) = n+1 := by
  let f := fun i => discrepancy (args z i)
  have he : Set.range f = Set.range (fun i => discrepancy (periodTuple z i)) := by
    change Set.range ((fun i => discrepancy (periodTuple z i)) ∘ index) = _
    rw [EquivLike.range_comp]
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  rw [range_eq,LinearMap.finrank_range_of_inj (TangentRank.rows_injective f),Subspace.dual_finrank_eq]
  change Module.finrank ℂ (Submodule.span ℂ (Set.range f)) = _
  rw [he]
  exact minimal_differential_rank z hz

theorem outside (m : Option (Fin (n+1)) → ℤ) (h0 : m none = 0) (hm : m ≠ 0) :
    (fun i => (m i : ℂ)) ∉ LinearMap.range (disc (args z)) := by
  rw [range_eq]
  intro hin
  obtain ⟨l,hl⟩ := (TangentRank.range _ _).mp hin
  simp only [agree] at hl
  have ht := RationalDirections.no_rational_translation z hz l (fun i => (m (some i) : ℚ))
    (by simpa [FixedLineRow.point,h0] using hl none)
    (fun i => by simpa [FixedLineRow.point] using hl (some i))
  apply hm
  funext i
  cases i with
  | none => exact h0
  | some i =>
    change m (some i) = 0
    have h : (m (some i) : ℚ) = 0 := ht i
    exact_mod_cast h

theorem primitive_image : primitive (args z) := by
  let S := LinearMap.range (disc (args z))
  have hr : Module.finrank ℂ S = n+1 := rank z hz
  refine ⟨by rw [agree]; exact period_exp,?_,?_⟩
  · intro h
    change S = ⊤ at h
    rw [h,finrank_top,Module.finrank_pi,Fintype.card_option,Fintype.card_fin] at hr
    omega
  intro m h0 hm
  let v := fun i => (m i : ℂ)
  have hn : v ∉ S := outside z hz m h0 hm
  have hv : v ≠ 0 := fun h => hn (h.symm ▸ S.zero_mem)
  have hd := (Submodule.disjoint_span_singleton' hv).mpr hn
  have h := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span ℂ {v})
  rw [hd.eq_bot,finrank_bot,Nat.add_zero,hr,finrank_span_singleton hv] at h
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi,Fintype.card_option,Fintype.card_fin]
  exact h
end
end Schanuel.PrimitiveBridge

#print axioms Schanuel.PrimitiveBridge.index
#print axioms Schanuel.PrimitiveBridge.args
#print axioms Schanuel.PrimitiveBridge.agree
#print axioms Schanuel.PrimitiveBridge.log_endpoints
#print axioms Schanuel.PrimitiveBridge.values
#print axioms Schanuel.PrimitiveBridge.range_eq
#print axioms Schanuel.PrimitiveBridge.rank
#print axioms Schanuel.PrimitiveBridge.outside
#print axioms Schanuel.PrimitiveBridge.primitive_image

/-! Produce the field and both of its generating tuples directly.
This proof consumes only the two explicitly stated inputs. -/
namespace Schanuel.ReuseReduction
noncomputable section
open Minimality PrimitiveBridge ReuseInputs
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 800000
variable {n : ℕ}

def fieldOf {I : Type} (u : I → ℂ) :=
  IntermediateField.adjoin ℚ (Set.range (Complex.exp ∘ u) ∪ Set.range u)

theorem lift {I : Type} (u : I → ℂ) :
    ∃ y v : I → fieldOf u, (fieldOf u).val ∘ v = u ∧
      (fieldOf u).val ∘ y = Complex.exp ∘ u ∧
      IntermediateField.adjoin ℚ (Set.range y ∪ Set.range v) = ⊤ := by
  let K := fieldOf u
  let y : I → K := fun i => ⟨Complex.exp (u i),
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨i,rfl⟩)⟩
  let v : I → K := fun i => ⟨u i,IntermediateField.subset_adjoin _ _ (Or.inr ⟨i,rfl⟩)⟩
  let L := IntermediateField.adjoin ℚ (Set.range y ∪ Set.range v)
  refine ⟨y,v,rfl,rfl,top_unique ?_⟩
  have h : K ≤ L.map K.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨y i,IntermediateField.subset_adjoin _ _ (Or.inl ⟨i,rfl⟩),rfl⟩
    · exact ⟨v i,IntermediateField.subset_adjoin _ _ (Or.inr ⟨i,rfl⟩),rfl⟩
  intro x _
  obtain ⟨w,hw,he⟩ := h x.property
  exact (show w = x from K.val.injective he) ▸ hw

theorem field_eq (z : Fin n → ℂ) : fieldOf (args z) = generatedField (periodTuple z) := by
  have ha : Set.range (args z) = Set.range (periodTuple z) := by
    unfold args
    rw [EquivLike.range_comp]
  unfold fieldOf generatedField
  rw [Set.range_comp,ha,Set.union_comm,← Set.range_comp]
  rfl

theorem seed (z : Fin (n+1) → ℂ) (hz : MinimalPeriodFailure z)
    (hm : ∃ i, ¬ IsAlgebraic ℚ (Complex.exp (z i))) :
    ∃ (K : IntermediateField ℚ ℂ) (y v : Option (Fin (n+1)) → K), Seed K y v := by
  obtain ⟨y,v,hv,hy,hg⟩ := lift (args z)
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
  · unfold K
    rw [field_eq,Fintype.card_fin]
    exact MinimalRank.exact_rank z hz
  · rw [show K.val ∘ v = args z from hv]
    exact primitive_image z hz

theorem schanuel (hl : logAI) (he : ReuseInputs.exclude) : SchanuelStatement := by
  by_contra hf
  obtain ⟨n,z,hz,hp,hm⟩ :=
    EndpointReduction.reduce_failure (log_endpoints hl) (mt schanuel_of_differential hf)
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hp).elim
  | succ n =>
    obtain ⟨K,y,v,hw⟩ := seed z hz hm
    exact he _ K y v hw

theorem differential (hl : logAI) (he : ReuseInputs.exclude) : DifferentialStatement :=
  MinimalRank.differential_of_schanuel (schanuel hl he)
end
end Schanuel.ReuseReduction

#print axioms Schanuel.ReuseReduction.fieldOf
#print axioms Schanuel.ReuseReduction.lift
#print axioms Schanuel.ReuseReduction.field_eq
#print axioms Schanuel.ReuseReduction.seed
#print axioms Schanuel.ReuseReduction.schanuel
#print axioms Schanuel.ReuseReduction.differential
