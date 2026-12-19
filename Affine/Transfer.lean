module

public import Affine.Orders

@[expose] public section

/-! Transport of the one-direction filling property. The downward
map uses an arbitrary linear retraction. The upward map extends
derivations and tests the ordinary coordinate vectors. -/
namespace Schanuel.Direction
noncomputable section
open ScalarRetraction OAI.NumberTheory.Transcendence.Schanuel
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 700000
variable {I K E : Type} [Field K] [CharZero K] [Field E] [CharZero E]

def vec (K : Type) [Field K] (m : I → ℤ) : I → K := fun i => m i
def fills (y z : I → K) (m : I → ℤ) : Prop :=
  LinearMap.range (disc y z) ⊔ Submodule.span K {vec K m} = ⊤

/-- Descent of the discrepancy image modulo finitely many columns.
Project the coefficients and the values of the ambient derivation by the
same K-linear retraction. This only needs the downward implication. -/
theorem descend_plane {J : Type} [Fintype J] (y z : I → K) (v : J → I → K)
    (f : K →+* E)
    (h : LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔
      Submodule.span E (Set.range (fun j => f ∘ v j)) = ⊤) :
    LinearMap.range (disc y z) ⊔ Submodule.span K (Set.range v) = ⊤ := by
  classical
  let := f.toAlgebra
  obtain ⟨r,hr⟩ := dual K (1 : E) one_ne_zero
  apply top_unique
  intro w _
  have mem : f ∘ w ∈ LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔
      Submodule.span E (Set.range (fun j => f ∘ v j)) := by
    rw [h]; trivial
  obtain ⟨_,⟨D,rfl⟩,b,hb,he⟩ := Submodule.mem_sup.mp mem
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hb
  refine Submodule.mem_sup.mpr ⟨_,⟨down r D,rfl⟩,_,
    (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨r ∘ c,rfl⟩,?_⟩
  funext i
  have ht := congrArg r (congrFun he i)
  change r (D (algebraMap K E (z i)) - D (algebraMap K E (y i)) / algebraMap K E (y i) +
    (∑ j, c j • (algebraMap K E ∘ v j)) i) = r (algebraMap K E (w i)) at ht
  rw [map_add, retract r hr, div_eq_inv_mul, Finset.sum_apply, map_sum] at ht
  change down r D (z i) - down r D (y i) / y i + (∑ j, r (c j) • v j) i = w i
  rw [div_eq_inv_mul, difference, Finset.sum_apply, ← ht]
  apply congrArg (_ + ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  change r (c j) * v j i = r (c j * algebraMap K E (v j i))
  rw [mul_comm (c j), scalar r, mul_comm]

section Tower
variable [Algebra K E]

theorem descend (y z : I → K) (m : I → ℤ)
    (h : fills (algebraMap K E ∘ y) (algebraMap K E ∘ z) m) : fills y z m := by
  have cast : algebraMap K E ∘ vec K m = vec E m := by
    funext i
    simp [vec]
  have ht : LinearMap.range (disc (algebraMap K E ∘ y) (algebraMap K E ∘ z)) ⊔
      Submodule.span E (Set.range fun _ : Unit => algebraMap K E ∘ vec K m) = ⊤ := by
    rw [Set.range_const, cast]
    exact h
  simpa only [fills, Set.range_const] using
    descend_plane y z (fun _ : Unit => vec K m) (algebraMap K E) ht

variable [Fintype I]

theorem ascend (y z : I → K) (m : I → ℤ) (h : fills y z m) :
    fills (algebraMap K E ∘ y) (algebraMap K E ∘ z) m := by
  classical
  let T := LinearMap.range (disc (algebraMap K E ∘ y) (algebraMap K E ∘ z)) ⊔
    Submodule.span E {vec E m}
  have step (x : I → K) : algebraMap K E ∘ x ∈ T := by
    have hx : x ∈ LinearMap.range (disc y z) ⊔ Submodule.span K {vec K m} := by
      rw [show _ = ⊤ from h]; trivial
    obtain ⟨_,⟨D,rfl⟩,b,hb,he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
    obtain ⟨D',hD⟩ := FieldSmooth.extend (E := E) D
    refine Submodule.mem_sup.mpr ⟨_,⟨D',rfl⟩,_,Submodule.smul_mem _
      (algebraMap K E c) (Submodule.subset_span (Set.mem_singleton _)),?_⟩
    rw [← he]
    funext i
    simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      disc_apply,vec,hD,map_add,map_sub,map_mul,map_div₀,map_intCast]
  apply top_unique
  intro w _
  change w ∈ T
  rw [← ConstantPlane.expansion w]
  apply Submodule.sum_mem
  intro j _
  apply T.smul_mem
  have ht : Pi.single j (1 : E) = algebraMap K E ∘ Pi.single j (1 : K) := by
    funext i
    simp [Pi.single_apply,apply_ite (algebraMap K E)]
  rw [ht]
  exact step _
end Tower

end
end Schanuel.Direction

#print axioms Schanuel.Direction.vec
#print axioms Schanuel.Direction.fills
#print axioms Schanuel.Direction.descend_plane
#print axioms Schanuel.Direction.descend
#print axioms Schanuel.Direction.ascend
