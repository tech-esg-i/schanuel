module
public import Affine.JetWords

@[expose] public noncomputable section
namespace Schanuel.Base
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Schanuel.JetBound
open PolyAction Matrix HolRing Filter Topology Module
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000

open OAI.NumberTheory.Transcendence.Schanuel Groups MovingFlags
variable {X I J K : Type} [Fintype I] [Fintype J]
    (u : Ultrafilter X)

def bundle (v : X → I → ℂ) (i : I) := seqGerm u fun x => v x i

theorem bundle_eq (v w : X → I → ℂ) :
    bundle u v = bundle u w ↔ ∀ᶠ x in u, v x = w x := by
  simp only [funext_iff,bundle,seqGerm,Germ.coe_eq]
  exact eventually_all.symm

theorem mul_transfer (A : X → Matrix I J ℂ) (v : X → J → ℂ) (w : X → I → ℂ) :
    matrixGerm u A *ᵥ bundle u v = bundle u w ↔ ∀ᶠ x in u, A x *ᵥ v x = w x := by
  rw [← bundle_eq u (fun x => A x *ᵥ v x) w]
  suffices matrixGerm u A *ᵥ bundle u v = bundle u (fun x => A x *ᵥ v x) by rw [this]
  funext i
  have e := matrixGerm_mul u A (fun x => Matrix.of fun j (_ : Unit) => v x j)
  exact (congrArg (fun M => M i ()) e).symm

theorem span_transfer (w : X → J → I → ℂ) (v : X → I → ℂ) :
    bundle u v ∈ Submodule.span (UltraGerm u ℂ) (Set.range (fun j => bundle u (fun x => w x j))) ↔
      ∀ᶠ x in u, v x ∈ Submodule.span ℂ (Set.range (w x)) := by
  let M (x) := Matrix.of fun i j => w x j i
  have e : (fun j => bundle u (fun x => w x j)) = (matrixGerm u M).col := rfl
  have f (x) : w x = (M x).col := rfl
  rw [e,← Matrix.range_mulVecLin]
  simp_rw [f,← Matrix.range_mulVecLin,LinearMap.mem_range,mulVecLin_apply]
  constructor
  · rintro ⟨a,ha⟩
    have hs : Function.Surjective (seqGerm u (A:=ℂ)) := fun y =>
      Germ.inductionOn y fun z => ⟨z,rfl⟩
    choose b hb using fun j => hs (a j)
    have eq : a = bundle u (fun x j => b j x) := funext fun j => (hb j).symm
    rw [eq] at ha
    exact ((mul_transfer u M _ v).mp ha).mono fun x h => ⟨_,h⟩
  · intro h
    classical
    choose! b hb using fun x (hx : ∃ a, M x *ᵥ a = v x) => hx
    exact ⟨bundle u b,(mul_transfer u M b v).mpr (h.mono fun x hx => hb x hx)⟩

omit [Fintype I] in
theorem equivalence_transfer (p q : X → (I → ℂ) → Prop)
    (same : ∀ v : X → I → ℂ, (∀ᶠ x in u, p x (v x)) ↔ (∀ᶠ x in u, q x (v x))) :
    ∀ᶠ x in u, ∀ a, p x a → q x a := by
  classical
  by_contra bad
  have ev := Ultrafilter.eventually_not.mpr bad
  have ev' : ∀ᶠ x in u, ∃ a, p x a ∧ ¬ q x a :=
    ev.mono fun x hx => by push Not at hx; exact hx
  choose! v hv using fun x (hx : ∃ a, p x a ∧ ¬ q x a) => hx
  obtain ⟨x,hx,hq⟩ := (ev'.and ((same v).mp (ev'.mono fun x h => (hv x h).1))).exists
  exact (hv x hx).2 hq

/-- Exactness survives simultaneous specialization. No individual
nonsingular minor needs to be chosen and rank zero needs no special case. -/
theorem exactness [Field K] {F : Filter X} (f : X → K → ℂ)
    (lift : ∀ u : Ultrafilter X, ↑u ≤ F → ∃ σ : K →+* UltraGerm u ℂ,
      ∀ a, σ a = seqGerm u (fun x => f x a))
    (A : Matrix I I K) (w : J → I → K)
    (e : A.mulVecLin.ker = Submodule.span K (Set.range w)) :
    ∀ᶠ x in F, (A.map (f x)).mulVecLin.ker =
      Submodule.span ℂ (Set.range (fun j => f x ∘ w j)) := by
  apply mem_iff_ultrafilter.mpr
  intro U hu
  obtain ⟨σ,hσ⟩ := lift U hu
  let M (x) := A.map (f x)
  let W (x) (j) := f x ∘ w j
  have test := congrArg (vecSpan σ) e
  rw [vecSpan_ker,vecSpan_span_range] at test
  have h₁ : A.map σ = matrixGerm U M := Matrix.ext fun i j => hσ _
  have h₂ : (fun j => vecMap σ (w j)) = (fun j => bundle U (fun x => W x j)) :=
    funext fun j => funext fun k => hσ _
  rw [h₁,h₂] at test
  let p (x) (a : I → ℂ) := a ∈ (M x).mulVecLin.ker
  let q (x) (a : I → ℂ) := a ∈ Submodule.span ℂ (Set.range (W x))
  have same (v : X → I → ℂ) : (∀ᶠ x in U, p x (v x)) ↔ ∀ᶠ x in U, q x (v x) := by
    unfold p q
    rw [← span_transfer,← test,LinearMap.mem_ker,mulVecLin_apply]
    exact (mul_transfer U M v (fun _ => 0)).symm
  exact ((equivalence_transfer U p q same).and
    (equivalence_transfer U q p fun v => (same v).symm)).mono fun _ h =>
      SetLike.ext fun a => ⟨h.1 a,h.2 a⟩

end Schanuel.Base

#print axioms Schanuel.Base.bundle
#print axioms Schanuel.Base.bundle_eq
#print axioms Schanuel.Base.mul_transfer
#print axioms Schanuel.Base.span_transfer
#print axioms Schanuel.Base.equivalence_transfer
#print axioms Schanuel.Base.exactness
