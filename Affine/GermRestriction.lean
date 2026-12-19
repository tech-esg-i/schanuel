module
public import Affine.JetIdeal
public import Affine.LiteralFlag
import Mathlib.Tactic.Abel

/-! # Restricting an ambient germ and projecting a jet flag

G is the ambient germ space, R the plane germ space, J the equations
of the image, and M the germs of order at least a. The only approximation
needed below is a lift, modulo M, of germs vanishing on the plane.
This is obtained in ordinary coordinates by truncating below a. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet.Sharp
open Module
open OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex
set_option maxHeartbeats 1600000

section
variable {G U : Type} [AddCommGroup G] [Module ℂ G] [AddCommGroup U] [Module ℂ U]

/-- A section of pullback on germs, preserving the order subspaces,
identifies the pullback test with the sum of the two ambient ideals. -/
theorem retract (pull : G →ₗ[ℂ] U) (extend : U →ₗ[ℂ] G)
    (back : Function.RightInverse extend pull) (M : Submodule ℂ G) (N : Submodule ℂ U)
    (down : ∀ x ∈ M, pull x ∈ N) (up : ∀ y ∈ N, extend y ∈ M) (x : G) :
    pull x ∈ N ↔ x ∈ LinearMap.ker pull ⊔ M := by
  rw [Submodule.mem_sup]
  constructor
  · intro h
    refine ⟨x-extend (pull x),?_,extend (pull x),up _ h,sub_add_cancel ..⟩
    rw [LinearMap.mem_ker,map_sub,back _,sub_self]
  · rintro ⟨y,hy,z,hz,rfl⟩
    rw [map_add,LinearMap.mem_ker.mp hy,zero_add]
    exact down z hz
end

variable {A G U R : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup G] [Module ℂ G]
    [AddCommGroup U] [Module ℂ U] [CommRing R] [Algebra ℂ R]
    {h d n : ℕ} (T : Taylor h R) (I : Submodule ℂ R)

/-- The two conditions on order a are ordinary extension of a high-order
plane germ and truncation of a germ in the plane ideal. -/
theorem restrict_iff (P : A →ₗ[ℂ] G) (ρ : G →ₗ[ℂ] R)
    (J M : Submodule ℂ G) (eqI : J.map ρ = I)
    (a : ℕ) (order : M.map ρ = LinearMap.ker (T.cut a))
    (approx : ∀ z : G, ρ z = 0 → ∃ v : A, ρ (P v) = 0 ∧ z - P v ∈ M)
    (F : Submodule ℂ A) (test : ∀ v, v ∈ F ↔ P v ∈ J ⊔ M)
    (f : Jets h (d+1)) (rep : ∃ v, ρ (P v) = T.put (d+1) f) :
    f ∈ T.flag I d a ↔ ∃ v ∈ F, ρ (P v) = T.put (d+1) f := by
  change T.cut a (T.put (d+1) f) ∈ I.map (T.cut a) ↔ _
  rw [← eqI]
  constructor
  · rintro ⟨_,⟨g,hg,rfl⟩,cg⟩
    obtain ⟨v,hv⟩ := rep
    have high : ρ (P v - g) ∈ M.map ρ := by
      rw [order,LinearMap.mem_ker,map_sub,hv,map_sub,cg,sub_self]
    obtain ⟨w,hw,ew⟩ := high
    obtain ⟨b,hb,rem⟩ := approx (P v - g - w) (by rw [map_sub,ew,sub_self])
    refine ⟨v-b,(test _).mpr ?_,by rw [map_sub,map_sub,hb,sub_zero,hv]⟩
    rw [map_sub,Submodule.mem_sup]
    exact ⟨g,hg,_,M.add_mem hw rem,by abel⟩
  · rintro ⟨v,hv,eq⟩
    obtain ⟨g,hg,w,hw,e⟩ := Submodule.mem_sup.mp ((test v).mp hv)
    have zero : ρ w ∈ M.map ρ := ⟨w,hw,rfl⟩
    rw [order,LinearMap.mem_ker] at zero
    refine ⟨ρ g,⟨g,hg,rfl⟩,?_⟩
    rw [← eq,← e,map_add,map_add,zero,add_zero]

/-- Data for one degree pair. The same T and I can be used at another
pair. These conditions mention no dimensions or mean inequalities. -/
structure Lift (T : Taylor h R) (I : Submodule ℂ R) (inc : U →ₗ[ℂ] A) (lowIdeal : Submodule ℂ U)
    (highIdeal : Submodule ℂ A) (F : ℕ → Submodule ℂ A) (d n : ℕ)
    (G : Type) [AddCommGroup G] [Module ℂ G] where
  P : A →ₗ[ℂ] G
  restrict : G →ₗ[ℂ] R
  low : U →ₗ[ℂ] Jets h (d+1)
  onto : Function.Surjective low
  square : (restrict.comp P).comp inc = (T.put (d+1)).comp low
  lowKer : LinearMap.ker low = lowIdeal
  highKer : LinearMap.ker (restrict.comp P) = highIdeal
  J : Submodule ℂ G
  image : J.map restrict = I
  M : ℕ → Submodule ℂ G
  order : ∀ l < n, (M l).map restrict = LinearMap.ker (T.cut (l+1))
  approx : ∀ l < n, ∀ z : G, restrict z = 0 →
    ∃ v : A, restrict (P v) = 0 ∧ z - P v ∈ M l
  test : ∀ l < n, ∀ v, v ∈ F l ↔ P v ∈ J ⊔ M l

theorem dimensions_of_lift {inc : U →ₗ[ℂ] A} {lowIdeal : Submodule ℂ U}
    {highIdeal : Submodule ℂ A} {F : ℕ → Submodule ℂ A}
    (L : Lift T I inc lowIdeal highIdeal F d n G) :
    finrank ℂ (U ⧸ lowIdeal) = size h d ∧
      ∀ l < n, finrank ℂ (((F l) ⊓ (LinearMap.range inc ⊔ highIdeal)).map highIdeal.mkQ)
        = T.dims I d l := by
  constructor
  · rw [← L.lowKer,L.low.quotKerEquivRange.finrank_eq,
      LinearMap.range_eq_top.mpr L.onto,finrank_top,Taylor.degree_dim]
  intro l hl
  have back : Function.LeftInverse (T.cut (d+1)) (T.put (d+1)) := T.back (d+1)
  have eq := Literal.base_eq (L.restrict.comp L.P) (T.put (d+1)) inc L.low L.onto L.square
  rw [← L.highKer,← eq]
  refine Literal.step_dim (L.restrict.comp L.P) (T.put (d+1)) back.injective (F l) (T.flag I d (l+1)) ?_
  intro f
  obtain ⟨u,rfl⟩ := L.onto f
  exact restrict_iff T I L.P L.restrict L.J (L.M l) L.image (l+1) (L.order l hl)
    (L.approx l hl) (F l) (L.test l hl) (L.low u) ⟨inc u,DFunLike.congr_fun L.square u⟩

end Schanuel.Sheet.Sharp

#print axioms Schanuel.Sheet.Sharp.retract
#print axioms Schanuel.Sheet.Sharp.restrict_iff
#print axioms Schanuel.Sheet.Sharp.Lift
#print axioms Schanuel.Sheet.Sharp.dimensions_of_lift
