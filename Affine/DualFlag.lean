module
public import Affine.QuotientFlag
public import Mathlib.LinearAlgebra.Dual.Lemmas
/-! Polynomial functionals on moment columns. Restrict a vanishing
functional to the plane and retain just those restrictions of degree ≤ d.
This is a linear subquotient and need not be a flag of degree-d jets. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000

open Module
section
variable {F V W T L : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup T] [Module F T]
    [AddCommGroup L] [Module F L]

def induced (S : Submodule F V) (i : W →ₗ[F] V) (p : W →ₗ[F] T) :
    Submodule F (Dual F T) := (S.dualAnnihilator.map i.dualMap).comap p.dualMap

theorem induced_iff (S : Submodule F V) (i : W →ₗ[F] V) (p : W →ₗ[F] T) (f : Dual F T) :
    f ∈ induced S i p ↔ ∃ g : Dual F V, (∀ v ∈ S, g v = 0) ∧ g.comp i = f.comp p := by
  simp only [induced,Submodule.mem_comap,Submodule.mem_map,Submodule.mem_dualAnnihilator]
  rfl

theorem induced_eq (S : Submodule F V) (i : W →ₗ[F] V) (p : W →ₗ[F] T) :
    induced S i p = ((S.comap i).map p).dualAnnihilator := by
  ext f
  rw [induced_iff, Submodule.mem_dualAnnihilator]
  constructor
  · rintro ⟨g,van,eq⟩ _ ⟨w,hw,rfl⟩
    exact (DFunLike.congr_fun eq w).symm.trans (van _ hw)
  · intro van
    let r := S.mkQ.comp i
    have mem : f.comp p ∈ LinearMap.range r.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro w hw
      change S.mkQ (i w) = 0 at hw
      exact van (p w) ⟨w, (Submodule.Quotient.mk_eq_zero S).mp hw, rfl⟩
    obtain ⟨g,hm⟩ := mem
    refine ⟨g.comp S.mkQ,?_,hm⟩
    intro v hv
    change g (S.mkQ v) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hv, map_zero]

/-- The preimage of the low-degree plane polynomials is exactly the sum
of the low-degree ambient polynomials and the vanishing ideal. -/
theorem low_plus_ideal (i : W →ₗ[F] V) (p : W →ₗ[F] T)
    (a : V →ₗ[F] L) (j : T →ₗ[F] L) (inj : Function.Injective j)
    (sq : a.comp i = j.comp p) :
    (LinearMap.range p.dualMap).comap i.dualMap =
      LinearMap.range a.dualMap ⊔ LinearMap.ker i.dualMap := by
  ext g
  rw [Submodule.mem_comap,LinearMap.mem_range,Submodule.mem_sup]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨l,rfl⟩ := LinearMap.dualMap_surjective_of_injective inj f
    have eq : i.dualMap (a.dualMap l) = i.dualMap g := by
      rw [← hf]
      change l.comp (a.comp i) = l.comp (j.comp p)
      rw [sq]
    refine ⟨a.dualMap l,⟨l,rfl⟩,g - a.dualMap l,?_,by abel⟩
    rw [LinearMap.mem_ker,map_sub,eq,sub_self]
  · rintro ⟨_,⟨l,rfl⟩,g,hg,rfl⟩
    refine ⟨j.dualMap l,?_⟩
    rw [map_add,LinearMap.mem_ker.mp hg,add_zero]
    change l.comp (j.comp p) = l.comp (a.comp i)
    rw [sq]

end
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {U : Ultrafilter ℕ} (P : ApproxData J y z U) {d D m : ℕ}


def flag (h : d ≤ D) (l : ℕ) : Submodule P.M (Dual P.M (Mon J d → P.M)) :=
  induced (vecSpan P.lift (jet D y z l))
    (affMat D (P.lift (z none) • P.Q) (vecMap P.lift z)).mulVecLin
    (cut J P.M h).mulVecLin

omit [DecidableEq ι] in
theorem duality (h : d ≤ D) (l : ℕ) :
    flag P h l = (shadow P h l).dualAnnihilator :=
  induced_eq _ _ _

omit [DecidableEq ι] in
theorem flag_dim (h : d ≤ D) (l : ℕ) :
    finrank P.M (flag P h l) = defect P h l := by
  rw [duality,defect]
  have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq (shadow P h l)
  rw [Module.finrank_pi] at eq
  omega

omit [DecidableEq ι] in
theorem antitone (h : d ≤ D) : Antitone (flag P h) := by
  intro i j le
  rw [duality,duality]
  exact Submodule.dualAnnihilator_anti
    (Submodule.map_mono (Submodule.comap_mono (vecSpan_mono P.lift (jet_mono le))))

end Schanuel.Sheet

#print axioms Schanuel.Sheet.induced
#print axioms Schanuel.Sheet.induced_iff
#print axioms Schanuel.Sheet.induced_eq
#print axioms Schanuel.Sheet.low_plus_ideal
#print axioms Schanuel.Sheet.flag
#print axioms Schanuel.Sheet.duality
#print axioms Schanuel.Sheet.flag_dim
#print axioms Schanuel.Sheet.antitone
