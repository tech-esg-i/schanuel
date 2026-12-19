module
public import Affine.AtPoints
public import OAI.NumberTheory.Transcendence.Shared.Rank
/-! Only two directions of rank control are needed. Moving from a chosen
point to a new point may lower the full rank or raise the high-degree
rank. Both changes are harmless for the upper bound. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000

open Module
variable {I L T F : Type} [Field F] [Fintype I] [Fintype L] [Fintype T]
  [DecidableEq I] [DecidableEq T]

/-- Kill the low-degree coordinates. -/
def tail (p : Matrix T I F) := 1 - pᵀ * p

theorem tail_range (p : Matrix T I F) (sp : p * pᵀ = 1) :
    LinearMap.range (tail p).mulVecLin = p.mulVecLin.ker := by
  ext v
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  constructor
  · rintro ⟨x,rfl⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,tail,Matrix.mul_sub,Matrix.mul_one,
      ← Matrix.mul_assoc,sp,Matrix.one_mul,sub_self,zero_mulVec]
  · intro h
    refine ⟨v,?_⟩
    rw [mulVecLin_apply,tail,sub_mulVec,one_mulVec,← mulVec_mulVec,
      show p *ᵥ v = 0 from h,mulVec_zero,sub_zero]

omit [Fintype L] in
/-- The quotient dimension is the full jet rank minus the rank of the
columns of degree greater than d. No quotient basis is needed to test it. -/
theorem difference (B : Matrix L I F) (p : Matrix T I F) (sp : p * pᵀ = 1) :
    card T - imageRank B p = B.rank - (B * tail p).rank := by
  have left := p.mulVecLin.finrank_map_add_finrank_inf_ker B.mulVecLin.ker
  have right := B.mulVecLin.finrank_map_add_finrank_inf_ker p.mulVecLin.ker
  rw [inf_comm] at right
  have allB := B.mulVecLin.finrank_range_add_finrank_ker
  have allP := p.mulVecLin.finrank_range_add_finrank_ker
  have onto : Function.Surjective p.mulVecLin := by
    intro v
    exact ⟨pᵀ *ᵥ v, by rw [mulVecLin_apply,mulVec_mulVec,sp,one_mulVec]⟩
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_pi,finrank_pi] at allP
  rw [finrank_pi] at allB
  rw [imageRank,Matrix.rank,Matrix.rank,mulVecLin_mul,LinearMap.range_comp,tail_range p sp]
  omega

/-- Every minor of size rank(B)+1 vanishes at the new point. -/
def NoRise (B B' : Matrix L I F) : Prop :=
  ∀ (f : Fin (B.rank+1) → L) (g : Fin (B.rank+1) → I), (B'.submatrix f g).det = 0

/-- Just one minor of maximal size has to survive. -/
def Survives (B B' : Matrix L I F) : Prop :=
  ∃ (f : Fin B.rank → L) (g : Fin B.rank → I),
    (B.submatrix f g).det ≠ 0 ∧ (B'.submatrix f g).det ≠ 0

omit [DecidableEq I] in
theorem rank_control {B B' C C' : Matrix L I F} (low : NoRise B B') (high : Survives C C') :
    B'.rank - C'.rank ≤ B.rank - C.rank := by
  have le : B'.rank ≤ B.rank := by
    by_contra! lt
    obtain ⟨f,g,ne⟩ := (B'.le_rank_iff_minor (B.rank+1)).mp lt
    exact ne (low f g)
  obtain ⟨f,g,_,ne⟩ := high
  have := (C'.le_rank_iff_minor C.rank).mpr ⟨f,g,ne⟩
  omega

theorem one_sided {B B' : Matrix L I F} {p : Matrix T I F} (sp : p * pᵀ = 1)
    (low : NoRise B B') (high : Survives (B * tail p) (B' * tail p)) :
    card T - imageRank B' p ≤ card T - imageRank B p := by
  rw [difference _ _ sp,difference _ _ sp]
  exact rank_control low high

omit [DecidableEq I] in
theorem minor_gap {B B' : Matrix L I F}
    (gap : ∀ (s : ℕ) (f : Fin s → L) (g : Fin s → I),
      (B.submatrix f g).det = 0 ↔ (B'.submatrix f g).det = 0) :
    NoRise B B' ∧ Survives B B' := by
  constructor
  · intro f g
    apply (gap _ f g).mp
    by_contra ne
    exact Nat.not_succ_le_self _ ((B.le_rank_iff_minor _).mpr ⟨f,g,ne⟩)
  · obtain ⟨f,g,h⟩ := (B.le_rank_iff_minor _).mp le_rfl
    exact ⟨f,g,h,mt (gap _ f g).mpr h⟩

end Schanuel.Sheet

#print axioms Schanuel.Sheet.tail
#print axioms Schanuel.Sheet.tail_range
#print axioms Schanuel.Sheet.difference
#print axioms Schanuel.Sheet.NoRise
#print axioms Schanuel.Sheet.Survives
#print axioms Schanuel.Sheet.rank_control
#print axioms Schanuel.Sheet.one_sided
#print axioms Schanuel.Sheet.minor_gap
