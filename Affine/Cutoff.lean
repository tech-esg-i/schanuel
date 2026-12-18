module
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.DegreeSum
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Pivot

/-! Restrict moment columns from degree D to degree d. On polynomial
coefficients the transpose is the inclusion by zero padding. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000

variable {J I R S : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    {d D : ℕ} (h : d ≤ D) [CommRing R] [CommRing S]

def up (i : Mon J d) : Mon J D := ⟨i.val, i.le.trans h⟩

omit [Fintype J] [DecidableEq J] in
theorem up_inj : Function.Injective (up (J:=J) h) :=
  fun _ _ e => Mon.ext (congrArg (fun z : Mon J D => z.val) e)

def cut (J R : Type) [DecidableEq J] [CommRing R] (h : d ≤ D) :
    Matrix (Mon J d) (Mon J D) R := of fun i j => if up h i = j then 1 else 0

omit [Fintype J] in
@[simp] theorem map_cut (f : R →+* S) : (cut J R h).map f = cut J S h := by
  ext i j
  simp [cut, apply_ite f]

theorem cut_mul {L : Type} (A : Matrix (Mon J D) L R) (i j) :
    (cut J R h * A) i j = A (up h i) j := by
  simp [Matrix.mul_apply,cut]

theorem cut_vec (v : Mon J D → R) (i) : (cut J R h *ᵥ v) i = v (up h i) := by
  simp [mulVec,dotProduct,cut]

theorem cut_pad : cut J R h * (cut J R h)ᵀ = 1 := by
  ext i j
  rw [cut_mul,Matrix.transpose_apply,Matrix.one_apply]
  simp [cut,(up_inj h).eq_iff,eq_comm]

theorem cut_eval (x : J → R) : cut J R h * evalColumn D x = evalColumn d x := by
  ext i j
  rw [cut_mul]
  rfl

/-- Every row of an affine substitution uses only columns of lower or equal degree. -/
theorem cut_aff (A : Matrix I J R) (x : I → R) :
    cut I R h * affMat D A x = affMat d A x * cut J R h := by
  ext i j
  rw [cut_mul, Matrix.mul_apply]
  by_cases t : j.val.degree ≤ d
  · let k : Mon J d := ⟨j.val,t⟩
    have hk : up h k = j := Mon.ext rfl
    rw [Finset.sum_eq_single k]
    · rw [show cut J R h k j = 1 by simp [cut,hk],mul_one]
      rfl
    · intro u _ ne
      simp [cut,show up h u ≠ j from fun e => ne (up_inj h (e.trans hk.symm))]
    · simp
  · have z : affMat D A x (up h i) j = 0 := by
      by_contra hn
      exact t ((degree_le_of_affMat hn).trans i.le)
    rw [z]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    have ne : up h u ≠ j := by rintro rfl; exact t u.le
    simp [cut,ne]

/-- Truncation commutes with the actual scalar-twisted packet action. -/
theorem cut_transport (χ s : Rˣ) (x : J → R) :
    (momentTransport d χ s x).val * cut J R h =
      cut J R h * (momentTransport D χ s x).val := by
  rw [momentTransport_val,momentTransport_val,Matrix.smul_mul,Matrix.mul_smul,cut_aff]

theorem at_zero (i : Mon J d) : evalVec d (0 : J → R) i = if i = 0 then 1 else 0 := by
  split
  · subst i; exact evalVec_apply_zero _
  · rename_i hi
    have ne : ∃ j, i.val j ≠ 0 := by
      by_contra! he
      exact hi (Mon.ext (Finsupp.ext he))
    obtain ⟨j,hj⟩ := ne
    rw [evalVec_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)

end Schanuel.Sheet

#print axioms Schanuel.Sheet.up
#print axioms Schanuel.Sheet.up_inj
#print axioms Schanuel.Sheet.cut
#print axioms Schanuel.Sheet.map_cut
#print axioms Schanuel.Sheet.cut_mul
#print axioms Schanuel.Sheet.cut_vec
#print axioms Schanuel.Sheet.cut_pad
#print axioms Schanuel.Sheet.cut_eval
#print axioms Schanuel.Sheet.cut_aff
#print axioms Schanuel.Sheet.cut_transport
#print axioms Schanuel.Sheet.at_zero
