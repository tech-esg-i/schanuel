module
public import Affine.RankSpread
public import Affine.PlaneChain
public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Transport

/-! Specialize fixed tests in the normalized jet coordinates. Evaluate
their coefficients entry by entry. No ring homomorphism at an individual
finite index is assumed. A conjugate changes neither of the ranks. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000

open Filter Module Places
section
variable {I L T R F : Type} [Field R] [Field F] [Fintype I] [Fintype L] [Fintype T]
  [DecidableEq T]

omit [DecidableEq T] in
theorem imageRank_map (f : R →+* F) (B : Matrix L I R) (p : Matrix T I R) :
    imageRank (B.map f) (p.map f) = imageRank B p := by
  unfold imageRank
  rw [← finrank_vecSpan f (B.mulVecLin.ker.map p.mulVecLin),vecSpan_map,vecSpan_ker]

omit [DecidableEq T] [Fintype L] in
theorem induced_dim {H : Type} [Fintype H] (B : Matrix L H R)
    (M : Matrix H I R) (p : Matrix T I R) :
    finrank R (induced B.mulVecLin.ker M.mulVecLin p.mulVecLin) =
      card T - imageRank (B * M) p := by
  rw [induced_eq,imageRank,mulVecLin_mul,LinearMap.ker_comp]
  have e := Subspace.finrank_add_finrank_dualAnnihilator_eq
    ((B.mulVecLin.ker.comap M.mulVecLin).map p.mulVecLin)
  rw [Module.finrank_pi] at e
  omega
end

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {U : Ultrafilter ℕ} (P : ApproxData J y z U) {d D m : ℕ}

abbrev Test (ι : Type) (K : IntermediateField ℚ ℂ) (D : ℕ) :=
  Matrix (Mon (Option ι) D) (Mon (Option ι) D) K

def Tests (y z : Option ι → K) (D : ℕ) (A : ℕ → Test ι K D) : Prop :=
  ∀ l, (A l).mulVecLin.ker = jetPreimage y z (z none) D l

theorem tests_exist (y z : Option ι → K) (D : ℕ) : ∃ A, Tests y z D A := by
  have single (l : ℕ) : ∃ B : Test ι K D, B.mulVecLin.ker = jetPreimage y z (z none) D l := by
    obtain ⟨W,hW⟩ := (jetPreimage y z (z none) D l).exists_isCompl
    refine ⟨LinearMap.toMatrix' (W.projection _ hW.symm), ?_⟩
    ext v
    rw [LinearMap.mem_ker, mulVecLin_apply, LinearMap.toMatrix'_mulVec,
      ← LinearMap.mem_ker,Submodule.ker_projection]
  exact Classical.axiomOfChoice single

def received (h : d ≤ D) (A : Test ι K D) (n : ℕ) (σ : Arch) :
    Submodule ℂ (Dual ℂ (Mon J d → ℂ)) :=
  induced (A.map (fun x => σ (P.eval x n))).mulVecLin.ker
    ((packetMap P D n).map (Int.castRingHom ℂ)).mulVecLin (cut J ℂ h).mulVecLin

omit [DecidableEq ι] in
theorem conjugate (h : d ≤ D) (A : Test ι K D) (n : ℕ) (σ : Arch) :
    finrank ℂ (received P h A n σ) = finrank ℂ (received P h A n 1) := by
  let f := σ.toRingEquiv.toRingHom
  have same : ((packetMap P D n).map (Int.castRingHom ℂ)).map f =
      (packetMap P D n).map (Int.castRingHom ℂ) := by
    ext i j
    simp
  rw [received,received,induced_dim,induced_dim,
    ← imageRank_map f ((A.map (fun x => (1:Arch) (P.eval x n))) *
      (packetMap P D n).map (Int.castRingHom ℂ)) (cut J ℂ h),
    Matrix.map_mul,same,map_cut]
  rfl

theorem specialize (h : d ≤ D) (A : Test ι K D) (l : ℕ)
    (ha : A.mulVecLin.ker = jetPreimage y z (z none) D l) :
    ∀ᶠ n in U, ∀ σ : Arch, finrank ℂ (received P h A n σ) = finrank P.M (flag P h l) := by
  let t : Focus P U := ⟨id,tendsto_id⟩
  let B := fun n => A.map (fun x => P.eval x n)
  let M := fun n => (packetMap P D n).map (Int.castRingHom ℂ)
  let N := (Focus.den P ^ D) • affMat D P.Q 0
  have m₁ : matrixGerm U M = N.map t.see := by
    rw [show N.map t.see = _ from (t.as_seen D).symm]
    have e : momentMap D t.p t.W = matrixGerm U (packetMap P D) := by
      exact momentMap_germ D U (fun n => (P.p n : ℤ)) P.W
    rw [e]
    rfl
  have m₂ : matrixGerm U B = (A.map P.lift).map t.see := by
    ext i j : 1
    change _ = t.rho (P.lift (A i j)).val
    rw [P.lift_eq]
    rfl
  have eq : imageRank (matrixGerm U (fun n => B n * M n))
      (matrixGerm U (fun _ => cut J ℂ h)) = finrank P.M (shadow P h l) := by
    rw [matrixGerm_mul,m₁,m₂,← Matrix.map_mul,matrixGerm_const,map_cut,
      ← map_cut h t.see,imageRank_map,imageRank,mulVecLin_mul,LinearMap.ker_comp,← vecSpan_ker,ha]
    rw [shadow,← native_pull P.lift P.Q (pow_ne_zero D (Focus.den_ne P))]
  filter_upwards [rank_spread U (fun n => B n * M n) (fun _ => cut J ℂ h)] with n e
  intro σ
  rw [conjugate,received,induced_dim,flag_dim,defect]
  exact congrArg (card (Mon J d) - ·) (e.trans eq)

end Schanuel.Sheet

#print axioms Schanuel.Sheet.imageRank_map
#print axioms Schanuel.Sheet.induced_dim
#print axioms Schanuel.Sheet.Test
#print axioms Schanuel.Sheet.Tests
#print axioms Schanuel.Sheet.tests_exist
#print axioms Schanuel.Sheet.received
#print axioms Schanuel.Sheet.conjugate
#print axioms Schanuel.Sheet.specialize
