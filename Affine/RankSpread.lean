module
public import Affine.DualFlag

/-! Exact specialization of the rank of a projected kernel. A single
pair of finite matrices witnesses a lower bound. All their equations
pass in both directions through an ultrafilter. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000

open Filter Module
variable {I L T F : Type} [Fintype I] [Fintype L] [Fintype T]
    [DecidableEq I] [DecidableEq T] [Field F]

def imageRank (B : Matrix L I F) (p : Matrix T I F) :=
  finrank F (B.mulVecLin.ker.map p.mulVecLin)

omit [Fintype L] in
theorem rank_test (B : Matrix L I F) (p : Matrix T I F) (r : ℕ) :
    r ≤ imageRank B p ↔ ∃ (X : Matrix I (Fin r) F) (Y : Matrix (Fin r) T F),
      B * X = 0 ∧ Y * (p * X) = 1 := by
  let S := B.mulVecLin.ker
  let f := p.mulVecLin.domRestrict S
  have ran : f.range = S.map p.mulVecLin := by
    ext v
    exact ⟨fun ⟨x,h⟩ => ⟨x,x.prop,h⟩,fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩
  have eq : finrank F (Fin r → F) = r := by simp
  constructor
  · intro le
    have le' : finrank F (Fin r → F) ≤ finrank F f.range := by rw [ran,eq]; exact le
    obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp le'
    obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
    let x := S.subtype.comp (s.comp g)
    have ex : p.mulVecLin.comp x = f.range.subtype.comp g := by
      apply LinearMap.ext; intro v; funext t
      exact congrFun (congrArg Subtype.val (DFunLike.congr_fun hs (g v))) t
    obtain ⟨y,hy⟩ := (p.mulVecLin.comp x).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (by rw [ex]; exact Subtype.val_injective.comp hg))
    refine ⟨x.toMatrix',y.toMatrix',?_,?_⟩
    · apply Matrix.toLin'.injective
      rw [toLin'_apply',mulVecLin_mul,toLin'_apply',mulVecLin_zero]
      apply LinearMap.ext; intro v; funext j
      change B.mulVecLin (x.toMatrix' *ᵥ v) j = 0
      rw [LinearMap.toMatrix'_mulVec]
      exact congrFun (s (g v)).prop j
    · apply Matrix.toLin'.injective
      simp only [toLin'_apply',mulVecLin_mul,mulVecLin_one]
      simpa only [← toLin'_apply',toLin'_toMatrix'] using hy
  · rintro ⟨X,Y,hb,hy⟩
    have inj : Function.Injective (p.mulVecLin.comp X.mulVecLin) := by
      have inv : Function.LeftInverse Y.mulVecLin (p.mulVecLin.comp X.mulVecLin) := by
        intro x
        rw [LinearMap.comp_apply, mulVecLin_apply,mulVecLin_apply,mulVecLin_apply,
          mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,hy,one_mulVec]
      exact inv.injective
    have mem (v : Fin r → F) : (p.mulVecLin.comp X.mulVecLin) v ∈ S.map p.mulVecLin := by
      refine ⟨X.mulVecLin v,?_,rfl⟩
      change B *ᵥ (X *ᵥ v) = 0
      rw [mulVec_mulVec,hb,zero_mulVec]
    rw [← eq]
    exact LinearMap.finrank_le_finrank_of_injective
      (f := (p.mulVecLin.comp X.mulVecLin).codRestrict _ mem)
      (fun _ _ h => inj (congrArg Subtype.val h))

theorem rank_transfer (u : Ultrafilter ℕ) (B : ℕ → Matrix L I ℂ) (p : ℕ → Matrix T I ℂ)
    (r : ℕ) :
    r ≤ imageRank (matrixGerm u B) (matrixGerm u p) ↔ ∀ᶠ n in u, r ≤ imageRank (B n) (p n) := by
  simp only [rank_test]
  constructor
  · rintro ⟨X,Y,hb,hy⟩
    obtain ⟨x,rfl⟩ := matrixGerm_surjective u X
    obtain ⟨y,rfl⟩ := matrixGerm_surjective u Y
    have e₁ : ∀ᶠ n in u, B n * x n = 0 :=
      (matrixGerm_eq (u:=u) (M:=fun n => B n * x n) (N:=fun _ => 0)).mp
        (by rw [matrixGerm_mul,matrixGerm_zero,hb])
    have e₂ : ∀ᶠ n in u, y n * (p n * x n) = 1 :=
      (matrixGerm_eq (u:=u) (M:=fun n => y n * (p n * x n)) (N:=fun _ => 1)).mp
        (by rw [matrixGerm_mul,matrixGerm_mul,matrixGerm_one,hy])
    filter_upwards [e₁,e₂] with n a b using ⟨x n,y n,a,b⟩
  · intro ev
    classical
    choose! x y e using fun n (hn : ∃ (X : Matrix I (Fin r) ℂ) (Y : Matrix (Fin r) T ℂ),
        B n * X = 0 ∧ Y * (p n * X) = 1) => hn
    refine ⟨matrixGerm u x,matrixGerm u y,?_,?_⟩
    · rw [← matrixGerm_mul,← matrixGerm_zero u]
      exact matrixGerm_congr (ev.mono fun n hn => (e n hn).1)
    · rw [← matrixGerm_mul,← matrixGerm_mul,← matrixGerm_one u]
      exact matrixGerm_congr (ev.mono fun n hn => (e n hn).2)

theorem rank_spread (u : Ultrafilter ℕ) (B : ℕ → Matrix L I ℂ) (p : ℕ → Matrix T I ℂ) :
    ∀ᶠ n in u, imageRank (B n) (p n) = imageRank (matrixGerm u B) (matrixGerm u p) := by
  let r := imageRank (matrixGerm u B) (matrixGerm u p)
  have lo := (rank_transfer u B p r).mp le_rfl
  have hi := Ultrafilter.eventually_not.mpr (mt (rank_transfer u B p (r+1)).mpr
    (Nat.not_succ_le_self r))
  filter_upwards [lo,hi] with n a b using le_antisymm (Nat.le_of_not_lt b) a

end Schanuel.Sheet

#print axioms Schanuel.Sheet.imageRank
#print axioms Schanuel.Sheet.rank_test
#print axioms Schanuel.Sheet.rank_transfer
#print axioms Schanuel.Sheet.rank_spread
