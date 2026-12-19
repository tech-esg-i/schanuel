module
public import Affine.QuotientFlag
/-! Two different sections of the same integral projection. The log frame
section respects the dormant filtration as well as weights. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000

variable {J : Type} [Fintype J] [DecidableEq J] {d D : ℕ}
    (h : d ≤ D) (b : ℕ) (w : J → ℂ)

theorem log_cut :
    (logFrame b D w).Twist (logFrame b d w) (cut J ℂ h) = cut J ℂ h := by
  have a : (logFrame b d w).coor * cut J ℂ h = cut J ℂ h * (logFrame b D w).coor := by
    rw [logFrame_coor,logFrame_coor,Matrix.smul_mul,Matrix.mul_smul,cut_aff]
  rw [Frame.Twist,a,Matrix.mul_assoc,Frame.coor_mul_mat,Matrix.mul_one]

theorem log_arrow : (logFrame b D w).Arrow (logFrame b d w) (cut J ℂ h) := by
  rw [Frame.Arrow, log_cut]
  intro i j e
  dsimp only [logFrame] at e
  by_cases hit : up h i = j
  · subst j; dsimp only [up] at e; omega
  · simp [cut,hit]

theorem log_section :
    ∃ S : Matrix (Mon J D) (Mon J d) ℂ, cut J ℂ h * S = 1 ∧
      PreservesWeights (logFrame b d w).degree (logFrame b D w).degree S ∧
      (logFrame b d w).Arrow (logFrame b D w) S := by
  let A := logFrame b D w
  let B := logFrame b d w
  let T := cut J ℂ h
  have commute : T * A.mat = B.mat * T := by
    have e : A.Twist B T = T := log_cut h b w
    have u := A.untwist B T
    rw [e] at u
    rw [← u,Matrix.mul_assoc,A.coor_mul_mat,Matrix.mul_one]
    rw [u]
  have eqdeg (i : Mon J D) (j : Mon J d) (ne : Tᵀ i j ≠ 0) :
      A.degree i = B.degree j := by
    have e : up h j = i := by by_contra hn; exact ne (by simp [T,cut,hn])
    subst i; rfl
  refine ⟨A.mat * Tᵀ * B.coor,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, commute, Matrix.mul_assoc B.mat T Tᵀ,
        show T * Tᵀ = 1 from cut_pad h, Matrix.mul_one,B.mat_mul_coor]
  · have ht : PreservesWeights B.degree A.degree Tᵀ := by
      intro i j l; by_contra ne
      change (A.degree i : ℤ) - B.degree j < 0 at l
      rw [eqdeg i j ne] at l; omega
    exact ((logFrame_weighs b D w).mul_zero ht).mul_zero (logFrame_weighs b d w).coor
  · change PreservesFlag B.degree A.degree (B.Twist A _)
    rw [Frame.twist_untwist]
    intro i j l; by_contra ne
    change -(A.degree i : ℤ) - -(B.degree j : ℤ) < 0 at l
    rw [eqdeg i j ne] at l; omega

variable {E : Type} {u : Ultrafilter E} {k s : LogScale u}
    {R : Type} [Field R] (f : R →+* UltraGerm u ℂ)

/-- Project the active, weight and dormant structures simultaneously.
The section in active coordinates is allowed to differ from the weight section. -/
theorem graded_cut {A : Frame (Mon J D) R} {B : Frame (Mon J d) R}
    (sur : A.Surj B (cut J R h)) (mild : ∀ x, s.Mild (f x)) :
    (graded b w (A.map f)).Surj k s (graded b w (B.map f))
      (matrixGerm u (fun _ => cut J ℤ h)) := by
  obtain ⟨a,T,ta,tq⟩ := sur
  obtain ⟨S,hs,wt,arr⟩ := log_section h b w
  refine ⟨Profile.Arrow.strict (LogScale.All.constGerm _) ?_ ?_ ?_,?_,?_⟩
  · rw [matrixGerm_const,map_cut]
    intro i j lt
    change ((b+i.val.degree:ℕ):ℤ) - ((b+j.val.degree:ℕ):ℤ) < 0 at lt
    by_cases eq : up h i = j
    · subst j; dsimp only [up] at lt; omega
    · simp [cut,eq]
  · rw [matrixGerm_const,map_cut,map_cut,← map_cut h f]
    exact arrow_map a f
  · rw [matrixGerm_const,map_cut,map_cut,← map_cut h (constGerm u (A:=ℂ))]
    exact arrow_map (log_arrow h b w) _
  · refine ⟨T.map f,?_,fun i j => mild _,arrow_map ta _⟩
    rw [matrixGerm_const,map_cut,map_cut,← map_cut h f,← Matrix.map_mul,tq,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · refine ⟨S.map (constGerm u),?_,LogScale.All.constGerm _,
      wt.map' _ (map_zero (constGerm u)),arrow_map arr _⟩
    rw [matrixGerm_const,map_cut,map_cut,← map_cut h (constGerm u (A:=ℂ)),
      ← Matrix.map_mul,hs,Matrix.map_one _ (map_zero _) (map_one _)]

end Schanuel.Sheet

#print axioms Schanuel.Sheet.log_cut
#print axioms Schanuel.Sheet.log_arrow
#print axioms Schanuel.Sheet.log_section
#print axioms Schanuel.Sheet.graded_cut
