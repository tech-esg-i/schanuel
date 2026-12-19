module
public import Affine.GradedCut
/-! Keep just the zeroth active moment, retaining the full log frame. This
gives a lower comparison that still works after cutting the plane down. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000

variable {J : Type} [Fintype J] [DecidableEq J] {d D b N : ℕ}
    {E : Type} {u : Ultrafilter E} {k s : LogScale u}

def bottom (J : Type) [Fintype J] [DecidableEq J] (d N : ℕ) : Frame (Mon J d) ℂ :=
  ⟨fun i => if i = 0 then 0 else N,1⟩

def baseRow (u : Ultrafilter E) (d N b : ℕ) (w : J → ℂ) :=
  graded b w ((bottom J d N).map (constGerm u))

theorem tame_base (w : J → ℂ) (bd : b+d ≤ N) : (baseRow u d N b w).Tame k s N := by
  refine tame_graded w bd ?_ (LogScale.All.constGerm _).toMild (LogScale.All.constGerm _).toMild
  intro i
  change (if i = 0 then 0 else N) ≤ N
  split <;> omega

theorem bottom_surj (h : d ≤ D) (N : ℕ) :
    (bottom J D N).Surj (bottom J d N) (cut J ℂ h) := by
  have deg (i : Mon J d) : (bottom J D N).degree (up h i) = (bottom J d N).degree i := by
    have ez : up h i = 0 ↔ i = 0 := by
      change up h i = up h (0 : Mon J d) ↔ _
      exact (up_inj h).eq_iff
    simp only [bottom, ez]
  refine ⟨?_,(cut J ℂ h)ᵀ,?_,cut_pad h⟩
  · rw [Frame.Arrow,Frame.Twist, show (bottom J d N).coor = 1 by rfl,
      show (bottom J D N).mat = 1 by rfl, Matrix.one_mul,Matrix.mul_one]
    intro i j lt
    by_cases e : up h i = j
    · subst j; dsimp only at lt; rw [deg] at lt; omega
    · simp [cut,e]
  · rw [Frame.Arrow,Frame.Twist,show (bottom J D N).coor = 1 by rfl,
      show (bottom J d N).mat = 1 by rfl, Matrix.one_mul,Matrix.mul_one]
    intro j i lt
    by_cases e : up h i = j
    · subst j; dsimp only at lt; rw [deg] at lt; omega
    · simp [cut,e]

theorem base_cut (h : d ≤ D) (N b : ℕ) (w : J → ℂ) :
    (baseRow u D N b w).Surj k s (baseRow u d N b w)
      (matrixGerm u (fun _ => cut J ℤ h)) :=
  graded_cut h b w (constGerm u) (bottom_surj h N) (fun x => (s.sub_const x).toMild)

theorem eval_zero {L R : Type} [CommRing R] (M : Matrix L (Mon J d) R) (i : L) :
    (M * evalColumn d (0 : J → R)) i () = M i 0 := by
  simp [Matrix.mul_apply,evalColumn,at_zero]

theorem row_arrow (d N b : ℕ) (w : J → ℂ) :
    (oneRow u b d).Arrow k s (baseRow u d N b w) (evalColumn d 0) := by
  refine Profile.Arrow.strict ?_ (via_wt (fun i _ => Nat.le_add_right _ _)) ?_
    (via_deg (fun i _ => Nat.add_le_add_left i.le b))
  · rw [← Focus.map_evalColumn_zero d (constGerm u (A:=ℤ))]
    exact .constGerm _
  intro i j inv
  change -((if i = 0 then 0 else N : ℕ) : ℤ) - -((0:ℕ):ℤ) < 0 at inv
  have ne : i ≠ 0 := by rintro rfl; simp at inv
  have e : (baseRow u d N b w).act.coor = 1 := by
    change (1 : Matrix (Mon J d) _ ℂ).map (constGerm u) = 1
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Frame.Twist,e,Matrix.one_mul,show (oneRow u b d).act.mat = 1 from rfl,
      Matrix.mul_one,Focus.map_evalColumn_zero]
  simp [evalColumn, at_zero,ne]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {U : Ultrafilter ℕ} {P : ApproxData J y z U}

theorem base_arrow (t : Focus P u) {X : Profile u (Mon (Option ι) D)}
    (fit : t.Fits k s) (mid : IntermediateScale k s) (p : JetProfile y z m b X)
    (hX : X.Tame k s N) :
    (baseRow u D N b (algebraMap K ℂ ∘ z ∘ P.pivot)).Arrow k s X (momentMap D t.p t.W) := by
  refine ⟨t.small_momentMap D fit,?_,?_,?_⟩
  · rw [p.weight]
    intro i j lt
    by_contra ne
    have e := momentMap_degree D t.p t.W ne
    dsimp only [baseRow,graded] at lt
    omega
  · intro i j lt
    change (if j = 0 then 0 else N) < X.act.degree i at lt
    split at lt
    · rename_i hj
      subst j
      have val := (t.from_lower fit p).act i () lt
      rw [Matrix.map_mul, Focus.map_evalColumn_zero, Frame.Twist,
        show (oneRow u b D).act.mat=1 from rfl, Matrix.mul_one, ← Matrix.mul_assoc,eval_zero] at val
      have e : (baseRow u D N b (algebraMap K ℂ ∘ z ∘ P.pivot)).act.mat = 1 := by
        change (1 : Matrix (Mon J D) _ ℂ).map (constGerm u) = 1
        exact Matrix.map_one _ (map_zero _) (map_one _)
      rwa [Frame.Twist,e,Matrix.mul_one]
    · exact False.elim (lt.not_ge (hX.act_le i))
  · rw [p.dormant]
    intro i j lt
    rw [t.see_momentMap]
    exact frame_forward b D (algebraMap K ℂ ∘ z) (algebraMap K ℂ ∘ z ∘ P.pivot) _ _
      (t.mild fit _) (fun _ _ => t.mild fit _) (t.center_near fit mid) i j lt

end Schanuel.Sheet

#print axioms Schanuel.Sheet.bottom
#print axioms Schanuel.Sheet.baseRow
#print axioms Schanuel.Sheet.tame_base
#print axioms Schanuel.Sheet.bottom_surj
#print axioms Schanuel.Sheet.base_cut
#print axioms Schanuel.Sheet.eval_zero
#print axioms Schanuel.Sheet.row_arrow
#print axioms Schanuel.Sheet.base_arrow
