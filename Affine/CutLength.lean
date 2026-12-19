module
public import Affine.RowBound
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Length
public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Packing
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Adjunction
public import OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Maps

/-! Restrict the large state to the plane, then pull it back along the
transpose of truncation. The row and the upper estimate meet at degree d. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000
open Growth Growth.LimitState DiskDiagram Filter Places Kummer OAI.Analysis
open scoped Matrix Alphabet
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {U : Ultrafilter ℕ} (P : ApproxData J y z U) {d D m : ℕ}

variable [StateSpace.Facts] {E : Type} {B : ScaledFamily E} {k s : LogScale B.U}
    {N R b : ℕ} {δ : ℝ}

abbrev project (h : d ≤ D) (r n : E → ℕ)
    (x : LimitState B (fun i => ComplexDigits (n i) (Mon (Option ι) D))) :
    LimitState B (fun i => ComplexDigits (n i) (Mon J d)) :=
  back (fun _ => ComplexDigits.iAct _ (cut J ℤ h)ᵀ) 0 (restrictedState P D r n x)

theorem length_lt (h : d ≤ D) (excess : ¬ Bound P δ h m)
    (t : Focus P B.U) {X : Profile B.U (Mon (Option ι) D)}
    (fit : t.Fits k s) (mid : IntermediateScale k s) (mn : m+1 ≤ N) (bd : b+D ≤ N)
    (p : JetProfile y z m b X) (hX : X.Tame k s N) (F : Measurement B k s N R δ) :
    let Z := project P h t.a (screen k R) (F.x X)
    length Z < card (Mon J d) *
      length (forward (fun _ => ComplexDigits.iAct _ (evalColumn d 0)ᵀ) 1 Z) := by
  intro Z
  obtain ⟨A,V,W,ha,hv,hw,steps,inc,sur,_,wt⟩ := common_frame P h m
  let w := algebraMap K ℂ ∘ z ∘ P.pivot
  let C := graded b (algebraMap K ℂ ∘ z) ((A.map P.lift).map t.see)
  let L := graded b w (V.map t.see)
  let H := graded b w (W.map t.see)
  have bd' : b+d ≤ N := by omega
  have hc : C.Tame k s N :=
    tame_graded _ bd (fun i => (ha i).trans mn) (fun _ _ => t.mild fit _) (fun _ _ => t.mild fit _)
  have hl : L.Tame k s N :=
    tame_graded _ bd (fun i => (hv i).trans mn) (fun _ _ => t.mild fit _) (fun _ _ => t.mild fit _)
  have hh : H.Tame k s N :=
    tame_graded _ bd' (fun i => (hw i).trans mn) (fun _ _ => t.mild fit _) (fun _ _ => t.mild fit _)
  have widen : X.Arrow k s C 1 := by
    refine ⟨.sub_one, ?_, ?_, ?_⟩
    · rw [p.weight]
      exact ShiftGE.one
    · obtain ⟨F₀,act,_,good⟩ := p.steps
      have ok : F₀.Arrow (A.map K.val.toRingHom) 1 := by
        apply arrow_of_mem (A:=A.map K.val.toRingHom) (m:=m) ha
        intro l l0 v mem
        rw [map_step (steps l l0),native_base,P.adv.tau]
        exact good l l0 v mem
      rw [act, Matrix.map_one _ (map_zero _) (map_one _)]
      intro i j inv
      exact JetBound.transport K.val.toRingHom F₀ A ok (t.see.comp P.lift)
        (t.close fit.high) i j inv
    · intro i j inv
      dsimp only [C,graded] at inv ⊢
      rw [← p.dormant] at inv ⊢
      rw [Matrix.map_one _ (map_zero _) (map_one _)]
      rw [Frame.twist_one,Matrix.one_apply_ne (show i ≠ j by rintro rfl; exact lt_irrefl _ inv)]
      exact s.good_zero
  let M := fun i => packetMap P D (t.a i)
  have eq : matrixGerm B.U M = momentMap D t.p t.W := by
    dsimp only [M,packetMap]
    rw [← momentMap_germ]; rfl
  have inj : L.Inj k s C (matrixGerm B.U M) := eq.symm ▸ t.pull_graded fit mid b inc
  have q : B.QuasiAdditive (fun i => ComplexDigits.iAct (screen k R i) (M i)ᵀ) :=
    .of_additive fun _ => map_add _
  have qc : B.QuasiAdditive (fun i => ComplexDigits.iAct (screen k R i) (cut J ℤ h)ᵀ) :=
    .of_additive fun _ => map_add _
  have cap : Z ≤ F.x H := by
    have ps : L.Surj k s H (matrixGerm B.U (fun _ => cut J ℤ h)) :=
      graded_cut h b w t.see sur (t.mild fit)
    rw [← F.back hl hh ps, ← F.forward hl hc inj]
    exact back_mono qc (forward_mono q (F.le hX hc widen) _) _
  have hu : (baseRow B.U D N b w).Tame k s N := tame_base _ bd
  have hv' : (baseRow B.U d N b w).Tame k s N := tame_base _ bd'
  have low : F.x (baseRow B.U d N b w) ≤ Z := by
    rw [← F.back hu hv' (base_cut h N b w)]
    apply back_mono qc _ _
    have ag : (baseRow B.U D N b w).Arrow k s X (matrixGerm B.U M) := by
      rw [eq]; exact base_arrow t fit mid p hX
    exact (F.arrow hu hX ag).le_forward (F.band hu).upper
  have ht : (oneRow B.U b d).Tame k s N := tame_oneRow bd'
  have line : F.x (oneRow B.U b d) ≤
      forward (fun i => ComplexDigits.iAct _ (evalColumn d 0)ᵀ) 1 Z := by
    have ra : (oneRow B.U b d).Arrow k s (baseRow B.U d N b w)
        (matrixGerm B.U (fun _ => evalColumn d (0 : J → ℤ))) := by
      rw [matrixGerm_const,Focus.map_evalColumn_zero]
      exact row_arrow d N b w
    exact ((F.arrow ht hv' ra).le_forward (F.band ht).upper).trans
      (forward_mono (.of_additive fun _ => map_add _) low _)
  have cost : H.degreeSum F.a < card (Mon J d) * (oneRow B.U b d).degreeSum F.a := by
    apply price_graded w (A:=W.map t.see) bd' (fun i => (hw i).trans mn) _ (pay_rate F)
    change _ < δ * (↑(∑ j, W.degree j) : ℝ)
    rw [wt]
    exact lt_of_not_ge excess
  exact (length_mono cap).trans_lt ((lt_wire F hh ht cost).trans_le
    (mul_le_mul_of_nonneg_left (length_mono line) (Nat.cast_nonneg _)))

end Schanuel.Sheet

#print axioms Schanuel.Sheet.project
#print axioms Schanuel.Sheet.length_lt
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.transport
