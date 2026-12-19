/- Adapted from the profile comparison of OpenAI's JetBound.DegreeSum.
   The single-order price uses no sum of codimensions or monomial degrees. -/
module
public import Affine.TerminalFrame
public import Affine.TerminalCount
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.DegreeSum
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Length

@[expose] public noncomputable section
namespace Schanuel.Terminal
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound
open Fintype (card)
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 650000

section
variable {I D : Type} [Fintype I] [DecidableEq I]
    {u : Ultrafilter D} {d m b N : ℕ} {δ : ℝ}

/-- At the top of the two-level frame it is enough to charge the surviving
rows. A lower bound at m+1 and nonnegativity elsewhere suffice. -/
theorem survivors {T : Type} [Fintype T] (w : T → ℕ)
    (cap : ∀ j, w j ≤ m+1) {a : ℕ → ℝ}
    (nonneg : ∀ j ≤ m+1, 0 ≤ a j) (last : δ * (m+1:ℝ) ≤ a (m+1)) :
    δ * (m+1:ℝ) * (↑(Finset.univ.filter (fun j => m < w j)).card : ℝ) ≤
      ∑ j, a (w j) := by
  let H := Finset.univ.filter (fun j => m < w j)
  calc
    _ = ∑ _j ∈ H, δ * (m+1:ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_comm _ _
    _ ≤ ∑ j ∈ H, a (w j) := by
      apply Finset.sum_le_sum
      intro j hj
      have gt : m < w j := (Finset.mem_filter.mp hj).2
      rw [show w j = m+1 from le_antisymm (cap j) gt]
      exact last
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
      (fun j _ _ => nonneg _ (cap j))

/-- The dormant contribution needs just an upper bound by its last value.
All measured costs use the same degree d. -/
theorem price (z : I → ℂ) {V : Frame (Mon I d) (UltraGerm u ℂ)}
    (hp : 0 < δ) (bd : b+d ≤ N) (mn : m+1 ≤ N) (cap : ∀ j, V.degree j ≤ m+1)
    (gap : (d:ℝ)*card (Mon I d) <
      δ * (m+1:ℝ) * (↑(Finset.univ.filter (fun j => m < V.degree j)).card : ℝ))
    {a : ℕ → ℝ} (rate : Rate δ N a) :
    (graded b z V).degreeSum a < card (Mon I d) * (oneRow u b d).degreeSum a := by
  have last : δ * (m+1:ℝ) ≤ a (m+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using rate.initial _ mn
  have nn (j : ℕ) (hj : j ≤ m+1) : 0 ≤ a j :=
    le_trans (mul_nonneg hp.le (Nat.cast_nonneg _)) (rate.initial j (hj.trans mn))
  have cut : (d:ℝ)*card (Mon I d) < ∑ j, a (V.degree j) :=
    gap.trans_le (survivors V.degree cap nn last)
  have dorm : (∑ i : Mon I d, a (b+i.val.degree)) ≤ (card (Mon I d):ℝ)*a (b+d) := by
    refine le_trans (b := ∑ _i : Mon I d, a (b+d)) ?_ ?_
    · apply Finset.sum_le_sum
      intro i _
      have e : b + i.val.degree + (d-i.val.degree) = b+d := by have := i.le; omega
      have s := rate.shift (b+i.val.degree) (d-i.val.degree) (e.le.trans bd)
      rw [e] at s
      exact sub_nonneg.mp (le_trans (mul_nonneg hp.le (Nat.cast_nonneg _)) s)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [oneRow,graded,Profile.degreeSum,rate.base,Frame.map,Flags.logFrame,
    Finset.sum_sub_distrib]
  linarith only [cut,dorm]

end

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}
    (P : ApproxData J y z U) {δ : ℝ} {d m : ℕ}

/-- One invocation of the geometric bound, at the terminal order. -/
theorem gap (test : TerminalSize (card ι) δ d m) (hp : 0 < δ) :
    (d:ℝ)*card (Mon J d) < δ * (m+1:ℝ) * missed P d m := by
  have hq : card J ≤ card (Option ι) := Fintype.card_le_of_injective P.pivot P.pivot_injective
  have h := missed_ge P (m:=m) (le_refl d)
  rw [columns, slice_count, Fintype.card_fin, Nat.add_sub_of_le hq,
    Fintype.card_option, Nat.add_sub_cancel] at h
  rw [Fintype.card_option] at hq
  rw [Mon.card]
  exact test.excess hp hq h

/-- Replace every jet subspace by the single terminal space. The arrow is
valid since membership in a lower step implies membership at order m. -/
theorem certificate (test : TerminalSize (card ι) δ d m) (hp : 0 < δ)
    {D : Type} {u : Ultrafilter D} (t : Focus P u)
    {k s : LogScale u} {N b : ℕ} {X : Profile u (Mon (Option ι) d)}
    (fit : t.Fits k s) (mid : IntermediateScale k s) (mn : m+1 ≤ N) (bd : b+d ≤ N)
    (p : JetProfile y z m b X) :
    Certificate k s N δ X (momentMap d t.p t.W) (evalColumn d 0) := by
  obtain ⟨A,V,ha,hv,steps,split,width⟩ := terminal_frame P.lift P.Q _ (Focus.proj_left P)
    (pow_ne_zero d (Focus.den_ne P)) m y z (z none) d
  have upper := fun i => (ha i).trans mn
  have lower := fun i => (hv i).trans mn
  refine ⟨_,_,_,?_,?_,tame_oneRow bd,?_,t.pull_graded fit mid b split,
    t.from_lower fit p,fun _ => price _ (V:=V.map t.see) hp bd mn hv ?_⟩
  · exact tame_graded _ bd upper (fun _ _ => t.mild fit _) (fun _ _ => t.mild fit _)
  · exact tame_graded _ bd lower (fun _ _ => t.mild fit _) (fun _ _ => t.mild fit _)
  · refine ⟨.sub_one, ?_, ?_, ?_⟩
    · rw [p.weight]
      exact ShiftGE.one
    · obtain ⟨F,act,_,good⟩ := p.steps
      have ok : F.Arrow (A.map K.val.toRingHom) 1 := by
        apply arrow_of_mem (A:=A.map K.val.toRingHom) (m:=m) ha
        intro l hl v h
        rw [map_step (steps l hl),native_base,P.adv.tau]
        exact good m le_rfl v (fun i hi => h i (lt_of_le_of_lt hl hi))
      rw [act, Matrix.map_one _ (map_zero _) (map_one _)]
      intro i j inv
      exact JetBound.transport K.val.toRingHom F A ok (t.see.comp P.lift) (t.close fit.high) i j inv
    · intro i j inv
      dsimp only [graded] at inv ⊢
      rw [← p.dormant] at inv ⊢
      rw [Matrix.map_one _ (map_zero _) (map_one _)]
      rw [Frame.twist_one,Matrix.one_apply_ne (show i ≠ j by rintro rfl; exact lt_irrefl _ inv)]
      exact s.good_zero
  · have h := gap P test hp
    unfold missed at h
    rw [width] at h
    exact h

end Schanuel.Terminal

#print axioms Schanuel.Terminal.survivors
#print axioms Schanuel.Terminal.price
#print axioms Schanuel.Terminal.gap
#print axioms Schanuel.Terminal.certificate
