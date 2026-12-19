module
public import Affine.Cutoff

/-! Intersect the degree-D moment jets with the plane first, then truncate.
The dual space of this image is the induced polynomial filtration. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000

open Module

section
variable {I L F : Type} [Field F] [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]

theorem quotient_frame {M : Matrix L I F} (epi : ∃ R : Matrix I L F, M * R = 1) (A : Frame I F) :
    ∃ B, A.Surj B M := by
  have total (x y : F) : x ∣ y ∨ y ∣ x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact .inl ((isUnit_iff_ne_zero.mpr hx).dvd)
  obtain ⟨B, h, c, hc, R, hR, split⟩ := exists_strict_epi total epi A
  refine ⟨B, h, c⁻¹ • R, arrow_smul hR _, ?_⟩
  rw [ite_eq_right (by decide)] at split
  rw [Matrix.mul_smul, split, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem image_step {M : Matrix L I F} {A : Frame I F} {B : Frame L F}
    (s : A.Surj B M) (l : ℕ) (v : L → F) :
    B.Mem l v ↔ ∃ w, A.Mem l w ∧ M *ᵥ w = v := by
  refine ⟨surj_mem s,?_⟩
  rintro ⟨w,hw,rfl⟩
  exact arrow_mem s.1 hw
end

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {U : Ultrafilter ℕ} (P : ApproxData J y z U) {d D m : ℕ}

/-- The dual of intersecting the polynomial flag with A_d + I_D and dividing out I_D. -/
def shadow (h : d ≤ D) (l : ℕ) : Submodule P.M (Mon J d → P.M) :=
  (planeJet P.lift y z (P.lift (z none) • P.Q) D l).map (cut J P.M h).mulVecLin

def defect (h : d ≤ D) (l : ℕ) :=
  card (Mon J d) - finrank P.M (shadow P h l)

def weight (h : d ≤ D) (m : ℕ) := ∑ l ∈ Finset.range (m+1), defect P h l

def Bound (δ : ℝ) (h : d ≤ D) (m : ℕ) : Prop :=
  δ * (weight P h m : ℝ) ≤ expense (card J) δ * d * card (Mon J d)

/-- The induced flag at every level has one adapted frame, including its two
strict maps. The maps use the same plane in each degree. -/
theorem common_frame (h : d ≤ D) (m : ℕ) :
    ∃ (A : Frame (Mon (Option ι) D) K) (V : Frame (Mon J D) P.M) (W : Frame (Mon J d) P.M),
      (∀ j, A.degree j ≤ m+1) ∧ (∀ j, V.degree j ≤ m+1) ∧ (∀ j, W.degree j ≤ m+1) ∧
      (∀ l, l ≤ m → ∀ v, A.Mem l v ↔ v ∈ jetPreimage y z (z none) D l) ∧
      V.Inj (A.map P.lift) ((Focus.den P ^ D) • affMat D P.Q 0) ∧
      V.Surj W (cut J P.M h) ∧
      (∀ l, l ≤ m → ∀ v, W.Mem l v ↔ v ∈ shadow P h l) ∧
      (∑ j, W.degree j) = weight P h m := by
  obtain ⟨A,V,ha,hv,steps,inc,_⟩ := simultaneous P.lift P.Q _ (Focus.proj_left P)
    (pow_ne_zero D (Focus.den_ne P)) m y z (z none) D
  obtain ⟨W,s⟩ := quotient_frame (M:=cut J P.M h) ⟨_,cut_pad h⟩ V
  have hw : ∀ i, W.degree i ≤ m+1 := all_steps.mp fun v => by
    rw [image_step s]
    exact ⟨(cut J P.M h)ᵀ *ᵥ v,(all_steps.mpr hv) _,by rw [mulVec_mulVec,cut_pad h,one_mulVec]⟩
  have step (l : ℕ) (hl : l ≤ m) (v) : W.Mem l v ↔ v ∈ shadow P h l := by
    rw [image_step s,shadow,Submodule.mem_map]
    refine exists_congr fun x => ?_
    rw [preimage_step inc,map_step (steps l hl),← native_pull P.lift P.Q (pow_ne_zero D (Focus.den_ne P))]
    rfl
  refine ⟨A,V,W,ha,hv,hw,steps,inc,s,step,?_⟩
  rw [← layer_cake W.degree (m+1) hw]
  exact Finset.sum_congr rfl fun l hl =>
    (step_codim (step l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))).symm

end Schanuel.Sheet

#print axioms Schanuel.Sheet.quotient_frame
#print axioms Schanuel.Sheet.image_step
#print axioms Schanuel.Sheet.shadow
#print axioms Schanuel.Sheet.defect
#print axioms Schanuel.Sheet.weight
#print axioms Schanuel.Sheet.Bound
#print axioms Schanuel.Sheet.common_frame
