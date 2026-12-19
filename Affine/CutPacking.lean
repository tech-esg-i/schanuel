module
public import Affine.CutLength

/-! Packet transport across a change of degree. One packet family is used
for the whole flag. Its index set consists only of the smaller monomials. -/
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

variable {E : Type}

omit [DecidableEq ι] in
theorem cut_commutes (h : d ≤ D) {k : ℕ} {σ : Arch} (s : ℤ_[2]ˣ) (n : ℕ) (x) :
    returning n (pivotAction P D k σ s) (ComplexDigits.iAct n (cut J ℤ h)ᵀ x) =
      ComplexDigits.iAct n (cut J ℤ h)ᵀ (returning n (pivotAction P d k σ s) x) := by
  apply Specialization.returning_iAct (M:=cut J ℤ h) (N:=cut J ℤ h)
  change _ * (cut J ℤ h).map (Int.castRingHom ℤ_[2]) =
    (cut J ℤ h).map (Int.castRingHom ℤ_[2]) * _
  rw [map_cut]
  exact cut_transport h _ _ _

variable [StateSpace.Facts]

theorem gap_project (h : d ≤ D) {B : ScaledFamily E} {r n : E → ℕ}
    {v : Mon J d} {σ : E → Arch}
    (mem : ∀ᶠ i in B.U, σ i ∈ P.packet (r i) (samplePoints J d v))
    (s : E → ℤ_[2]ˣ)
    (x : LimitState B (fun i => ComplexDigits (n i) (Mon (Option ι) D)))
    (gap : let y := project P h r n x
           length y < card (Mon J d) *
             length (forward (fun i a => ComplexDigits.iAct (n i) (evalColumn d 0)ᵀ a) 1 y)) :
    let z := project P h r n (relabel
      (fun i => (returning _ (packetAction P D (r i) (σ i) (s i))).toEquiv) x)
    length z < card (Mon J d) *
      length (forward (fun i a => ComplexDigits.pAct (n i) (packetColumn P d (r i) (σ i))ᵀ a) 1 z) := by
  have h₁ := forward_relabel_square (.of_additive fun i =>
    map_add (ComplexDigits.iAct (n i) (packetMap P D (r i))ᵀ))
    (.addEquiv _) (.addEquiv _)
    (.of_eventually (mem.mono fun i hi => pivotAction_commutes P D hi (s i) (n i))) 1 x
  have h₂ := back_relabel_square (.of_additive fun i =>
    map_add (ComplexDigits.iAct (n i) (cut J ℤ h)ᵀ))
    (.addEquiv _) (.addEquiv _)
    (.of_eventually (.of_forall fun i =>
      cut_commutes P h (k := r i) (σ := σ i) (s i) (n i))) 0 (restrictedState P D r n x)
  have h₃ := forward_relabel_square (.of_additive fun i =>
    map_add (ComplexDigits.iAct (n i) (evalColumn d 0)ᵀ))
    (.addEquiv _) (.addEquiv _)
    (.of_eventually (.of_forall fun i =>
      evalColumn_commutes P d (k := r i) (σ := σ i) (s i) (n i))) 1 (project P h r n x)
  dsimp only [project, restrictedState] at h₂ h₃ ⊢
  rw [h₁, h₂, length_relabel (.addEquiv _), h₃, length_relabel (.addEquiv _)]
  exact gap

theorem clash (h : d ≤ D) {R : DiagramScale E (Mon J d)}
    (ht : Tendsto R.k R.U U)
    (hw : ∀ᶠ i in R.U, R.weight i = (Real.log (P.k (R.k i)))⁻¹)
    {b : ℕ → ℕ} (B : Bandwidth R b) (S : Center R)
    (σ : Mon J d → E → Arch)
    (mem : ∀ v, ∀ᶠ i in R.U, σ v i ∈ P.packet (R.k i) (samplePoints J d v))
    (s : Mon J d → E → ℤ_[2]ˣ)
    (x : (B.wire (Mon (Option ι) D)).States id)
    (band : ∀ v, Band 0 1 (x v))
    (rel : S.Related (B.wire (Mon (Option ι) D)) (fun v => relabel
      (fun i => (returning _ (packetAction P D (R.k i) (σ v i) (s v i))).toEquiv) (x v)))
    (gap : ∀ v, let z := project P h R.k (fun i => b (R.k i)) (x v)
       length z < card (Mon J d) *
         length (forward (fun i => ⇑(ComplexDigits.iAct (b (R.k i)) (evalColumn d 0)ᵀ)) 1 z)) :
    False := by
  let probe : (B.wire (Mon J d)).States id :=
    fun v => project P h R.k _ (relabel
      (fun i => (returning _ (packetAction P D (R.k i) (σ v i) (s v i))).toEquiv) (x v))
  have prior := S.forward rel (B.wire (Mon J D)) (fun k => ComplexDigits.iAct _ (packetMap P D k)ᵀ) 1
  have related := S.back prior (B.wire (Mon J d)) (fun _ => ComplexDigits.iAct _ (cut J ℤ h)ᵀ) 0
  obtain ⟨v,le⟩ := packet_bound P d ht hw B S σ mem probe related
    (fun v => (((band v).relabel (.addEquiv _)).forward (.of_additive fun _ => map_add _)).back
      (.of_additive fun _ => map_add _))
  exact not_lt.mpr le (gap_project P h (mem v) (s v) (x v) (gap v))

end Schanuel.Sheet

#print axioms Schanuel.Sheet.cut_commutes
#print axioms Schanuel.Sheet.gap_project
#print axioms Schanuel.Sheet.clash
#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.packet_bound
#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.evalColumn_commutes
#print axioms OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.pivotAction_commutes
