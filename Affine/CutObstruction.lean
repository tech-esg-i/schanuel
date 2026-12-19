module
public import Affine.MeanOrder
public import Affine.DualFlag

@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
open Filter Module Places Approximation Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

/-! The low coordinates of the larger jet lie in the smaller jet.
    The direction of the inclusion matters because the plane is imposed first. -/
section
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [Algebra ℚ F]
    {d D l : ℕ} (h : d ≤ D) (y z : I → F)

theorem cut_connection (δ : Derivation ℚ F F) (w : Mon I D → F) :
    cut I F h *ᵥ nabla δ y w = nabla δ y (cut I F h *ᵥ w) := by
  funext m
  simp only [cut_vec,nabla_apply]
  rfl

theorem cut_jet :
    jet D y z l ≤ (jet d y z l).comap (cut I F h).mulVecLin := by
  refine jet_le (fun i => (jet d y z i).comap (cut I F h).mulVecLin)
    (fun _ _ e => Submodule.comap_mono (jet_mono e)) ?_ ?_
  · change cut I F h *ᵥ evalVec D z ∈ jet d y z 0
    have e : cut I F h *ᵥ evalVec D z = evalVec d z := by
      funext m
      rw [cut_vec]
      rfl
    rw [e]
    exact evalVec_mem_jet
  · intro i δ w hw
    change cut I F h *ᵥ nabla δ y w ∈ jet d y z (i+1)
    rw [cut_connection]
    exact nabla_mem_jet hw

theorem cut_extension {E : Type} [Field E] (f : F →+* E) :
    vecSpan f (jet D y z l) ≤ (vecSpan f (jet d y z l)).comap (cut I E h).mulVecLin := by
  rw [vecSpan_le_iff]
  intro w hw
  change cut I E h *ᵥ vecMap f w ∈ vecSpan f (jet d y z l)
  rw [← map_cut (J:=I) h f,← vecMap_mulVec]
  exact mem_vecSpan_of_mem f (cut_jet h y z hw)
end

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {U : Ultrafilter ℕ} (P : ApproxData J y z U) {d D m : ℕ}

theorem cut_plane (h : d ≤ D) (l : ℕ) :
    shadow P h l ≤ planeJet P.lift y z (P.lift (z none) • P.Q) d l := by
  rintro _ ⟨w,hw,rfl⟩
  unfold planeJet sectionJet at *
  rw [Submodule.mem_comap,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,
    ← cut_aff,← mulVec_mulVec]
  exact cut_extension h y z P.lift hw

theorem count_below (h : d ≤ D) (m : ℕ) :
    total P d m ≤ ∑ l ∈ Finset.range (m+1), finrank P.M (flag P h l) := by
  refine Finset.sum_le_sum fun l _ => ?_
  rw [flag_dim]
  exact Nat.sub_le_sub_left (Submodule.finrank_mono (cut_plane P h l)) _

end Schanuel.Sheet

#print axioms Schanuel.Sheet.cut_connection
#print axioms Schanuel.Sheet.cut_jet
#print axioms Schanuel.Sheet.cut_extension
#print axioms Schanuel.Sheet.cut_plane
#print axioms Schanuel.Sheet.count_below
