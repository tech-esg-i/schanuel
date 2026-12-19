module
public import Affine.DualFlag

/-! The actual affine restriction has a left inverse on moment columns.
Hence its dual realizes the prescribed chain. The first quotient
condition is exactly evaluation at the origin. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000

open Module
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {U : Ultrafilter ℕ} (P : ApproxData J y z U) {d D m : ℕ}

abbrev plane (P : ApproxData J y z U) (d : ℕ) :=
  (affMat d (P.lift (z none) • P.Q) (vecMap P.lift z)).mulVecLin

theorem plane_inj (d : ℕ) : Function.Injective (plane P d) := by
  let τ := P.lift (z none)
  let L := τ⁻¹ • Focus.proj P P.M
  have ne : τ ≠ 0 := by simpa [τ] using P.lift.injective.ne (P.adv.z_ne none)
  have left : L * (τ • P.Q) = 1 := by
    rw [Matrix.mul_smul]
    dsimp only [L]
    rw [Matrix.smul_mul,Focus.proj_left,smul_smul,mul_inv_cancel₀ ne,one_smul]
  let x := vecMap P.lift z
  have h : Function.LeftInverse (affMat d L (-(L *ᵥ x))).mulVecLin (plane P d) := by
    intro v
    change affMat d L (-(L *ᵥ x)) *ᵥ (affMat d (τ • P.Q) x *ᵥ v) = v
    rw [mulVec_mulVec,affMat_mul,left,add_neg_cancel,affMat_one,one_mulVec]
  exact h.injective

theorem chain (h : d ≤ D) :
    (LinearMap.range (cut J P.M h).mulVecLin.dualMap).comap (plane P D).dualMap =
      LinearMap.range (cut (Option ι) P.M h).mulVecLin.dualMap ⊔
      LinearMap.ker (plane P D).dualMap := by
  apply low_plus_ideal _ _ _ _ (plane_inj P d)
  rw [plane,plane,← mulVecLin_mul, ← mulVecLin_mul, cut_aff]

theorem first_shadow (h : d ≤ D) :
    shadow P h 0 = Submodule.span P.M {evalVec d (0 : J → P.M)} := by
  have eval : vecMap P.lift (evalVec D z) = plane P D (evalVec D (0 : J → P.M)) := by
    rw [plane,mulVecLin_apply,affMat_mulVec_evalVec,mulVec_zero,zero_add]
    funext i
    exact map_evalVec P.lift z i
  have drop : (cut J P.M h).mulVecLin (evalVec D (0 : J → P.M)) = evalVec d 0 := by
    funext i
    exact congrArg (fun M => M i ()) (cut_eval h (0 : J → P.M))
  change ((vecSpan P.lift (jet D y z 0)).comap (plane P D)).map _ = _
  rw [jet,vecSpan_span_singleton,eval,← Set.image_singleton,← Submodule.map_span,
    Submodule.comap_map_eq_of_injective (plane_inj P D),Submodule.map_span,Set.image_singleton,drop]

theorem first (h : d ≤ D) (f : Dual P.M (Mon J d → P.M)) :
    f ∈ flag P h 0 ↔ f (evalVec d 0) = 0 := by
  rw [duality,first_shadow,Submodule.mem_dualAnnihilator]
  constructor
  · exact fun van => van _ (Submodule.subset_span (Set.mem_singleton _))
  · intro v x hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul,v,smul_zero]

end Schanuel.Sheet

#print axioms Schanuel.Sheet.plane
#print axioms Schanuel.Sheet.plane_inj
#print axioms Schanuel.Sheet.chain
#print axioms Schanuel.Sheet.first_shadow
#print axioms Schanuel.Sheet.first
