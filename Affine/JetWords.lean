module
public import Affine.TranslateJet
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.TwoStep

@[expose] public noncomputable section
namespace Schanuel.Base
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Schanuel.JetBound
open PolyAction Matrix HolRing Filter Topology Module
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000

open OAI.NumberTheory.Transcendence.Schanuel Groups MovingFlags
variable {B I K : Type} [Fintype B] [Fintype I] [DecidableEq I]
    [Field K] [CharZero K] {D : ℕ}

/-- Padding by identities indexes all ordered partials of order at most l. -/
abbrev Word (B : Type) (l : ℕ) := Fin l → Option B

def iterate {X : Type} (f : B → X → X) (x : X) : {l : ℕ} → Word B l → X
  | 0, _ => x
  | _l+1, w => Option.elim (w 0) (iterate f x (Fin.tail w))
      (fun i => f i (iterate f x (Fin.tail w)))

def column (D : ℕ) (δ : B → Derivation ℚ K K) (y z : I → K) {l : ℕ}
    (w : Word B l) := iterate (fun j => nabla (δ j) y) (evalVec D z) w

omit [DecidableEq I] [Fintype B] in
theorem word_span (δ : B → Derivation ℚ K K)
    (gen : Submodule.span K (Set.range δ) = ⊤)
    (y z : I → K) (D l : ℕ) :
    jet D y z l = Submodule.span K (Set.range (column D δ y z (l:=l))) := by
  let S (r : ℕ) := Submodule.span K (Set.range (column D δ y z (l:=r)))
  have inc (r) (w : Word B r) : column D δ y z w ∈ S (r+1) := by
    apply Submodule.subset_span
    refine ⟨Fin.cons none w,?_⟩
    simp [column,iterate,Fin.tail_cons]
  have mono : Monotone S := monotone_nat_of_le_succ fun r => by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact inc r w
  refine le_antisymm (jet_le S mono (Submodule.subset_span ⟨(fun _ => none),rfl⟩) ?_) ?_
  · intro r Δ v hv
    apply nabla_mem_of_mem_span (mono (Nat.le_succ r)) _ hv
    rintro _ ⟨w,rfl⟩
    have all : Submodule.span K (Set.range δ) ≤
        (S (r+1)).comap (nablaL y (column D δ y z w)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply Submodule.subset_span
      refine ⟨Fin.cons (some j) w,?_⟩
      simp [column,iterate,Fin.tail_cons,nablaL]
    exact all (show Δ ∈ Submodule.span K (Set.range δ) by rw [gen]; trivial)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    induction l with
    | zero => exact evalVec_mem_jet
    | succ l ih =>
      specialize ih (Fin.tail w)
      unfold column at *
      rw [iterate]
      cases w 0
      · exact jet_mono (Nat.le_succ l) ih
      · exact nabla_mem_jet ih

def undo (D : ℕ) (t : K) (z : I → K) :=
  affMat D (t⁻¹ • (1 : Matrix I I K)) (-(t⁻¹ • z))

omit [CharZero K] in
theorem undo_right (t : K) (nz : t ≠ 0) (z : I → K) :
    affMat D (t • (1 : Matrix I I K)) z * undo D t z = 1 := by
  rw [undo,affMat_mul]
  simp [smul_smul,nz,smul_mulVec]

omit [CharZero K] in
theorem undo_left (t : K) (nz : t ≠ 0) (z : I → K) :
    undo D t z * affMat D (t • (1 : Matrix I I K)) z = 1 := by
  rw [undo,affMat_mul]
  simp [smul_smul,nz,smul_mulVec]

omit [Fintype B] in
theorem normalized_span (δ : B → Derivation ℚ K K)
    (gen : Submodule.span K (Set.range δ) = ⊤) (y z : I → K) (t : K)
    (nz : t ≠ 0) (D l : ℕ) :
    jetPreimage y z t D l = Submodule.span K
      (Set.range (fun w : Word B l => undo D t z *ᵥ column D δ y z w)) := by
  rw [jetPreimage,sectionJet,word_span δ gen]
  have e : (fun w : Word B l => undo D t z *ᵥ column D δ y z w) =
      (undo D t z).mulVecLin ∘ (column D δ y z (l:=l)) := rfl
  rw [e,Set.range_comp,← Submodule.map_span]
  ext v
  rw [Submodule.mem_map,Submodule.mem_comap]
  constructor
  · exact fun hv => ⟨_,hv,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,undo_left t nz,one_mulVec]⟩
  · rintro ⟨w,hw,rfl⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,undo_right t nz,one_mulVec]
    exact hw

end Schanuel.Base

#print axioms Schanuel.Base.Word
#print axioms Schanuel.Base.iterate
#print axioms Schanuel.Base.column
#print axioms Schanuel.Base.word_span
#print axioms Schanuel.Base.undo
#print axioms Schanuel.Base.undo_right
#print axioms Schanuel.Base.undo_left
#print axioms Schanuel.Base.normalized_span
