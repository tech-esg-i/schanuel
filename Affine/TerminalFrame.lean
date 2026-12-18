/- Adapted from the two pivot constructions in OpenAI's JetBound.TwoStep.
   Only the final jet is measured. See upstream/ORIGIN.md. -/
module
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.TwoStep

/-! # A frame with one terminal test

Stack the identity and a projection with prescribed kernel. Their
degrees are zero and m+1. Every step through order m now reads the
same kernel. The codimension at m is read directly on the plane. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Module Specialization MovingFlags Flags
open Fintype (card)
variable {I J K F : Type*} [Fintype I] [Fintype J] [Field K] [Field F]
  [DecidableEq I] [DecidableEq J]

theorem terminal_pair (S : Submodule K (I → K)) (m : ℕ) :
    ∃ A : Frame I K, (∀ j, A.degree j ≤ m+1) ∧
      ∀ l, l ≤ m → ∀ v, A.Mem l v ↔ v ∈ S := by
  classical
  obtain ⟨W,hW⟩ := S.exists_isCompl
  let B : Matrix I I K := LinearMap.toMatrix' (W.projection _ hW.symm)
  have hb : B.mulVecLin.ker = S := by
    unfold B
    ext v
    rw [LinearMap.mem_ker, mulVecLin_apply,
      LinearMap.toMatrix'_mulVec, ← LinearMap.mem_ker, Submodule.ker_projection]
  let P : Matrix (I ⊕ I) I K := Matrix.fromRows 1 B
  have inj : Function.Injective P.mulVecLin := by
    intro v w e
    rw [mulVecLin_apply,mulVecLin_apply] at e
    funext i
    have q : ((1 : Matrix I I K) *ᵥ v) i = ((1 : Matrix I I K) *ᵥ w) i := congrFun e (.inl i)
    simpa using q
  let G : Frame (I ⊕ I) K := ⟨Sum.elim (fun _ => 0) (fun _ => m+1),1⟩
  obtain ⟨A,ha⟩ := induce G P inj
  refine ⟨A,all_steps.mp ?_,?_⟩
  · intro v
    rw [preimage_step ha]
    apply all_steps.mpr
    rintro (i|j)
    · exact Nat.zero_le _
    · exact le_rfl
  intro l hl v
  rw [preimage_step ha]
  change (∀ i, l < G.degree i → ((1 : Matrix (I ⊕ I) (I ⊕ I) K) *ᵥ (P *ᵥ v)) i = 0) ↔ _
  rw [one_mulVec, ← hb]
  constructor
  · intro h
    exact funext fun j => h (.inr j) (Nat.lt_succ_of_le hl)
  · intro h
    rintro (i|j) hi
    · exact (Nat.not_lt_zero _ hi).elim
    · exact congrFun (show B *ᵥ v = 0 from h) j

variable [CharZero K]

theorem terminal_frame (i : K →+* F) (Q : Matrix I J F) (N : Matrix J I F) (left : N * Q = 1)
    {c : F} (c0 : c ≠ 0) (m : ℕ) (y z : I → K) (τ : K) (d : ℕ) :
    ∃ (A : Frame (Mon I d) K) (V : Frame (Mon J d) F),
      (∀ j, A.degree j ≤ m+1) ∧ (∀ j, V.degree j ≤ m+1) ∧
      (∀ l, l ≤ m → ∀ v, A.Mem l v ↔ v ∈ jetPreimage y z τ d m) ∧
      V.Inj (A.map i) (c • affMat d Q 0) ∧
      card (Mon J d) - finrank F (planeJet i y z (i τ • Q) d m) =
        (Finset.univ.filter (fun j => m < V.degree j)).card := by
  obtain ⟨A,ha,step⟩ := terminal_pair (jetPreimage y z τ d m) m
  let P := c • affMat d Q 0
  have inj : Function.Injective P.mulVecLin := by
    intro v w e
    rw [mulVecLin_apply,mulVecLin_apply,show P = c • affMat d Q 0 from rfl,smul_mulVec,smul_mulVec] at e
    exact aff_inj _ N left (smul_right_injective _ c0 e)
  obtain ⟨V,h⟩ := induce (A.map i) P inj
  have hv : ∀ j, V.degree j ≤ m+1 := all_steps.mp fun v =>
    (preimage_step h _ _).mpr ((all_steps (A := A.map i)).mpr ha _)
  refine ⟨A,V,ha,hv,step,h,?_⟩
  apply step_codim (A:=V) (l:=m)
  intro v
  rw [preimage_step h,map_step (step m le_rfl),← native_pull i Q c0]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.JetBound

#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.terminal_pair
#print axioms OAI.NumberTheory.Transcendence.Schanuel.JetBound.terminal_frame
