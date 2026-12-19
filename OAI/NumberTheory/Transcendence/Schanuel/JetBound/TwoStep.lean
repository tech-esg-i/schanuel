/- Modified from OpenAI, openai/math. See upstream/ORIGIN.md. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Codimension
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Pivot
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ

/-! # One adapted basis for the full jet filtration

Apply filtered pivoting twice. First embed the ambient space by the identity
and projections with prescribed kernels. Then induce the resulting filtration
on the plane. There is no separate choice of a basis for each jet order. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups Module Specialization MovingFlags Flags
open Fintype (card)
variable {I J K F : Type*} [Fintype I] [Fintype J] [Field K] [Field F]
  [DecidableEq I] [DecidableEq J]

theorem induce (A : Frame I K) (P : Matrix I J K) (inj : Function.Injective P.mulVecLin) :
    ∃ V : Frame J K, V.Inj A P := by
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective P.mulVecLin
    (LinearMap.ker_eq_bot.mpr inj)
  have mono : LinearMap.toMatrix' r * P = 1 := by
    apply Matrix.toLin'.injective
    rw [toLin'_mul,toLin'_toMatrix',toLin'_one]
    exact hr
  have total (x y : K) : x ∣ y ∨ y ∣ x := by
    by_cases hx : x = 0
    · simp [hx]
    exact .inl ((isUnit_iff_ne_zero.mpr hx).dvd)
  obtain ⟨V,h,c,hc,R,arr,eq⟩ := exists_strict_mono total ⟨_,mono⟩ A
  refine ⟨V,h,c⁻¹ • R,arrow_smul arr _,?_⟩
  rw [ite_eq_left rfl] at eq
  rw [Matrix.smul_mul,eq,smul_smul,inv_mul_cancel₀ hc,one_smul]

lemma preimage_step {A : Frame I K} {V : Frame J K} {P : Matrix I J K}
    (h : V.Inj A P) (l : ℕ) (v : J → K) :
    V.Mem l v ↔ A.Mem l (P *ᵥ v) := by
  obtain ⟨f,R,g,e⟩ := h
  refine ⟨arrow_mem f,fun hv => ?_⟩
  simpa only [mulVec_mulVec,e,one_mulVec] using arrow_mem g hv

lemma all_steps {A : Frame I K} {m : ℕ} :
    (∀ v, A.Mem m v) ↔ ∀ j, A.degree j ≤ m := by
  constructor
  · intro h j
    by_contra! hj
    have w := h (A.mat *ᵥ Pi.single j 1) j hj
    rw [mulVec_mulVec,A.coor_mul_mat,one_mulVec,Pi.single_eq_same] at w
    exact one_ne_zero w
  · exact fun h v i hi => ((h i).not_gt hi).elim

/-- Encode a finite increasing chain in an ordinary graded direct sum.
The identity component gives injectivity. The j-th test has degree j+1. -/
theorem adapt (S : ℕ → Submodule K (I → K)) (inc : Monotone S) (m : ℕ) :
    ∃ A : Frame I K, (∀ i, A.degree i ≤ m+1) ∧
      ∀ l, l ≤ m → ∀ v, A.Mem l v ↔ v ∈ S l := by
  classical
  have proj (j : Fin (m+1)) : ∃ B : Matrix I I K, B.mulVecLin.ker = S j.val := by
    obtain ⟨W,hW⟩ := (S j.val).exists_isCompl
    refine ⟨LinearMap.toMatrix' (W.projection _ hW.symm), ?_⟩
    ext v
    rw [LinearMap.mem_ker, mulVecLin_apply, LinearMap.toMatrix'_mulVec,
      ← LinearMap.mem_ker,Submodule.ker_projection]
  choose B hb using proj
  let T := I ⊕ (Fin (m+1) × I)
  let P : Matrix T I K := Matrix.fromRows 1 (of fun ji k => B ji.1 ji.2 k)
  have inj : Function.Injective P.mulVecLin := by
    intro v w e
    rw [mulVecLin_apply,mulVecLin_apply] at e
    funext i
    have q : ((1 : Matrix I I K) *ᵥ v) i = ((1 : Matrix I I K) *ᵥ w) i := congrFun e (.inl i)
    simpa using q
  let G : Frame T K := ⟨Sum.elim (fun _ => 0) (fun ji => ji.1.val+1),1⟩
  obtain ⟨A,ha⟩ := induce G P inj
  refine ⟨A,all_steps.mp ?_,?_⟩
  · intro v
    rw [preimage_step ha]
    apply all_steps.mpr
    rintro (i|⟨j,i⟩)
    · exact Nat.zero_le _
    · exact j.isLt
  intro l hl v
  rw [preimage_step ha]
  change (∀ i, l < G.degree i → ((1 : Matrix T T K) *ᵥ (P *ᵥ v)) i = 0) ↔ _
  rw [one_mulVec]
  constructor
  · intro h
    let j : Fin (m+1) := ⟨l,Nat.lt_succ_of_le hl⟩
    rw [show S l = _ from (hb j).symm]
    exact funext fun i => h (.inr (j,i)) (Nat.lt_succ_self l)
  · intro h
    rintro (i|⟨j,i⟩) hi
    · exact (Nat.not_lt_zero _ hi).elim
    · have w := inc (Nat.le_of_lt_succ hi : l ≤ j.val) h
      rw [← hb] at w
      exact congrFun (show B j *ᵥ v = 0 from w) i

variable {m : ℕ} {A : Frame I K} {S : Submodule K (I → K)}

/-- Reading the rows above degree l describes the quotient by this step. -/
def upperRows (A : Frame I K) (l : ℕ) :=
  A.coor.submatrix (fun i : {i // l < A.degree i} => i.val) id

lemma as_kernel {l : ℕ} (e : ∀ v, A.Mem l v ↔ v ∈ S) :
    S = (upperRows A l).mulVecLin.ker := by
  ext v
  rw [← e]
  exact ⟨fun p => funext fun i => p i i.prop, fun p i b => congrFun p ⟨i,b⟩⟩

lemma map_step {l : ℕ} (e : ∀ v, A.Mem l v ↔ v ∈ S) (σ : K →+* F) (v) :
    (A.map σ).Mem l v ↔ v ∈ vecSpan σ S := by
  rw [as_kernel e,vecSpan_ker]
  exact ⟨fun p => funext fun i => p i i.prop, fun p i b => congrFun p ⟨i,b⟩⟩

theorem step_codim {l : ℕ} (e : ∀ v, A.Mem l v ↔ v ∈ S) :
    card I - finrank K S = (Finset.univ.filter (fun i => l < A.degree i)).card := by
  have surj : Function.Surjective (upperRows A l).mulVecLin := by
    intro v
    let w := fun i => if h : l < A.degree i then v ⟨i,h⟩ else 0
    refine ⟨A.mat *ᵥ w,?_⟩
    funext i
    change (A.coor *ᵥ (A.mat *ᵥ w)) i.val = _
    rw [mulVec_mulVec,A.coor_mul_mat,one_mulVec]
    exact dite_eq_left i.property
  have r := (upperRows A l).mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_pi,finrank_pi,
    Fintype.card_subtype,← as_kernel e] at r
  omega

lemma arrow_of_mem {A : Frame I K} {B : Frame I K} (le : ∀ i, A.degree i ≤ m+1)
    (good : ∀ l, l ≤ m → ∀ v, B.Mem l v → A.Mem l v) : B.Arrow A 1 := by
  intro i j hlt
  dsimp only at hlt
  have hm := le i
  have b : B.Mem (B.degree j) (B.mat *ᵥ Pi.single j 1) := by
    intro k hk
    rw [mulVec_mulVec,B.coor_mul_mat,one_mulVec, Pi.single_eq_of_ne]
    exact ne_of_apply_ne _ hk.ne'
  have w := good _ (by omega) _ b i (by omega)
  rw [Frame.Twist,Matrix.mul_one]
  rw [mulVec_mulVec,mulVec_single_one] at w
  exact w

variable [CharZero K] {y z : I → K} {τ : K} {d : ℕ}

def jetPreimage (y z : I → K) (τ : K) (d m : ℕ) : Submodule K (Mon I d → K) :=
  sectionJet (jet d y z m) z (τ • 1)

lemma native_base (i : K →+* F) :
    vecSpan i (jetPreimage y z τ d m) = planeJet i y z ((i τ) • 1) d m := by
  rw [jetPreimage,sectionJet,vecSpan_comap,map_affMat,
    show (τ • (1 : Matrix I I K)).map i = i τ • 1 by
      ext; simp [Matrix.one_apply,apply_ite i]]
  rfl

omit [DecidableEq J] in
lemma native_pull (i : K →+* F) (Q : Matrix I J F) {c : F} (c0 : c ≠ 0) :
    (vecSpan i (jetPreimage y z τ d m)).comap (c • affMat d Q 0).mulVecLin =
      planeJet i y z ((i τ) • Q) d m := by
  rw [native_base]
  ext v
  simp only [planeJet,sectionJet,Submodule.mem_comap,mulVecLin_apply,
    smul_mulVec,mulVec_smul,mulVec_mulVec]
  rw [affMat_mul,mulVec_zero,zero_add,Matrix.smul_mul,Matrix.one_mul]
  exact Submodule.smul_mem_iff _ c0

/-- Number of coordinates remaining at positive layer j+1. -/
def layers {I : Type*} [Fintype I] (a : I → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => j < a i)).card

/-- Sum the entire decreasing coordinate filtration in one basis. -/
theorem layer_cake {I : Type*} [Fintype I] (a : I → ℕ) (N : ℕ) (le : ∀ i, a i ≤ N) :
    ∑ j ∈ Finset.range N, layers a j = ∑ i, a i := by
  simp only [layers, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have r : (Finset.range N).filter (fun j => j < a i) = Finset.range (a i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le (le i),h⟩⟩
  rw [← Finset.card_filter, r, Finset.card_range]

/-- Every jet level uses the same plane frame. Its degree sum counts the
actual missed dimensions through order m, including degree zero. -/
theorem simultaneous (i : K →+* F) (Q : Matrix I J F) (N : Matrix J I F) (left : N * Q = 1)
    {c : F} (c0 : c ≠ 0) (m : ℕ) (y z : I → K) (τ : K) (d : ℕ) :
    ∃ (A : Frame (Mon I d) K) (V : Frame (Mon J d) F),
      (∀ j, A.degree j ≤ m+1) ∧ (∀ j, V.degree j ≤ m+1) ∧
      (∀ l, l ≤ m → ∀ v, A.Mem l v ↔ v ∈ jetPreimage y z τ d l) ∧
      V.Inj (A.map i) (c • affMat d Q 0) ∧
      (∑ j, V.degree j) =
        ∑ l ∈ Finset.range (m+1), (card (Mon J d) - finrank F (planeJet i y z (i τ • Q) d l)) := by
  have inc : Monotone (jetPreimage y z τ d) := fun _ _ h => Submodule.comap_mono (jet_mono h)
  obtain ⟨A,ha,step⟩ := adapt _ inc m
  let P := c • affMat d Q 0
  have inj : Function.Injective P.mulVecLin := by
    intro v w e
    rw [mulVecLin_apply,mulVecLin_apply,show P = c • affMat d Q 0 from rfl,smul_mulVec,smul_mulVec] at e
    exact aff_inj _ N left (smul_right_injective _ c0 e)
  obtain ⟨V,h⟩ := induce (A.map i) P inj
  have hv : ∀ j, V.degree j ≤ m+1 := all_steps.mp fun v =>
    (preimage_step h _ _).mpr ((all_steps (A := A.map i)).mpr ha _)
  refine ⟨A,V,ha,hv,step,h,?_⟩
  rw [← layer_cake V.degree (m+1) hv]
  refine Finset.sum_congr rfl fun l hl => Eq.symm ?_
  apply step_codim (A:=V) (l:=l)
  intro v
  rw [preimage_step h,map_step (step l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))),
      ← native_pull i Q c0]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.JetBound
