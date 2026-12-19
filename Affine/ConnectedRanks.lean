module
public import Affine.Proposition71
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Matrix

/-! The gap is required only for the full test matrix. Deleting the low
columns creates no new nonzero minors. On a connected sheet the
intermediate value theorem then takes care of all points. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000

open Filter Module Places

variable {X J H : Type} [TopologicalSpace X] [PreconnectedSpace X]
    [Fintype J] [DecidableEq J] [Fintype H] {d D : ℕ}

def Gap (f : X → ℂ) := ∃ c : ℝ, 0 < c ∧ ∀ x, f x ≠ 0 → c ≤ ‖f x‖

theorem zero_pattern {f : X → ℂ} (cont : Continuous f) (gap : Gap f) (x y : X) :
    f x = 0 ↔ f y = 0 := by
  obtain ⟨c,pos,bound⟩ := gap
  have force (a b : X) (ha : f a = 0) : f b = 0 := by
    by_contra hb
    have small : ‖f a‖ ≤ c/2 := by rw [ha,norm_zero]; positivity
    have big : c/2 ≤ ‖f b‖ := by linarith [bound b hb]
    obtain ⟨p,hp⟩ := intermediate_value_univ a b cont.norm
      (show c/2 ∈ Set.Icc ‖f a‖ ‖f b‖ from ⟨small,big⟩)
    change ‖f p‖ = c/2 at hp
    have ne : f p ≠ 0 := by intro h; rw [h,norm_zero] at hp; linarith
    linarith [bound p ne]
  exact ⟨force x y,force y x⟩

omit [Fintype H] in
open scoped Classical in
theorem high_entry (h : d ≤ D) (B : Matrix H (Mon J D) ℂ) (i j) :
    (B * tail (cut J ℂ h)) i j =
      if ∃ u : Mon J d, up h u = j then 0 else B i j := by
  classical
  rw [tail,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,Matrix.sub_apply, Matrix.mul_apply]
  split
  · rename_i hit
    obtain ⟨u,rfl⟩ := hit
    simp [cut,Matrix.mul_apply,(up_inj h).eq_iff]
  · rename_i miss
    push Not at miss
    simp [cut,miss]

omit [Fintype H] in
theorem high_minor (h : d ≤ D) {s : ℕ} (f : Fin s → H) (g : Fin s → Mon J D) :
    (∀ B : Matrix H (Mon J D) ℂ, ((B * tail (cut J ℂ h)).submatrix f g).det = 0) ∨
    (∀ B : Matrix H (Mon J D) ℂ,
       ((B * tail (cut J ℂ h)).submatrix f g).det = (B.submatrix f g).det) := by
  classical
  by_cases e : ∃ j, ∃ u : Mon J d, up h u = g j
  · obtain ⟨j,u,hu⟩ := e
    left
    intro B
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    rw [Matrix.submatrix_apply,high_entry,ite_eq_left ⟨u,hu⟩]
  · right
    intro B
    congr 1
    ext i j
    rw [Matrix.submatrix_apply,high_entry,ite_eq_right (fun z => e ⟨j,z⟩)]
    rfl

def MinorGap (B : X → Matrix H (Mon J D) ℂ) :=
  ∀ s (f : Fin s → H) (g : Fin s → Mon J D), Gap (fun x => ((B x).submatrix f g).det)

theorem control_from_gap (h : d ≤ D) (B : X → Matrix H (Mon J D) ℂ)
    (c : Continuous B) (gap : MinorGap B) (x y : X) :
    NoRise (B x) (B y) ∧ Survives (B x * tail (cut J ℂ h)) (B y * tail (cut J ℂ h)) := by
  have zero (s : ℕ) (f : Fin s → H) (g : Fin s → Mon J D) :=
    zero_pattern (c.matrix_submatrix f g).matrix_det (gap s f g) x y
  refine ⟨(minor_gap zero).1,(minor_gap ?_).2⟩
  intro s f g
  rcases high_minor h f g with e | e
  · rw [e,e]
  · rw [e,e]
    exact zero s f g

def pointRank (h : d ≤ D) (B : Matrix H (Mon J D) ℂ) :=
  finrank ℂ (induced B.mulVecLin.ker (LinearMap.id) (cut J ℂ h).mulVecLin)

omit [Fintype H] in
theorem rank_formula (h : d ≤ D) (B : Matrix H (Mon J D) ℂ) :
    pointRank h B = card (Mon J d) - imageRank B (cut J ℂ h) := by
  rw [pointRank,← Matrix.mulVecLin_one,induced_dim,Matrix.mul_one]

theorem constant (h : d ≤ D) (B : X → Matrix H (Mon J D) ℂ)
    (c : Continuous B) (gap : MinorGap B) (x y : X) :
    pointRank h (B x) = pointRank h (B y) := by
  rw [rank_formula,rank_formula]
  exact le_antisymm (one_sided (cut_pad h) (control_from_gap h B c gap y x).1
    (control_from_gap h B c gap y x).2)
    (one_sided (cut_pad h) (control_from_gap h B c gap x y).1 (control_from_gap h B c gap x y).2)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : IntermediateField ℚ ℂ}
  {y z : Option ι → K} {U : Ultrafilter ℕ} (P : ApproxData J y z U)

/-- The full matrix that can be compared to the test at one chosen point. -/
def evaluation (A : Test ι K D) (i : ℕ) (σ : Arch) :=
  (A.map (fun x => σ (P.eval x i))) * ((packetMap P D i).map (Int.castRingHom ℂ))

omit [DecidableEq ι] in
theorem evaluation_rank (h : d ≤ D) (A : Test ι K D) (i : ℕ) (σ : Arch) :
    pointRank h (evaluation P A i σ) = finrank ℂ (received P h A i σ) := by
  rw [rank_formula,received,induced_dim]; rfl

theorem on_models (paid : Paid P) (h : d ≤ D) (n : ℕ)
    {A : ℕ → Test ι K D} (a : Tests y z D A)
    {Y : ℕ → Type} [∀ i, TopologicalSpace (Y i)] [∀ i, PreconnectedSpace (Y i)]
    (B : ∀ i, Y i → ℕ → Matrix (Mon (Option ι) D) (Mon J D) ℂ)
    (gap : ∀ᶠ i in U, ∀ l < n,
      Continuous (fun x => B i x l) ∧ MinorGap (fun x => B i x l))
    (matchPt : ∀ᶠ i in U, ∃ (x : Y i) (σ : Arch), ∀ l < n,
      B i x l = evaluation P (A l) i σ) :
    ∀ᶠ i in U, ∀ x : Y i,
      average (card (Mon J d)) (fun l => pointRank h (B i x l)) n ≤ cost P.η (card J) * d := by
  filter_upwards [gap,matchPt,all_arch P paid h a n] with i hi wit bound
  obtain ⟨x,σ,eq⟩ := wit
  intro y
  have e : ∑ l ∈ Finset.range n, pointRank h (B i y l) =
      ∑ l ∈ Finset.range n, values P h A i σ l := by
    apply Finset.sum_congr rfl
    intro l hl
    have lt := Finset.mem_range.mp hl
    obtain ⟨c,g⟩ := hi l lt
    exact (constant h (fun z => B i z l) c g y x).trans
      ((congrArg (pointRank h) (eq l lt)).trans (evaluation_rank P h _ i σ))
  rw [average,e]
  exact bound σ
end

def Connected71 : Prop :=
  ∃ good : Law → Prop, Adjustable good ∧
    ∀ η : ℝ, 0 < η → η < 1 → ∃ η₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (d D n : ℕ) (h : d ≤ D) (E : Type) (L : Filter E) [L.NeBot]
        (Y : E → Type) [∀ t, TopologicalSpace (Y t)] [∀ t, PreconnectedSpace (Y t)]
        (H J : Type) [Fintype H] [Fintype J] [DecidableEq J]
        (B : ∀ t, Y t → ℕ → Matrix H (Mon J D) ℂ),
        (∀ᶠ t in L, ∀ l < n, Continuous (fun x => B t x l) ∧ MinorGap (fun x => B t x l)) →
        Refinable good η d n (fun _ => card (Mon J d))
          (fun t x l => pointRank h (B t x l)) (fun _ _ => True) L →
        ∀ p : (∀ t, Y t), limsup (fun t => average (card (Mon J d))
          (fun l => pointRank h (B t (p t) l)) n) L ≤ ((3 - η₀)/η₀)*d

theorem connected (u : Upper71) : Connected71 := by
  obtain ⟨good,adj,main⟩ := u
  refine ⟨good,adj,?_⟩
  intro η pos lt
  obtain ⟨η₀,range,upper⟩ := main η pos lt
  refine ⟨η₀,range,?_⟩
  intro d D n h E L _ Y _ _ H J _ _ _ B gap spread p
  apply upper d n E L Y (fun _ => card (Mon J d)) (fun t x l => pointRank h (B t x l))
    (fun _ _ => True) _ spread p
  apply by_constant
  filter_upwards [gap] with t ht
  intro x y l hl
  exact constant h _ (ht l hl).1 (ht l hl).2 x y

end Schanuel.Sheet

#print axioms Schanuel.Sheet.Gap
#print axioms Schanuel.Sheet.zero_pattern
#print axioms Schanuel.Sheet.high_entry
#print axioms Schanuel.Sheet.high_minor
#print axioms Schanuel.Sheet.MinorGap
#print axioms Schanuel.Sheet.control_from_gap
#print axioms Schanuel.Sheet.pointRank
#print axioms Schanuel.Sheet.rank_formula
#print axioms Schanuel.Sheet.constant
#print axioms Schanuel.Sheet.evaluation
#print axioms Schanuel.Sheet.evaluation_rank
#print axioms Schanuel.Sheet.on_models
#print axioms Schanuel.Sheet.Connected71
#print axioms Schanuel.Sheet.connected
