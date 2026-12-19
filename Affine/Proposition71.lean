module
public import Affine.MinorControl

/-! Passage from common arithmetic realizations to arbitrary points.
The existence of those realizations on the original analytic sheets is
an explicit hypothesis. The transfer does not assume any mean estimate. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000

open Filter Module Places
variable {E : Type} {L : Filter E} {X : E → Type} {q : E → ℕ}
    {r : ∀ t, X t → ℕ → ℕ} {pick : ∀ t, X t → Prop} {η : ℝ} {d n : ℕ} {good : Law → Prop}

/-- One fixed jet system represents one point of each sheet along the
refinement. All levels use the same point, test frame and conjugate. -/
def Represents (good : Law → Prop) (η : ℝ) (d n : ℕ)
    (q : E → ℕ) (r : ∀ t, X t → ℕ → ℕ) (pick : ∀ t, X t → Prop) (L : Filter E) (S : Set E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (J : Type) (_ : Fintype J) (_ : DecidableEq J) (K : IntermediateField ℚ ℂ)
    (y z : Option ι → K) (U : Ultrafilter ℕ) (P : ApproxData J y z U),
    (∀ j, good (P.μ j)) ∧ η ≤ P.η ∧
    ∃ (D : ℕ) (h : d ≤ D) (A : ℕ → Test ι K D) (v : ℕ → E),
      Tests y z D A ∧ Tendsto v U L ∧
      ∀ᶠ i in U, v i ∈ S ∧ q (v i) = card (Mon J d) ∧
        ∃ (p : X (v i)) (σ : Arch), pick (v i) p ∧ ∀ l < n, r (v i) p l = values P h A i σ l

def ConstantRanks (L : Filter E) (r : ∀ t, X t → ℕ → ℕ) (n : ℕ) :=
  ∀ᶠ t in L, ∀ p p' : X t, ∀ l < n, r t p l = r t p' l

/-- The admissible receiving points only need to maximize the step dimensions. -/
def Controls (L : Filter E) (r : ∀ t, X t → ℕ → ℕ) (pick : ∀ t, X t → Prop) (n : ℕ) :=
  ∀ᶠ t in L, ∀ p : X t, pick t p → ∀ p' : X t, ∀ l < n, r t p' l ≤ r t p l

theorem by_constant (e : ConstantRanks L r n) : Controls L r (fun _ _ => True) n :=
  e.mono fun _ ht p _ p' l hl => (ht p' p l hl).le

/-- A one-sided test that does not assume the steps are constant. -/
theorem by_minors {I H T : Type} [Fintype I] [Fintype H] [Fintype T]
    [DecidableEq I] [DecidableEq T] (p : Matrix T I ℂ) (sp : p * pᵀ = 1)
    (B : ∀ t, X t → ℕ → Matrix H I ℂ)
    (dimensions : ∀ᶠ t in L, ∀ x, ∀ l < n, r t x l = card T - imageRank (B t x l) p)
    (test : ∀ᶠ t in L, ∀ x, pick t x → ∀ x', ∀ l < n,
      NoRise (B t x l) (B t x' l) ∧
      Survives (B t x l * tail p) (B t x' l * tail p)) : Controls L r pick n := by
  filter_upwards [dimensions,test] with t dim tst
  intro x ok x' l hl
  rw [dim x' l hl,dim x l hl]
  exact one_sided sp (tst x ok x' l hl).1 (tst x ok x' l hl).2

def Refinable (good : Law → Prop) (η : ℝ) (d n : ℕ) (q : E → ℕ)
    (r : ∀ t, X t → ℕ → ℕ) (pick : ∀ t, X t → Prop) (L : Filter E) :=
  ∀ S : Set E, (∃ᶠ t in L, t ∈ S) → Represents good η d n q r pick L S

def ForLaw (good : Law → Prop) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : Type) [Fintype J] [DecidableEq J]
    (K : IntermediateField ℚ ℂ) (y z : Option ι → K) (U : Ultrafilter ℕ)
    (P : ApproxData J y z U), (∀ j, good (P.μ j)) → Paid P

theorem pointwise (pay : ForLaw good) (pos : 0 < η)
    (eq : Controls L r pick n) (spread : Refinable good η d n q r pick L) :
    ∀ᶠ t in L, ∀ p : X t, average (q t) (r t p) n ≤ (4/η)*d := by
  classical
  by_contra bad
  let S := {t : E | ¬ ∀ p : X t, average (q t) (r t p) n ≤ (4/η)*d}
  have freq : ∃ᶠ t in L, t ∈ S := by
    intro he
    exact bad (he.mono fun _ h => not_not.mp h)
  obtain ⟨ι,fi,di,J,fj,dj,K,y,z,U,P,hp,lo,D,h,A,v,a,tend,rep⟩ := spread S freq
  have bound := all_arch P (pay ι J K y z U P hp) h a n
  obtain ⟨i,⟨mem,dim,p,σ,chosen,agree⟩,he,upper⟩ := (rep.and ((tend.eventually eq).and bound)).exists
  apply mem
  intro p'
  have same : ∑ l ∈ Finset.range n, r (v i) p' l ≤ ∑ l ∈ Finset.range n, values P h A i σ l := by
    apply Finset.sum_le_sum
    intro l hl
    exact (he p chosen p' l (Finset.mem_range.mp hl)).trans_eq (agree l (Finset.mem_range.mp hl))
  have cost_le : cost P.η (card J) ≤ 4/η :=
    le_trans (sub_le_self _ (by positivity)) (div_le_div_of_nonneg_left (by norm_num) pos lo)
  rw [dim,average]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr same) (Nat.cast_nonneg _)).trans ?_
  exact (upper σ).trans (mul_le_mul_of_nonneg_right cost_le (Nat.cast_nonneg _))

theorem arbitrary (pay : ForLaw good) (pos : 0 < η)
    (eq : Controls L r pick n) (spread : Refinable good η d n q r pick L)
    [L.NeBot] (p : ∀ t, X t) :
    limsup (fun t => average (q t) (r t (p t)) n) L ≤ (4/η)*d := by
  apply limsup_le_of_le (isCoboundedUnder_le_of_le L (x:=(0:ℝ))
    (fun t => by unfold average; positivity))
  exact (pointwise pay pos eq spread).mono fun t ht => ht (p t)

/-- The coefficient for the stated change of parameter. -/
theorem parameter (pos : 0 < η) (lt : η < 1) :
    let η₀ := 3 * η / (4 + η)
    η₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ (3 - η₀) / η₀ = 4/η := by
  dsimp only
  refine ⟨⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

def Upper71 : Prop :=
  ∃ good : Law → Prop, Adjustable good ∧
    ∀ η : ℝ, 0 < η → η < 1 → ∃ η₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (d n : ℕ) (E : Type) (L : Filter E) [L.NeBot] (X : E → Type)
        (q : E → ℕ) (r : ∀ t, X t → ℕ → ℕ) (pick : ∀ t, X t → Prop),
        Controls L r pick n → Refinable good η d n q r pick L →
        ∀ p : (∀ t, X t), limsup (fun t => average (q t) (r t (p t)) n) L ≤
          ((3 - η₀)/η₀)*d

theorem transfer (upper : UniformCut) : Upper71 := by
  obtain ⟨good,adj,all⟩ := upper
  refine ⟨good,adj,?_⟩
  intro η pos lt
  obtain ⟨range,coeff⟩ := parameter pos lt
  refine ⟨_,range,?_⟩
  intro d n E L _ X q r pick eq spread p
  rw [coeff]
  exact arbitrary all pos eq spread p

end Schanuel.Sheet

#print axioms Schanuel.Sheet.Represents
#print axioms Schanuel.Sheet.ConstantRanks
#print axioms Schanuel.Sheet.Controls
#print axioms Schanuel.Sheet.by_constant
#print axioms Schanuel.Sheet.by_minors
#print axioms Schanuel.Sheet.Refinable
#print axioms Schanuel.Sheet.ForLaw
#print axioms Schanuel.Sheet.pointwise
#print axioms Schanuel.Sheet.arbitrary
#print axioms Schanuel.Sheet.parameter
#print axioms Schanuel.Sheet.Upper71
#print axioms Schanuel.Sheet.transfer
