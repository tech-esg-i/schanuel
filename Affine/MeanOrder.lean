module
public import Affine.Measurement
public import Affine.CutPacking

/-! Uniform budget for the induced degree-d filtration of degree-D jets.
The measured diagram can depend on the three indices. The rate cannot. -/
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

section
variable [StateSpace.Facts] [Curves.ProGalois]

theorem induced_budget {δ : ℝ} (h : d ≤ D)
    (a : Set.Ioo (0:ℝ) (P.η/2)) (e : PathDiagram y z D m)
    (s : MeasurementSystem (plan P a d) e.N δ) (hs : s.Prime) :
    Bound P δ h m := by
  by_contra hex
  let t : Focus P s.f.V := ⟨_, s.f.tendsto⟩
  have fit : t.Fits s.K s.S := by
    refine ⟨fun _ => rfl, .of_forall fun i => ?_⟩
    suffices 1 - P.η ≤ s.w.β from
      Real.rpow_le_rpow_of_exponent_le ((plan P a d).one_lt_K _).le this
    refine le_trans ?_ s.w.lower.le
    change _ ≤ 1 - a.val
    linarith [P.margin.1,a.property.2]
  obtain ⟨σ, mem, late⟩ := e.execute P a s hs
  refine clash P h s.f.tendsto (.of_forall fun _ => rfl) (bandwidth s)
    s.pp.center σ (fun v => .of_forall (mem v)) (fun v i => (χ (σ v i)) ^ (m+1))
    (fun v => (s.m v).x (Variation.still s.f.V e.g.G₃ e.g.F₃))
    (fun v => (s.m v).band e.r₃.tame) late ?_
  have mn : m+1 ≤ e.N := by have := e.large; omega
  intro v
  have len := length_lt P h hex t fit (s.m v).midscale mn e.large (poised _ e) e.r₃.tame (s.m v)
  rw [show t.a = s.venue.k from rfl] at len
  exact len

variable [Flags.Generation]

theorem scheduled {good : Places.Law → Prop} {β δ : ℝ}
    (hp : ∀ n, good (P.μ n)) (lo : 1 - P.η/2 < β) (sched : Schedule good β δ)
    (h : d ≤ D) (m : ℕ) : Bound P δ h m := by
  obtain ⟨a, ha⟩ := choose_width P.margin.1 lo
  obtain ⟨e⟩ := PathDiagram.available P.adv D m
  obtain ⟨s, hs⟩ := sched (plan P a d) ha hp e.N
  exact induced_budget P h a e s hs

end

def UniformCut : Prop :=
  ∃ good : Places.Law → Prop, Places.Adjustable good ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (J : Type) [Fintype J] [DecidableEq J] (K : IntermediateField ℚ ℂ)
      (y z : Option ι → K) (U : Ultrafilter ℕ) (P : ApproxData J y z U),
      (∀ n, good (P.μ n)) → ∀ d D, ∀ h : d ≤ D, ∀ m : ℕ, Bound P (P.η/4) h m

theorem uniform [StateSpace.Facts] [Curves.ProGalois] [Flags.Generation]
    (power : AtRate) : UniformCut := by
  obtain ⟨good, adj, rate⟩ := power
  refine ⟨good, adj, ?_⟩
  intro ι _ _ J _ _ K y z U P hp d D h m
  apply _root_.Schanuel.FiniteBounds.endpoint P.margin.2 (Fintype.card J) d
    (Fintype.card (Mon J d)) (weight P h m)
  intro β hβ lo
  exact scheduled P hp lo (rate β hβ) h m

theorem full_quotient (power : Specialization.AtRate) : UniformCut :=
  @uniform
    (@StateSpace.Proof.proveCalculus)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@Flags.Generation.of_estimates (@Holonomy.ScalarRigidity.of_estimates))
    power

omit [DecidableEq ι] in
theorem diagonal (d m : ℕ) : weight P (le_refl d) m = total P d m := by
  have idcut : cut J P.M (le_refl d) = 1 := by
    ext i j : 1
    change (if up (le_refl d) i = j then (1:P.M) else 0) = _
    simp only [show up (le_refl d) i = i from rfl, Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [defect,shadow,idcut,mulVecLin_one,Submodule.map_id]
  rfl

/-- The numerical budget is the identity-projection case. -/
theorem recover (q : UniformCut) : FixedBudget := by
  obtain ⟨good,adj,all⟩ := q
  refine ⟨good,adj,?_⟩
  intro ι _ _ J _ _ K y z U P hp d m
  have val := all ι J K y z U P hp d d le_rfl m
  rw [Bound,diagonal] at val
  exact val

end Schanuel.Sheet

#print axioms Schanuel.Sheet.induced_budget
#print axioms Schanuel.Sheet.scheduled
#print axioms Schanuel.Sheet.UniformCut
#print axioms Schanuel.Sheet.uniform
#print axioms Schanuel.Sheet.full_quotient
#print axioms Schanuel.Sheet.diagonal
#print axioms Schanuel.Sheet.recover
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram.execute
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.bandwidth
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Specialization.poised
