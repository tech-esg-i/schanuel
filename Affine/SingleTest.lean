module
public import Affine.CutObstruction
public import Affine.MovingEnd
public import ArithmeticAssembly

/-! # A single finite test

This file reaches the two conclusions without importing Finish or the chart
comparison. The value of the positive reserve can be chosen by the arithmetic
service. Only after it is known do we choose the two polynomial degrees. -/
@[expose] public noncomputable section
namespace Schanuel.SingleTest
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Specialization MovingFlags ArithmeticPlane JetBound Flags
open Fintype (card)
open Module Places Approximation Sheet
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 500000

/-- One fixed order works for every larger lift, including the order itself. -/
theorem obstruction {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}
    (P : ApproxData J y z U) {δ : ℝ} (pos : 0 < δ) :
    ∃ d m : ℕ, 0 < d ∧ d < m ∧ ∀ D, ∀ h : d ≤ D, ¬ Bound P δ h m := by
  let N := card (Option ι)
  let q := card J
  have hq : q ≤ N := Fintype.card_le_of_injective P.pivot P.pivot_injective
  obtain ⟨L,hL,slope⟩ := FiniteBounds.choose_slope q (N.choose q) pos
  let d := Simplex.degree N L
  let m := 2*L*d
  have hd : 0 < d := Nat.succ_pos _
  refine ⟨d,m,hd,by unfold m; nlinarith,?_⟩
  intro D h budget
  have low : total P d m ≤ weight P h m := by
    simpa only [flag_dim,weight] using count_below P h m
  have count := (total_ge P d m).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right (Simplex.size (N-q) d) low)
      (Simplex.size N (m+d)))
  apply FiniteBounds.certificate pos hq hL slope count
  rw [Bound, Mon.card] at budget
  exact budget

/-- Fix the interior rate, realize one sequence and ask for the estimate
only at the degrees d and D=m, with truncation through m. -/
theorem exclude [StateSpace.Facts] [Curves.ProGalois] [Flags.Generation]
    (systems : SystemExistence) : NoCounterexample := by
  classical
  obtain ⟨good,adj,schedule⟩ := systems
  intro ι _ K y z adv
  obtain ⟨i₀,ht⟩ := adv.mov
  obtain ⟨C⟩ := @Approximation.calendar ι K (@PolynomialGap.Sheets.of_estimates)
    (@_root_.Schanuel.Estimates.sheet_orbits) (@Places.PacketBound.of_estimates)
    good adj _ y z adv i₀ ht
  obtain ⟨P,hp,_⟩ := C.realize adv ht
  let β := 1 - P.η/4
  have inside : β ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by unfold β; linarith [P.margin.2], by unfold β; linarith [P.margin.1]⟩
  have late : 1 - P.η/2 < β := by unfold β; linarith [P.margin.1]
  obtain ⟨δ,pos,available⟩ := schedule β inside
  obtain ⟨d,m,_,lt,fail⟩ := obstruction P pos
  exact fail m lt.le (scheduled P hp late available lt.le m)

theorem both : SchanuelStatement ∧ DifferentialStatement :=
  MovingEnd.both (@exclude
    (@StateSpace.Proof.proveCalculus)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@Flags.Generation.of_estimates (@Holonomy.ScalarRigidity.of_estimates))
    Specialization.SystemExistence.holds)

theorem statement : Conjecture := both.1

end Schanuel.SingleTest

#print axioms Schanuel.SingleTest.obstruction
#print axioms Schanuel.SingleTest.exclude
#print axioms Schanuel.SingleTest.both
#print axioms Schanuel.SingleTest.statement
#check (Schanuel.SingleTest.statement : OAI.NumberTheory.Transcendence.Schanuel.Conjecture)
