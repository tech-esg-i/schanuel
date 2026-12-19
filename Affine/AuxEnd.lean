/- Adapted from the packet and diagram construction of OpenAI's Schanuel
   development. See upstream/ORIGIN.md. -/
module
public import Affine.FlatEnd
public import Affine.AuxEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Auxiliary degree and a dimension-independent order multiplier

The auxiliary cutoff gives a strict numerical gap. Use AtRate at one interior
rate, with the chosen degree and order. All coefficients, planes, packet
transports and measured rows are those of the integrated construction. -/
@[expose] public noncomputable section
namespace Schanuel.AuxEnd
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Specialization MovingFlags ArithmeticPlane JetBound Flags MomentPacking
open Growth Growth.LimitState DiskDiagram Filter Places Kummer OAI.Analysis
open Fintype (card)
open scoped Matrix Alphabet
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 750000


theorem at_pair [StateSpace.Facts] [Curves.ProGalois] [Flags.Generation]
    {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}
    {good : Places.Law → Prop}
    (P : ApproxData J y z U) (hp : ∀ n, good (P.μ n))
    (rate : ∀ β ∈ Set.Ioo (0 : ℝ) 1, Specialization.Schedule good β ((1-β)/2)) : False := by
  let β := 1 - P.η/4
  have hβ : β ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by unfold β; linarith [P.margin.2], by unfold β; linarith [P.margin.1]⟩
  have pos : 0 < (1-β)/2 := div_pos (sub_pos.mpr hβ.2) (by norm_num)
  obtain ⟨d,m,test⟩ := Schanuel.AuxEstimate.schedule (card ι) pos
  let a : Set.Ioo (0:ℝ) (P.η/2) :=
    ⟨3*P.η/8, by constructor <;> linarith [P.margin.1]⟩
  have lo : 1 - (plan P a d).a < β := by
    change 1 - 3*P.η/8 < 1 - P.η/4
    linarith [P.margin.1]
  obtain ⟨e⟩ := PathDiagram.available P.adv d m
  obtain ⟨s,hs⟩ := rate β hβ (plan P a d) lo hp e.N
  obtain ⟨σ,mem,late⟩ := e.execute P a s hs
  exact Schanuel.FlatEnd.impossible P (Schanuel.AuxEstimate.flat_margin P test)
    pos a e s σ mem late

theorem exclude [StateSpace.Facts] [Curves.ProGalois] [Flags.Generation]
    (systems : AtRate) : NoCounterexample := by
  classical
  obtain ⟨good,adj,serve⟩ := systems
  intro ι _ K y z adv
  obtain ⟨i₀,ht⟩ := adv.mov
  obtain ⟨C⟩ := Approximation.Sparse.sequence (@Approximation.sparse_packets ι K (@PolynomialGap.Sheets.of_estimates)
    (@_root_.Schanuel.Estimates.sheet_orbits) (@Places.PacketBound.of_estimates)
    good adj _ y z adv i₀ ht)
  obtain ⟨P,hp,_⟩ := C.realize adv ht
  exact at_pair (good := good) P hp serve

theorem exclusion : NoCounterexample :=
  @exclude
    (@StateSpace.Proof.proveCalculus)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@Flags.Generation.of_estimates (@Holonomy.ScalarRigidity.of_estimates))
    Specialization.AtRate.holds

theorem differential : DifferentialStatement := Direct.differential exclusion

theorem statement : Conjecture := schanuel_of_differential differential

end Schanuel.AuxEnd

#print axioms Schanuel.AuxEnd.at_pair
#print axioms Schanuel.AuxEnd.exclude
#print axioms Schanuel.AuxEnd.exclusion
#print axioms Schanuel.AuxEnd.statement
#print axioms Schanuel.AuxEnd.differential
#check (Schanuel.AuxEnd.statement : OAI.NumberTheory.Transcendence.Schanuel.Conjecture)
#check (Schanuel.AuxEnd.differential : Schanuel.DifferentialStatement)
