/- The comparison of length with a moment evaluation is adapted from
OpenAI's Specialization.Contradiction. See upstream/ORIGIN.md. -/
module
public import Affine.DirectLocal
public import Affine.FlatMargin
public import ArithmeticAssembly
public import Affine.Estimates
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Contradiction
public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Rigidity
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Generation
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Separation
public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Packing
public import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations

/-! # Flat terminal comparison for both statements

Choose one packet at each precision, one diagram at one pair of indices
and one probe on that diagram. The comparison uses the terminal jet
with a constant dormant degree and a uniform row weight. -/
@[expose] public noncomputable section
namespace Schanuel.FlatEnd
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Specialization MovingFlags ArithmeticPlane JetBound Flags MomentPacking
open Growth Growth.LimitState DiskDiagram Filter Places Kummer OAI.Analysis
open Fintype (card)
open scoped Matrix Alphabet
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 750000

theorem impossible [StateSpace.Facts]
    {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}
    {d m : ℕ} {δ : ℝ} (P : ApproxData J y z U)
    (sufficient : 2 * (d:ℝ) * card (Mon J d) < δ * m * missed P d m) (pos : 0 < δ)
    (a : Set.Ioo (0:ℝ) (P.η/2)) (e : PathDiagram y z d m)
    (s : MeasurementSystem (plan P a d) e.N δ) (σ : Mon J d → s.f.I → Arch)
    (mem : ∀ v i, σ v i ∈ P.packet (s.f.n i) (samplePoints J d v))
    (late : s.Late (e.momentTransport P a s σ) e.g.G₃ e.g.F₃) : False := by
  let t : Focus P s.f.V := ⟨_, s.f.tendsto⟩
  have fit : t.Fits s.K s.S := by
    refine ⟨fun _ => rfl, .of_forall fun i => ?_⟩
    suffices 1 - P.η ≤ s.w.β from
      Real.rpow_le_rpow_of_exponent_le ((plan P a d).one_lt_K _).le this
    refine le_trans ?_ s.w.lower.le
    change _ ≤ 1 - a.val
    linarith [P.margin.1,a.property.2]
  obtain ⟨v,stop⟩ := MomentPacking.probe P d s.f.tendsto (.of_forall fun _ => rfl) (bandwidth s)
    s.pp.center σ (fun v => .of_forall (mem v)) (fun v i => (χ (σ v i)) ^ (m+1))
    (fun v => (s.m v).x (Variation.still s.f.V e.g.G₃ e.g.F₃))
    (fun v => (s.m v).band e.r₃.tame) late
  apply stop
  have mn : m+1 ≤ e.N := by have := e.large; omega
  have cert := Schanuel.FlatMargin.certificate P sufficient pos t fit mn e.large (poised _ e)
  have get : Certificate s.K s.S e.N δ (Variation.still s.f.V e.g.G₃ e.g.F₃)
      (matrixGerm s.f.V (fun i => momentMap d (P.p (t.a i) : ℤ) (P.W (t.a i))))
      (matrixGerm s.f.V (fun _ => evalColumn (A:=J) d (0 : J → ℤ))) := by
    rw [← momentMap_germ, matrixGerm_const, map_evalColumn]
    exact cert
  have g := Certificate.length_lt (s.m v) get e.r₃.tame
  rw [show t.a = s.venue.k from rfl] at g
  exact g

theorem exclude [StateSpace.Facts] [Curves.ProGalois] [Flags.Generation]
    (systems : SelectedDiagram) : NoCounterexample := by
  classical
  obtain ⟨good,adj,serve⟩ := systems
  intro ι _ K y z adv
  obtain ⟨i₀,ht⟩ := adv.mov
  obtain ⟨C⟩ := Approximation.Sparse.sequence (@Approximation.sparse_packets ι K (@PolynomialGap.Sheets.of_estimates)
    (@_root_.Schanuel.Estimates.sheet_orbits) (@Places.PacketBound.of_estimates)
    good adj _ y z adv i₀ ht)
  obtain ⟨P,hp,_⟩ := C.realize adv ht
  obtain ⟨δ,d,m,pos,test,a,e,s,σ,mem,late⟩ := serve ι _ K y z _ P hp
  exact impossible P (Schanuel.FlatMargin.gap P test) pos a e s σ mem late

theorem exclusion : NoCounterexample :=
  @exclude
    (@StateSpace.Proof.proveCalculus)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@Flags.Generation.of_estimates (@Holonomy.ScalarRigidity.of_estimates))
    Specialization.SelectedDiagram.holds

theorem differential : DifferentialStatement := Direct.differential exclusion

theorem statement : Conjecture := schanuel_of_differential differential

end Schanuel.FlatEnd

#print axioms Schanuel.FlatEnd.impossible
#print axioms Schanuel.FlatEnd.exclude
#print axioms Schanuel.FlatEnd.exclusion
#print axioms Schanuel.FlatEnd.statement
#print axioms Schanuel.FlatEnd.differential
#check (Schanuel.FlatEnd.statement : OAI.NumberTheory.Transcendence.Schanuel.Conjecture)
#check (Schanuel.FlatEnd.differential : Schanuel.DifferentialStatement)
