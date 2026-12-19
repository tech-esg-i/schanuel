module
public import Affine.AnalyticPlane

@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
open Filter Module Places Approximation Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

namespace Chart
open OAI.NumberTheory.Transcendence.Analytic
variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    (S : PolynomialGap.Family x j) (v : ℕ → ℕ) (hv : Tendsto v atTop atTop)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {i₀ : Option ι} {good : Law → Prop} {d D n : ℕ}
    (C : PacketSequence good y z i₀)
variable (ℓ : K → T)
    (slot : ∀ b ∈ Set.range y ∪ Set.range z, x (ℓ b) = (b:ℂ))
    (samp : ∀ i b, (C.day i).sample b = S.w (v i) (x ∘ j) (ℓ b))
    (adv : Counterexample y z K.val.toRingHom) (ht : Transcendental ℚ (y i₀ : ℂ))

variable (V : View K) (g : Reader K) (hg : Reads y z g)

/-- The step described without a choice of matrix presentation. -/
def IsStep (h : d ≤ D) (l i : ℕ) (p : Point S v i)
    (f : Dual ℂ (Mon (Pivots C.J) d → ℂ)) : Prop :=
  ∃ F : Dual ℂ (Mon (Option ι) D → ℂ),
    Base.vanishes V.G y z (z none) D l (parameters S v ℓ g V.b ⟨i,p⟩) F ∧
    F.comp (affMat D (plane (C.day i)) 0).mulVecLin =
      f.comp (cut (Pivots C.J) ℂ h).mulVecLin

include hv slot hg adv in
theorem represents (h : d ≤ D) (l : ℕ) :
    ∀ᶠ i in atTop, ∀ p f, f ∈ step S v C ℓ V g h l i p ↔ IsStep S v C ℓ V g h l i p f := by
  obtain ⟨δ,unit,_⟩ := V.derivations
  have r := Base.row_order V.G V.basis V.coordinate δ unit y z adv.y_ne (z none) D l
  have e := (parameter_limit S v hv ℓ slot g hg V.b).eventually r
  filter_upwards [eventually_comap.mp e] with i hi p f
  rw [step,induced_iff,IsStep]
  exact exists_congr fun F => and_congr_left' (hi ⟨i,p⟩ rfl F)

/- The marked coordinate moves on an explicit line at every point. -/
omit [Fintype ι] [DecidableEq ι] in
theorem moving_line (hit : ℓ (y i₀) ∈ Set.range j) (i : ℕ) (p : Point S v i) :
    ∃ k, HasDerivAt (fun t => S.w (v i) (Base.line k p.val t) (ℓ (y i₀))) 1 0 := by
  obtain ⟨k,hk⟩ := hit
  refine ⟨k,?_⟩
  apply ((hasDerivAt_id' (0:ℂ)).const_add (p.val k)).congr_of_eventuallyEq
  filter_upwards [(Base.line_cont k p.val).eventually
    (Metric.isOpen_ball.eventually_mem p.property)] with t ht
  rw [← hk,← Function.comp_apply (f:=S.w (v i) (Base.line k p.val t)),
    (S.sheet _).base _ ht]
  simp [Base.line]

include hv slot samp adv ht hg in
omit [DecidableEq ι] in
theorem agrees :
    ∀ᶠ i in atTop, ∀ p, ∀ a ∈ Set.range y ∪ Set.range z,
      Base.ev V.G (parameters S v ℓ g V.b ⟨i,p⟩) a = coords S v ℓ i p a := by
  have fin := (Set.finite_range y).union (Set.finite_range z)
  have ev : ∀ᶠ p in Tail S v, ∀ a ∈ fin.toFinset,
      Base.ev V.G (parameters S v ℓ g V.b p) a = coords S v ℓ p.1 p.2 a := by
    apply (eventually_all_finset _).mpr
    intro a ha
    have ea := on_base S v hv C ℓ slot samp adv ht g hg V.basis V.G V.at_base V.coordinate a
    have eb := relation S v hv C ℓ slot samp adv ht (hg a) (Regular.input a (fin.mem_toFinset.mp ha))
    filter_upwards [ea,eb] with p hp hq using hp.symm.trans hq
  filter_upwards [eventually_comap.mp ev] with i hi p a ha
  exact hi ⟨i,p⟩ rfl a (fin.mem_toFinset.mpr ha)

include hv slot samp adv ht hg in
omit [DecidableEq ι] in
theorem normalized_in_plane
    (plane0 : ∀ i, ∀ A ∈ window S v i, ∀ B ∈ window S v i,
      onPlane (C.day i) (displacement (y:=y) (z:=z) (n:=v i) S ℓ A B)) :
    ∀ᶠ i in atTop, ∀ p q : Point S v i,
      onPlane (C.day i) (Base.normalized V.G y z (z none)
        (parameters S v ℓ g V.b ⟨i,p⟩) (parameters S v ℓ g V.b ⟨i,q⟩)) := by
  filter_upwards [agrees S v hv C ℓ slot samp adv ht V g hg] with i hi p q
  have e : Base.normalized V.G y z (z none)
        (parameters S v ℓ g V.b ⟨i,p⟩) (parameters S v ℓ g V.b ⟨i,q⟩) =
      displacement (y:=y) (z:=z) (n:=v i) S ℓ p.val q.val := by
    funext a
    simp only [Base.normalized,Base.shift,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,
      smul_eq_mul,Function.comp_apply,displacement,div_eq_inv_mul]
    rw [hi p _ (.inr ⟨none,rfl⟩),hi q _ (.inr ⟨a,rfl⟩),hi p _ (.inr ⟨a,rfl⟩),
      hi q _ (.inl ⟨a,rfl⟩),hi p _ (.inl ⟨a,rfl⟩)]
    unfold coords
    ring
  rw [e]
  exact plane0 _ _ p.property _ q.property

end Chart
end Schanuel.Sheet

#print axioms Schanuel.Sheet.Chart.IsStep
#print axioms Schanuel.Sheet.Chart.represents
#print axioms Schanuel.Sheet.Chart.moving_line
#print axioms Schanuel.Sheet.Chart.agrees
#print axioms Schanuel.Sheet.Chart.normalized_in_plane
