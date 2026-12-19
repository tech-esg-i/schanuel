module
public import Affine.AnalyticComparison
public import Affine.LiteralFlag

/-! The measured objects can be defined before introducing a packet.
The denominator is the dimension of A_d / I_d. The numerator is computed
inside A_D / I_D by first intersecting with A_d + I_D. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet.Paper
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
open Filter Module Places Approximation Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 600000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {d D : ℕ}

/-- The dimensions of the original quotient and one of its flag steps. -/
def dimQ (B : Matrix I J ℂ) (d : ℕ) : ℕ :=
  finrank ℂ (Poly.Space I d ⧸ LinearMap.ker (Poly.restrict B d))

def dimF (B : Matrix I J ℂ) (h : d ≤ D) (F : Submodule ℂ (Poly.Space I D)) : ℕ :=
  let I_D := LinearMap.ker (Poly.restrict B D)
  finrank ℂ ((F ⊓ (LinearMap.range (Poly.extend I h) ⊔ I_D)).map I_D.mkQ)

theorem dimensions (B : Matrix I J ℂ) {L : Matrix J I ℂ} (left : L * B = 1)
    (h : d ≤ D) (M : Submodule ℂ (Mon I D → ℂ)) :
    dimQ B d = card (Mon J d) ∧
    dimF B h M.dualAnnihilator =
      finrank ℂ (induced M (affMat D B 0).mulVecLin (cut J ℂ h).mulVecLin) := by
  have hr := Poly.restrict_surjective B left D
  have he := Poly.extend_injective J h
  constructor
  · exact (Literal.plane_identification B left h).symm.trans
      ((Literal.quotient_dim _ _ hr he).trans (Poly.space_dim J d))
  · change finrank ℂ ((M.dualAnnihilator ⊓ (LinearMap.range (Poly.extend I h) ⊔
        LinearMap.ker (Poly.restrict B D))).map (LinearMap.ker (Poly.restrict B D)).mkQ) = _
    rw [← Literal.plane_base B left h]
    exact Literal.step_dim (Poly.restrict B D) (Poly.extend J h) he M.dualAnnihilator
      (induced M (affMat D B 0).mulVecLin (cut J ℂ h).mulVecLin) (fun _ => Iff.rfl)

variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    (S : PolynomialGap.Family x j)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} (y z : Option ι → K)
    (ℓ : K → T) (V : Chart.View K) (g : Reader K)

/-- Evaluation takes place on the full analytic branch at the coordinates
of the given sheet point. In particular it uses all base derivatives. -/
def ambient (D l i : ℕ) (p : Chart.Point S id i) :=
  (Base.jets V.G y z (z none) D l
    (Chart.parameters S id ℓ g V.b ⟨i,p⟩)).dualAnnihilator

/-- Sum over l = 0,...,n-1. Step number l+1 tests orders through l. -/
def mean (d n i : ℕ) {J : Type} [Fintype J] [DecidableEq J]
    (B : Matrix (Option ι) J ℂ) (p : Chart.Point S id i) : ℝ :=
  average (dimQ B d)
    (fun l => dimF B (le_max_left d (n-1)) (ambient S y z ℓ V g (max d (n-1)) l i p)) n

variable {y z} {i₀ : Option ι} {good : Law → Prop}

theorem mean_eq (C : PacketSequence good y z i₀) (v : ℕ → ℕ) (d n i : ℕ)
    (p : Chart.Point S v i) :
    mean S y z ℓ V g d n (v i) (Chart.plane (C.day i)) p =
    Chart.analyticMean S v C ℓ V g (le_max_left d (n-1)) n i p := by
  obtain ⟨L,left⟩ := Poly.left_of_pivots (Orbit.col C.J) (Chart.pivots (C.day i))
  let h := le_max_left d (n-1)
  have e (l : ℕ) := dimensions _ left h (Base.jets V.G y z (z none) (max d (n-1)) l
    (Chart.parameters S v ℓ g V.b ⟨i,p⟩))
  unfold mean Chart.analyticMean
  rw [(e 0).1]
  exact congrArg (fun r => average (card (Mon (Pivots C.J) d)) r n)
    (funext fun l => (e l).2)

variable (slot : ∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a:ℂ))
    (adv : Counterexample y z K.val.toRingHom) (hg : Reads y z g)

include slot adv hg in
/-- The ambient order condition is the scalar analytic derivative test
on every point of every late sheet. It uses no arithmetic estimate. -/
theorem ambient_iff (D l : ℕ) :
    ∀ᶠ i in atTop, ∀ p f, f ∈ ambient S y z ℓ V g D l i p ↔
      Base.vanishes V.G y z (z none) D l (Chart.parameters S id ℓ g V.b ⟨i,p⟩) f := by
  obtain ⟨δ,unit,_⟩ := V.derivations
  have test := Base.row_order V.G V.basis V.coordinate δ unit y z adv.y_ne (z none) D l
  have e := (Chart.parameter_limit S id tendsto_id ℓ slot g hg V.b).eventually test
  filter_upwards [eventually_comap.mp e] with i hi p f
  rw [ambient,Submodule.mem_dualAnnihilator]
  exact hi ⟨i,p⟩ rfl f

end Schanuel.Sheet.Paper

#print axioms Schanuel.Sheet.Paper.dimQ
#print axioms Schanuel.Sheet.Paper.dimF
#print axioms Schanuel.Sheet.Paper.dimensions
#print axioms Schanuel.Sheet.Paper.ambient
#print axioms Schanuel.Sheet.Paper.mean
#print axioms Schanuel.Sheet.Paper.mean_eq
#print axioms Schanuel.Sheet.Paper.ambient_iff
