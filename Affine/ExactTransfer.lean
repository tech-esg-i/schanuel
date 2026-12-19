module
public import Affine.IntrinsicMean
public import Affine.RawTransfer

/-! A fixed value of η₀ can enter through the companion estimate.
The proof below does not need to know how that value was obtained. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet.Paper
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Filter Module Places Approximation Topology
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 650000

section
variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    (S : PolynomialGap.Family x j)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {i₀ : Option ι}
    (ℓ : K → T) (V : Chart.View K) (g : Reader K)
    (slot : ∀ b ∈ Set.range y ∪ Set.range z, x (ℓ b) = (b:ℂ))
    (hit : ℓ (y i₀) ∈ Set.range j)
    (adv : Counterexample y z K.val.toRingHom)
    (ht : Transcendental ℚ (y i₀ : ℂ)) (hg : Reads y z g)

include slot hit adv ht hg

/-- On every sufficiently late sheet these really are the coordinates
of the supplied points in the given analytic branch. -/
theorem point_agrees :
    ∀ᶠ i in atTop, ∀ p : Chart.Point S id i, ∀ a ∈ Set.range y ∪ Set.range z,
      Base.ev V.G (Chart.parameters S id ℓ g V.b ⟨i,p⟩) a = Chart.coords S id ℓ i p a := by
  have adj : Adjustable (fun _ => True) := fun μ => ⟨μ,trivial,rfl,fun _ _ _ _ => rfl⟩
  obtain ⟨η,margin,serve⟩ := ready S ℓ adj slot hit
  refine of_calendars S ℓ V g slot adv margin serve 0 0
    (fun i _ => ∀ p : Chart.Point S id i, ∀ a ∈ Set.range y ∪ Set.range z,
      Base.ev V.G (Chart.parameters S id ℓ g V.b ⟨i,p⟩) a = Chart.coords S id ℓ i p a) ?_
  intro C v _ hv _ samp
  exact Chart.agrees S v hv C ℓ slot samp adv ht V g hg

/-- Constancy is proved before supplying any measurement budget.
Use the identity adjustment of the product-formula laws. -/
theorem constant_mean (d n : ℕ) :
    ∀ᶠ i in atTop, ∀ a b, jetMean S y z ℓ V g d n i a = jetMean S y z ℓ V g d n i b := by
  have adj : Adjustable (fun _ => True) := fun μ => ⟨μ,trivial,rfl,fun _ _ _ _ => rfl⟩
  obtain ⟨η,margin,serve⟩ := ready S ℓ adj slot hit
  refine of_calendars S ℓ V g slot adv margin serve d n (fun _ M => ∀ a b, M a = M b) ?_
  intro C v _ hv hk samp
  obtain ⟨A,a⟩ := tests_exist y z (max d (n-1))
  let h := le_max_left d (n-1)
  have eq := Chart.mean_eq S v hv C ℓ slot samp adv ht V g hg h A a n
  have same := Chart.same_mean C S v hv ℓ hk slot samp hg h A n
  filter_upwards [eq,same] with i hi hs p q
  exact ((hi p).trans (hs p)).trans ((hi q).trans (hs q)).symm

/-- With the original allowed selected-point estimate, the exponent
and the two degrees in the conclusion are exactly the ones supplied. -/
theorem exact_bound {e : ℝ} (he : 0 < e) (d n : ℕ)
    (packet : ∃ a : ∀ i, Chart.Point S id i,
      limsup (fun i => jetMean S y z ℓ V g d n i (a i)) atTop ≤
        ((3-e)/(2*e))*(2*(d:ℝ))) (p : ∀ i, Chart.Point S id i) :
    limsup (fun i => jetMean S y z ℓ V g d n i (p i)) atTop ≤ ((3-e)/e)*d :=
  from_const (X := Chart.Point S id) (jetMean S y z ℓ V g d n) he d
    (constant_mean S ℓ V g slot hit adv ht hg d n) packet p

end

def Selected71 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : IntermediateField ℚ ℂ)
    (y z : Option ι → K), Counterexample y z K.val.toRingHom →
    ∀ i₀, Transcendental ℚ (y i₀ : ℂ) →
    ∀ (T : Type) [Fintype T] (x : T → ℂ) (m : ℕ) (j : Fin m → T)
      (S : PolynomialGap.Family x j) (ℓ : K → T),
      (∀ b ∈ Set.range y ∪ Set.range z, x (ℓ b) = (b:ℂ)) → ℓ (y i₀) ∈ Set.range j →
      ∀ (V : Chart.View K) (g : Reader K), Reads y z g →
      ∀ e : ℝ, 0 < e → ∀ d n : ℕ,
      (∃ a : ∀ i, Chart.Point S id i,
        limsup (fun i => jetMean S y z ℓ V g d n i (a i)) atTop ≤
          ((3-e)/(2*e))*(2*(d:ℝ))) →
      ∀ p : ∀ i, Chart.Point S id i,
        limsup (fun i => jetMean S y z ℓ V g d n i (p i)) atTop ≤ ((3-e)/e)*d

theorem transfer_exact : Selected71 := by
  intro ι _ _ K y z adv i₀ ht T _ x m j S ℓ slot hit V g hg e he d n
  exact exact_bound S ℓ V g slot hit adv ht hg he d n

end Schanuel.Sheet.Paper

#print axioms Schanuel.Sheet.Paper.point_agrees
#print axioms Schanuel.Sheet.Paper.constant_mean
#print axioms Schanuel.Sheet.Paper.exact_bound
#print axioms Schanuel.Sheet.Paper.Selected71
#print axioms Schanuel.Sheet.Paper.transfer_exact
