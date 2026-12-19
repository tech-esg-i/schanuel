module
public import Affine.ExactTransfer
public import Affine.PreserveTuple

/-! Proposition 7.1 for any prescribed polynomial-gap family. The proof
uses its given moving coordinate, with all degrees chosen after the
family and the interval. No mean-order estimate is a hypothesis. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet.Paper
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Filter Module Places Approximation Topology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 700000

/-- The lower bound used by GridData.FiltrationExists and AtRate. -/
def etaZero (β : ℝ) := (1-β)/2

def Interval (α₀ γ α a b : ℝ) :=
  α₀ < α ∧ α < 1 ∧ γ < a ∧ 7/10 < a ∧ (1+α)/2 < a ∧ a < b ∧ b < 1

theorem interval_exists {α₀ γ η : ℝ} (ha : α₀ < 1) (hg : γ < 1) (he : 0 < η) :
    ∃ α a b, Interval α₀ γ α a b ∧ 1-η/2 < b := by
  obtain ⟨α,l,r⟩ := exists_between ha
  obtain ⟨a,low,hi⟩ := exists_between
    (max_lt (max_lt hg (show (7:ℝ)/10 < 1 by norm_num)) (show (1+α)/2 < 1 by linarith))
  obtain ⟨b,left,right⟩ := exists_between (max_lt hi (show 1-η/2 < 1 by linarith))
  obtain ⟨⟨u,v⟩,w⟩ := (max_lt_iff.mp low).imp_left max_lt_iff.mp
  exact ⟨α,a,b,⟨l,r,u,v,w,(max_lt_iff.mp left).1,right⟩,(max_lt_iff.mp left).2⟩

/-- Only a comparison of rates. No exponent is redefined in this step. -/
theorem coefficient {η b : ℝ} (margin : η ∈ Set.Ioo (0:ℝ) 1)
    (lo : 1-η/2 < b) (hi : b < 1) :
    etaZero b ∈ Set.Ioo (0:ℝ) 1 ∧ 4/η ≤ 1/etaZero b ∧
      1/etaZero b ≤ (3-etaZero b)/etaZero b := by
  have pos : 0 < etaZero b := by unfold etaZero; linarith
  have small : etaZero b < 1 := by unfold etaZero; linarith [margin.2]
  refine ⟨⟨pos,small⟩,(div_le_div_iff₀ margin.1 pos).mpr ?_,?_⟩
  · unfold etaZero
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) pos.le

section
variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    (S : PolynomialGap.Family x j)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {i₀ : Option ι}
    (ℓ : K → T) (V : Chart.View K) (g : Reader K)
    (slot : ∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a:ℂ))
    (adv : Counterexample y z K.val.toRingHom)
    (ht : Transcendental ℚ (y i₀ : ℂ)) (hg : Reads y z g)

include slot adv ht hg in
/-- No point selection, no change of scale in the conclusion. -/
theorem on_family {good : Law → Prop} (pay : ForLaw good)
    {η : ℝ} (margin : η ∈ Set.Ioo (0:ℝ) 1)
    (serve : Ready S ℓ good y z i₀ η) (d n : ℕ) :
    ∀ᶠ i in atTop, ∀ p, jetMean S y z ℓ V g d n i p ≤ (4/η)*d := by
  refine of_calendars S ℓ V g slot adv margin serve d n
    (fun _ M => ∀ p, M p ≤ (4/η)*d) ?_
  intro C v he hv hk samp
  obtain ⟨A,a⟩ := tests_exist y z (max d (n-1))
  let h := le_max_left d (n-1)
  have eq := Chart.mean_eq S v hv C ℓ slot samp adv ht V g hg h A a n
  have bound := (Chart.every_point S v hv C ℓ hk slot samp hg h A n
    (original_sequence pay adv ht C hg h a n)).1
  filter_upwards [eq,bound] with i hi hu p
  rw [hi p,← he]
  exact (hu p).trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ (by positivity)) (Nat.cast_nonneg _))

/-- The displayed normalization in the statement, with a stronger
intermediate estimate valid simultaneously for every point. -/
def Conclusion (e : ℝ) : Prop :=
  ∀ (V : Chart.View K) (g : Reader K), Reads y z g → ∀ d n : ℕ,
    (∀ᶠ i in atTop, ∀ p, jetMean S y z ℓ V g d n i p ≤ (1/e)*d) ∧
    ∀ p : (∀ i, Chart.Point S id i),
      limsup (fun i => jetMean S y z ℓ V g d n i (p i)) atTop ≤ ((3-e)/e)*d

include slot adv ht in
theorem conclude {good : Law → Prop} (pay : ForLaw good)
    {η : ℝ} (margin : η ∈ Set.Ioo (0:ℝ) 1)
    (serve : Ready S ℓ good y z i₀ η) {b : ℝ} (lo : 1-η/2 < b) (hi : b < 1) :
    etaZero b ∈ Set.Ioo (0:ℝ) 1 ∧ Conclusion S (y:=y) (z:=z) ℓ (etaZero b) := by
  obtain ⟨pos,h₁,h₂⟩ := coefficient margin lo hi
  refine ⟨pos,?_⟩
  intro V g hg d n
  have ev : ∀ᶠ i in atTop, ∀ p, jetMean S y z ℓ V g d n i p ≤ (1/etaZero b)*d :=
    (on_family S ℓ V g slot adv ht hg pay margin serve d n).mono fun i h p =>
      (h p).trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))
  refine ⟨ev,fun p => ?_⟩
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x:=(0:ℝ))
    (fun i => by unfold jetMean average; positivity))
  exact ev.mono fun i h => (h (p i)).trans
    (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))

end

/-- All original coordinates, any family and its full sequence of scales.
The interval precedes the choice of analytic coordinates and degrees.
The selected-point variant with a separately specified exponent is
Selected71. -/
def ForTuple {ι : Type} [Fintype ι] [DecidableEq ι] {K : IntermediateField ℚ ℂ}
    (y z : Option ι → K) (i₀ : Option ι) : Prop :=
  Nonempty (Chart.View K) ∧ (∃ g, Reads y z g) ∧
  ∀ (T : Type) [Fintype T] (x : T → ℂ) (m : ℕ) (j : Fin m → T)
    (S : PolynomialGap.Family x j) (ℓ : K → T),
    (∀ b ∈ Set.range y ∪ Set.range z, x (ℓ b) = (b:ℂ)) → ℓ (y i₀) ∈ Set.range j →
    (∀ d, ∀ᶠ i in atTop, 0 < dimension S y z ℓ i d) ∧
    (∀ (V : Chart.View K) (g : Reader K), Reads y z g →
      ∀ᶠ i in atTop, ∀ p : Chart.Point S id i, ∀ a ∈ Set.range y ∪ Set.range z,
        Base.ev V.G (Chart.parameters S id ℓ g V.b ⟨i,p⟩) a = Chart.coords S id ℓ i p a) ∧
    (∀ (V : Chart.View K) (g : Reader K), Reads y z g → ∀ D l,
      ∀ᶠ i in atTop, ∀ p f, f ∈ ambient S y z ℓ V g D l i p ↔
        Base.vanishes V.G y z (z none) D l (Chart.parameters S id ℓ g V.b ⟨i,p⟩) f) ∧
    ∀ α₀ γ : ℝ, α₀ < 1 → γ < 1 →
      ∃ α a b, Interval α₀ γ α a b ∧ etaZero b ∈ Set.Ioo (0:ℝ) 1 ∧
        Conclusion S (y:=y) (z:=z) ℓ (etaZero b)

def Original71 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : IntermediateField ℚ ℂ)
    (y z : Option ι → K), Counterexample y z K.val.toRingHom →
    ∀ i₀, Transcendental ℚ (y i₀ : ℂ) → ForTuple y z i₀

theorem full (budget : UniformCut) : Original71 := by
  obtain ⟨good,adj,pay⟩ := budget
  intro ι _ _ K y z adv i₀ ht
  refine ⟨Chart.view_exists adv,reader_exists adv,?_⟩
  intro T _ x m j S ℓ slot hit
  refine ⟨positive S ℓ slot adv,fun V g hg => point_agrees S ℓ V g slot hit adv ht hg,
    fun V g hg => ambient_iff S ℓ V g slot adv hg,?_⟩
  obtain ⟨η,margin,serve⟩ := ready S ℓ adj slot hit
  intro α₀ γ ha hg
  obtain ⟨α,a,b,order,lo⟩ := interval_exists ha hg margin.1
  exact ⟨α,a,b,order,conclude S ℓ slot adv ht pay margin serve lo order.2.2.2.2.2.2⟩

/-- A fixed minimal failure and a specified coordinate. -/
def Marked71 : Prop :=
  ∀ (n : ℕ) (u : Fin (n+1) → ℂ), Minimality.MinimalPeriodFailure u →
    ∀ j : Fin (n+1), Transcendental ℚ (Complex.exp (u j)) →
    ∃ (K : IntermediateField ℚ ℂ) (y z : Option (Fin (n+1)) → K),
      (∀ i, (z i : ℂ) = PrimitiveBridge.args u i) ∧
      (∀ i, (y i : ℂ) = Complex.exp (PrimitiveBridge.args u i)) ∧
      ForTuple y z (some j)

theorem mark (h : Original71) : Marked71 := by
  intro n u hu j hj
  obtain ⟨K,y,z,hz,hy,adv,ht⟩ := ReuseReduction.preserve u hu j hj
  exact ⟨K,y,z,hz,hy,h _ _ y z adv (some j) ht⟩

end Schanuel.Sheet.Paper

#print axioms Schanuel.Sheet.Paper.etaZero
#print axioms Schanuel.Sheet.Paper.Interval
#print axioms Schanuel.Sheet.Paper.interval_exists
#print axioms Schanuel.Sheet.Paper.coefficient
#print axioms Schanuel.Sheet.Paper.on_family
#print axioms Schanuel.Sheet.Paper.Conclusion
#print axioms Schanuel.Sheet.Paper.conclude
#print axioms Schanuel.Sheet.Paper.ForTuple
#print axioms Schanuel.Sheet.Paper.Original71
#print axioms Schanuel.Sheet.Paper.full
#print axioms Schanuel.Sheet.Paper.Marked71
#print axioms Schanuel.Sheet.Paper.mark
