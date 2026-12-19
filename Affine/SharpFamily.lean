module
public import Affine.Original71
public import Affine.GermRestriction

/-! The remaining analytic identification in the sharper argument is
explicit: two pairs of test degrees at one point must be read in a
common ring of plane germs with the same restricted ideal. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet.Paper
open OAI.NumberTheory.Transcendence.Schanuel
open Filter Module
open JetBound.Simplex
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 700000

section
variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    (S : PolynomialGap.Family x j)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} (y z : Option ι → K)
    (ℓ : K → T) (V : Chart.View K) (g : Reader K)
    {i : ℕ} (p : Chart.Point S id i)

/-- Restriction, approximation in the plane ideal and the order test
on ambient germs. There is no rank or dimension assumption here. -/
def Lifts {h : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (A : Sharp.Taylor h R) (I : Submodule ℂ R) (d n : ℕ) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Module ℂ G),
    Nonempty (Sharp.Lift A I (Poly.extend (Option ι) (le_max_left d (n-1)))
      (ideal S y z ℓ i d) (ideal S y z ℓ i (max d (n-1)))
      (fun l => ambient S y z ℓ V g (max d (n-1)) l i p) d n G)

def ReadsIdeal {h : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (A : Sharp.Taylor h R) (I : Submodule ℂ R) (d n : ℕ) : Prop :=
  dimension S y z ℓ i d = size h d ∧
  ∀ l < n, finrank ℂ (projected S y z ℓ V g (le_max_left d (n-1)) l i p) = A.dims I d l

theorem read_of_lifts {h : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (A : Sharp.Taylor h R) (I : Submodule ℂ R) (d n : ℕ)
    (data : Lifts S y z ℓ V g p A I d n) :
    ReadsIdeal S y z ℓ V g p A I d n := by
  obtain ⟨G,addG,modG,⟨L⟩⟩ := data
  exact Sharp.dimensions_of_lift A I L

theorem read_mean {h : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (A : Sharp.Taylor h R) (I : Submodule ℂ R) (d n : ℕ)
    (read : ReadsIdeal S y z ℓ V g p A I d n) :
    jetMean S y z ℓ V g d n i p = average (size h d) (A.dims I d) n := by
  unfold jetMean average
  rw [read.1]
  exact congrArg (fun a : ℕ => (a:ℝ)/(size h d:ℝ))
    (Finset.sum_congr rfl (fun l hl => read.2 l (Finset.mem_range.mp hl)))

/-- The same h records the denominator and every step at this point. -/
def Ordinary (N d n : ℕ) : Prop :=
  ∃ h ≤ N, dimension S y z ℓ i d = size h d ∧
    (∀ l < n, finrank ℂ (projected S y z ℓ V g (le_max_left d (n-1)) l i p)
      = size h d - size h l) ∧
    jetMean S y z ℓ V g d n i p ≤ (h:ℝ)*d/(h+1)

/-- The threshold can depend on the two *fixed* tests, with no
uniformity across degrees. No inequality or exponent occurs here. -/
def Joint (N : ℕ) : Prop :=
  ∀ d n t b : ℕ, ∀ᶠ i in atTop, ∀ p : Chart.Point S id i,
    ∃ h ≤ N, ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R)
      (A : Sharp.Taylor h R) (I : Submodule ℂ R), (∀ f ∈ I, ∀ v, f*v ∈ I) ∧
        Lifts S y z ℓ V g p A I d n ∧ Lifts S y z ℓ V g p A I t b

end

def Sharp71 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : IntermediateField ℚ ℂ)
    (y z : Option ι → K), Counterexample y z K.val.toRingHom →
    ∀ i₀, Transcendental ℚ (y i₀ : ℂ) →
    ∀ (T : Type) [Fintype T] (x : T → ℂ) (m : ℕ) (j : Fin m → T)
      (S : PolynomialGap.Family x j) (ℓ : K → T),
      (∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a:ℂ)) → ℓ (y i₀) ∈ Set.range j →
      ∀ (V : Chart.View K) (g : Reader K), Reads y z g →
      ∀ N, Joint S y z ℓ V g N →
      ∀ d n : ℕ, (∀ᶠ i in atTop, ∀ p : Chart.Point S id i,
        Ordinary S y z ℓ V g p N d n) ∧
      ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ p : ∀ i, Chart.Point S id i,
        limsup (fun i => jetMean S y z ℓ V g d n i (p i)) atTop ≤ ((3-e)/e)*d

theorem sharpen (budget : UniformCut) : Sharp71 := by
  obtain ⟨good,adj,pay⟩ := budget
  intro ι _ _ K y z adv i₀ ht T _ x m j S ℓ slot hit V g hg N joint d n
  obtain ⟨η,margin,serve⟩ := ready S ℓ adj slot hit
  obtain ⟨t,b,_,_,test⟩ := Sharp.ideal_test (4/η) d N
  have bound := on_family S ℓ V g slot adv ht hg pay margin serve t b
  have late : ∀ᶠ i in atTop, ∀ p : Chart.Point S id i,
      Ordinary S y z ℓ V g p N d n ∧
      ∀ e : ℝ, 0 < e → e ≤ 1 → jetMean S y z ℓ V g d n i p ≤ ((3-e)/e)*d := by
    filter_upwards [joint d n t b,bound] with i data upper p
    obtain ⟨h,hh,R,ringR,algR,A,I,mulI,low,high⟩ := data p
    have lo := read_of_lifts S y z ℓ V g p A I d n low
    have hi := read_of_lifts S y z ℓ V g p A I t b high
    have ub := upper p
    rw [read_mean S y z ℓ V g p A I t b hi] at ub
    obtain ⟨_,eq,means⟩ := test h hh R A I mulI ub
    have read := read_mean S y z ℓ V g p A I d n lo
    refine ⟨⟨h,hh,lo.1,fun l hl => (lo.2 l hl).trans (eq l),read.le.trans (means n).1⟩,?_⟩
    rw [read]
    exact (means n).2
  refine ⟨late.mono (fun i hi p => (hi p).1),?_⟩
  intro e he le p
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x:=(0:ℝ))
    (fun i => by unfold jetMean average; positivity))
  exact late.mono fun i hi => (hi (p i)).2 e he le

end Schanuel.Sheet.Paper

#print axioms Schanuel.Sheet.Paper.Lifts
#print axioms Schanuel.Sheet.Paper.read_of_lifts
#print axioms Schanuel.Sheet.Paper.ReadsIdeal
#print axioms Schanuel.Sheet.Paper.read_mean
#print axioms Schanuel.Sheet.Paper.Ordinary
#print axioms Schanuel.Sheet.Paper.Joint
#print axioms Schanuel.Sheet.Paper.Sharp71
#print axioms Schanuel.Sheet.Paper.sharpen
