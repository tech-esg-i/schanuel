module
public import Affine.FineOrder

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

/-- An intrinsic comparison using derivatives at the receiving point.
The full-base branch and the plane are fixed before choosing any cutoff. -/
def Law71 (e : ℝ) : Prop :=
  (∀ᶠ i in atTop, ∀ p, ∀ a ∈ Set.range y ∪ Set.range z,
    Base.ev V.G (parameters S v ℓ g V.b ⟨i,p⟩) a = coords S v ℓ i p a) ∧
  (∀ᶠ i in atTop, ∀ p q : Point S v i,
    onPlane (C.day i) (Base.normalized V.G y z (z none)
      (parameters S v ℓ g V.b ⟨i,p⟩) (parameters S v ℓ g V.b ⟨i,q⟩))) ∧
  (∀ d D, ∀ h : d ≤ D, ∀ l, ∀ᶠ i in atTop, ∀ p f, f ∈ step S v C ℓ V g h l i p ↔
    IsStep S v C ℓ V g h l i p f) ∧
  ∀ d D, ∀ h : d ≤ D, ∀ n,
    (∀ᶠ i in atTop, ∀ p, analyticMean S v C ℓ V g h n i p ≤ cost C.η (card (Pivots C.J)) * d) ∧
    ∀ p : ∀ i, Point S v i,
      limsup (fun i => analyticMean S v C ℓ V g h n i (p i)) atTop ≤ ((3-e)/e) * d

include hv slot samp adv ht hg
theorem comparison (plane0 : ∀ i, ∀ A ∈ window S v i, ∀ B ∈ window S v i,
      onPlane (C.day i) (displacement (y:=y) (z:=z) (n:=v i) S ℓ A B))
    (upper : ∀ d D, ∀ h : d ≤ D, ∀ A, Tests y z D A →
        ∀ n, verdict S v C ℓ g h A n) :
    Law71 S v C ℓ V g (3*C.η/(4+C.η)) := by
  refine ⟨agrees S v hv C ℓ slot samp adv ht V g hg,
    normalized_in_plane S v hv C ℓ slot samp adv ht V g hg plane0,
    fun _ _ h => represents S v hv C ℓ slot adv V g hg h,?_⟩
  intro d D h n
  obtain ⟨A,a⟩ := tests_exist y z D
  have eq := mean_eq S v hv C ℓ slot samp adv ht V g hg h A a n
  obtain ⟨u,w⟩ := upper d D h A a n
  constructor
  · filter_upwards [eq,u] with i e hi p
    rw [e p]
    exact hi p
  · intro p
    rw [limsup_congr (eq.mono fun i hi => hi (p i)),(parameter C.margin.1 C.margin.2).2]
    exact (w p).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (Nat.cast_nonneg _))

/-- Only the analytic limsup, at the specified lift degree, is used
in this conversion. It suffices to take one point per sheet. -/
theorem selected_of_analytic {e : ℝ} (upper : Law71 S v C ℓ V g e) :
    Selected C S v ℓ ((3-e)/e) := by
  intro d n _ _
  let D := max d (n-1)
  have h : d ≤ D := le_max_left _ _
  obtain ⟨A,a⟩ := tests_exist y z D
  let p := atCenter S v
  refine ⟨g,hg,A,a,id,tendsto_id,p,?_⟩
  have eq := mean_eq S v hv C ℓ slot samp adv ht V g hg h A a n
  exact (limsup_congr (eq.mono fun i hi => hi (p i))).symm.le.trans ((upper.2.2.2 d D h n).2 p)

end Chart

def Analytic71 : Prop :=
  ∃ good : Law → Prop, Adjustable good ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : IntermediateField ℚ ℂ) (y z : Option ι → K),
    Counterexample y z K.val.toRingHom →
    ∃ i₀ : Option ι, Transcendental ℚ (y i₀ : ℂ) ∧
    ∃ (C : PacketSequence good y z i₀) (T : Type) (_ : Fintype T) (x : T → ℂ)
      (m : ℕ) (j : Fin m → T) (S : PolynomialGap.Family x j) (ℓ : K → T) (v : ℕ → ℕ),
      (∀ b ∈ Set.range y ∪ Set.range z, x (ℓ b) = (b:ℂ)) ∧ ℓ (y i₀) ∈ Set.range j ∧
      Tendsto v atTop atTop ∧ Tendsto (S.k ∘ v) atTop atTop ∧
      (∀ i, (C.day i).k = S.k (v i)) ∧
      (∀ i b, (C.day i).sample b = S.w (v i) (x ∘ j) (ℓ b)) ∧
      (∀ i, FromOrbit S ℓ (v i) (C.day i)) ∧
      (∀ i, ∀ p : Chart.Point S v i, ∃ k,
        HasDerivAt (fun t => S.w (v i) (Base.line k p.val t) (ℓ (y i₀))) 1 0) ∧
      (∃ e ∈ Set.Ioo (0:ℝ) 1, e = 3*C.η/(4+C.η) ∧
        Nonempty (Chart.View K) ∧ (∃ g, Reads y z g) ∧
        ∀ V g, Reads y z g → Chart.Law71 S v C ℓ V g e)

theorem analytic (h : Matched71) : Analytic71 := by
  obtain ⟨good,adj,serve⟩ := h
  refine ⟨good,adj,?_⟩
  intro ι _ _ K y z adv
  obtain ⟨i₀,ht,C,T,fi,x,m,j,S,ℓ,v,slot,hit,hv,grows,hk,samp,orbit,plane0,upper,_⟩ :=
    serve ι K y z adv
  refine ⟨i₀,ht,C,T,fi,x,m,j,S,ℓ,v,slot,hit,hv,grows,hk,samp,orbit,
    Chart.moving_line S v ℓ hit,_,(parameter C.margin.1 C.margin.2).1,rfl,
    Chart.view_exists adv,reader_exists adv,?_⟩
  intro V g hg
  exact Chart.comparison S v hv C ℓ slot samp adv ht V g hg plane0 (upper g hg)

theorem analytic_exclusion (h : Analytic71) : NoCounterexample := by
  classical
  obtain ⟨_,_,serve⟩ := h
  intro ι _ K y z adv
  obtain ⟨i₀,ht,C,T,fi,x,m,j,S,ℓ,v,slot,_,hv,_,hk,samp,_,_,e,_,_,⟨V⟩,⟨g,hg⟩,upper⟩ :=
    serve ι K y z adv
  exact Chart.exclude C S v hv ℓ hk slot samp adv ht
    (Chart.selected_of_analytic S v hv C ℓ slot samp adv ht V g hg (upper V g hg))

end Schanuel.Sheet

#print axioms Schanuel.Sheet.Chart.Law71
#print axioms Schanuel.Sheet.Chart.comparison
#print axioms Schanuel.Sheet.Chart.selected_of_analytic
#print axioms Schanuel.Sheet.Analytic71
#print axioms Schanuel.Sheet.analytic
#print axioms Schanuel.Sheet.analytic_exclusion
