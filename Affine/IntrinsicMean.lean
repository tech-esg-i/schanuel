module
public import Affine.UniversalPackets
public import Affine.PaperFlag

/-! Eliminate the pivot set from the statement. Use all torsion
monomials on the sheet, with the branch marked by the starting tuple.
In particular, neither an orbit witness nor a sequence of marked
packets occurs in the definition of the quantity being bounded. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet.Paper
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
open Filter Module Places Approximation Topology
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 600000

variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    (S : PolynomialGap.Family x j)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} (y z : Option ι → K)
    (ℓ : K → T) (V : Chart.View K) (g : Reader K)

def markedLog (i : ℕ) (a : Option ι) : ℂ :=
  (z a : ℂ) + Complex.log (S.w i (x ∘ j) (ℓ (y a)) / (y a : ℂ))

/-- Coordinates are displacements, so the scalar is 1 + u none. -/
def equationsH (i : ℕ) (u : Option ι → ℂ) : Prop :=
  ∀ r : ι → ℤ, LogPlane.torsion (S:=S) (y:=ℓ ∘ y) (n:=i) r →
    LogPlane.phase r u =
      (LogPlane.phase r (markedLog S y z ℓ i) / (2 * (Real.pi : ℂ) * Complex.I)) * u none

def ideal (i D : ℕ) : Submodule ℂ (Poly.Space (Option ι) D) where
  carrier := {f | ∀ u, equationsH S y z ℓ i u → 1 + u none ≠ 0 → f (evalVec D u) = 0}
  zero_mem' := by intro u _ _; rfl
  add_mem' := by
    intro f g hf hg u hu hn
    change f (evalVec D u) + g (evalVec D u) = 0
    rw [hf u hu hn,hg u hu hn,zero_add]
  smul_mem' := by
    intro a f hf u hu hn
    change a • f (evalVec D u) = 0
    rw [hf u hu hn,smul_zero]

def dimension (i d : ℕ) :=
  finrank ℂ (Poly.Space (Option ι) d ⧸ ideal S y z ℓ i d)

/-- The image of F^(l+1) ∩ (A_d + I_D) in A_D / I_D. -/
def projected {d D : ℕ} (h : d ≤ D) (l i : ℕ) (p : Chart.Point S id i) :=
  ((ambient S y z ℓ V g D l i p) ⊓
    (LinearMap.range (Poly.extend (Option ι) h) ⊔ ideal S y z ℓ i D)).map
      (ideal S y z ℓ i D).mkQ

def jetMean (d n i : ℕ) (p : Chart.Point S id i) : ℝ :=
  average (dimension S y z ℓ i d)
    (fun l => finrank ℂ (projected S y z ℓ V g (le_max_left d (n-1)) l i p)) n

variable {y z} {i₀ : Option ι} {good : Law → Prop}
    (slot : ∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a:ℂ))
    (adv : Counterexample y z K.val.toRingHom)

include slot adv
omit [DecidableEq ι] in
theorem marking {i R : ℕ} (s : Orbit.SheetOrbit S (ℓ ∘ z) (ℓ ∘ y) i R) :
    markedLog S y z ℓ i = s.L (x ∘ j) := by
  rw [LogPlane.marked s]
  funext a
  simp only [markedLog,LogPlane.marking,Function.comp_apply,slot _ (.inr ⟨a,rfl⟩),
    show Complex.exp (z a : ℂ) = (y a : ℂ) from adv.exp a]

omit [DecidableEq ι] in
theorem ideal_eq {i R : ℕ} (s : Orbit.SheetOrbit S (ℓ ∘ z) (ℓ ∘ y) i R) (D : ℕ) :
    ideal S y z ℓ i D = LinearMap.ker (Poly.restrict (LogPlane.matrix s) D) := by
  ext f
  rw [LogPlane.ideal]
  change (∀ u, equationsH S y z ℓ i u → 1 + u none ≠ 0 → f (evalVec D u) = 0) ↔ _
  unfold equationsH
  simp only [LogPlane.groupEquations,marking S ℓ slot adv s]

theorem plane_mean {i R : ℕ} (s : Orbit.SheetOrbit S (ℓ ∘ z) (ℓ ∘ y) i R) (d n : ℕ) :
    jetMean S y z ℓ V g d n i = mean S y z ℓ V g d n i (LogPlane.matrix s) := by
  funext p
  -- Both occurrences of the high-degree ideal must move together,
  -- including the quotient map whose codomain depends on that ideal.
  let D := max d (n-1)
  let value (U : Submodule ℂ (Poly.Space (Option ι) d))
      (W : Submodule ℂ (Poly.Space (Option ι) D)) : ℝ :=
    average (finrank ℂ (Poly.Space (Option ι) d ⧸ U))
      (fun l => finrank ℂ (((ambient S y z ℓ V g D l i p) ⊓
        (LinearMap.range (Poly.extend (Option ι) (le_max_left d (n-1))) ⊔ W)).map W.mkQ)) n
  exact congrArg₂ value (ideal_eq S ℓ slot adv s d) (ideal_eq S ℓ slot adv s D)

omit [DecidableEq ι] in
theorem positive (d : ℕ) :
    ∀ᶠ i in atTop, 0 < dimension S y z ℓ i d := by
  classical
  obtain ⟨N,R,_,existsOrbit⟩ := orbit_tail S ℓ slot adv
  refine eventually_atTop.2 ⟨N,?_⟩
  intro i hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨s⟩ := existsOrbit k
  obtain ⟨L,left⟩ := Poly.left_of_pivots (Orbit.col s.J) (LogPlane.pivots s)
  rw [dimension,ideal_eq S ℓ slot adv s,Literal.plane_quotient_dim _ left d]
  exact Fintype.card_pos_iff.mpr ⟨(0 : Mon (Pivots s.J) d)⟩

/-- Transfer an arbitrary predicate of the whole function on each
sheet. A predicate may compare two different points on that same sheet. -/
theorem of_calendars {η : ℝ} (margin : η ∈ Set.Ioo (0:ℝ) 1)
    (serve : Ready S ℓ good y z i₀ η) (d n : ℕ)
    (P : ∀ i, (Chart.Point S id i → ℝ) → Prop)
    (check : ∀ (C : PacketSequence good y z i₀) (v : ℕ → ℕ),
      C.η = η → Tendsto v atTop atTop →
      (∀ i, (C.day i).k = S.k (v i)) →
      (∀ i a, (C.day i).sample a = S.w (v i) (x ∘ j) (ℓ a)) →
      ∀ᶠ i in atTop, P (v i) (Chart.analyticMean S v C ℓ V g (le_max_left d (n-1)) n i)) :
    ∀ᶠ i in atTop, P i (jetMean S y z ℓ V g d n i) := by
  classical
  obtain ⟨N,R,small,existsOrbit⟩ := orbit_tail S ℓ slot adv
  let s := fun i => Classical.choice (existsOrbit i)
  have grow : Tendsto (fun i : ℕ => N+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id
  have tail : ∀ᶠ i in atTop, P (N+i)
      (mean S y z ℓ V g d n (N+i) (LogPlane.matrix (s i))) := by
    refine lift_all S ℓ margin serve _ grow R small s
      (fun i _ B => P i (mean S y z ℓ V g d n i B)) ?_
    intro C v he hv hk samp
    filter_upwards [check C v he hv hk samp] with i hi
    have e : mean S y z ℓ V g d n (v i) (Chart.plane (C.day i)) =
      Chart.analyticMean S v C ℓ V g (le_max_left d (n-1)) n i :=
      funext (mean_eq S ℓ V g C v d n i)
    exact (congrArg (P (v i)) e).mpr hi
  obtain ⟨M,hM⟩ := eventually_atTop.1 tail
  refine eventually_atTop.2 ⟨N+M,?_⟩
  intro i hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ i by omega)
  rw [plane_mean S ℓ V g slot adv (s k)]
  exact hM k (by omega)

end Schanuel.Sheet.Paper

#print axioms Schanuel.Sheet.Paper.markedLog
#print axioms Schanuel.Sheet.Paper.equationsH
#print axioms Schanuel.Sheet.Paper.ideal
#print axioms Schanuel.Sheet.Paper.dimension
#print axioms Schanuel.Sheet.Paper.projected
#print axioms Schanuel.Sheet.Paper.jetMean
#print axioms Schanuel.Sheet.Paper.marking
#print axioms Schanuel.Sheet.Paper.ideal_eq
#print axioms Schanuel.Sheet.Paper.plane_mean
#print axioms Schanuel.Sheet.Paper.positive
#print axioms Schanuel.Sheet.Paper.of_calendars
