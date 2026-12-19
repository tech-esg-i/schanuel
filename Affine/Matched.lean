module
public import Affine.FiniteContact
public import Affine.OrbitPlane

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
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {i₀ : Option ι} {good : Law → Prop} {d D n : ℕ}
    (C : PacketSequence good y z i₀)
variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    (S : PolynomialGap.Family x j) (v : ℕ → ℕ) (hv : Tendsto v atTop atTop)
variable (ℓ : K → T)

theorem at_most (g : Reader K) (h : d ≤ D) (A : ℕ → Test ι K D) (n i : ℕ)
    (p : Point S v i) : orderMean C S v ℓ g h A n i p ≤ n := by
  have hp : (0:ℝ) < card (Mon (Pivots C.J) d) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : Mon (Pivots C.J) d)⟩
  unfold orderMean SheetMean average
  rw [div_le_iff₀ hp]
  norm_cast
  refine (Finset.sum_le_sum (g:=fun _ => card (Mon (Pivots C.J) d)) ?_).trans ?_
  · intro l _
    rw [rank_formula]
    exact Nat.sub_le _ _
  · simp

/-- A common chart for all tests is enough, even when each pair of
truncations uses its own subsequence of points. -/
def Selected (c : ℝ) : Prop :=
  ∀ d n : ℕ, 0 < d → d < n-1 →
    ∃ g, Reads y z g ∧ ∃ A, Tests y z (max d (n-1)) A ∧
    ∃ w : ℕ → ℕ, Tendsto w atTop atTop ∧ ∃ p : ∀ i, Point S v (w i),
    limsup (fun i => orderMean C S v ℓ g (le_max_left d (n-1)) A n (w i) (p i)) atTop ≤ c*d

include hv in
theorem exclude (hk : ∀ i, (C.day i).k = S.k (v i))
    (slot : ∀ b ∈ Set.range y ∪ Set.range z, x (ℓ b) = (b:ℂ))
    (samp : ∀ i b, (C.day i).sample b = S.w (v i) (x ∘ j) (ℓ b))
    (adv : Counterexample y z K.val.toRingHom)
    (ht : Transcendental ℚ (y i₀ : ℂ)) {c : ℝ} (sel : Selected C S v ℓ c) : False := by
  obtain ⟨d,r,hd,hr,ex⟩ := escape C S v hv ℓ hk slot samp adv ht (c+1)
  obtain ⟨g,hg,A,ha,w,hw,p,upper⟩ := sel d (r+1) hd hr
  have low := hw.eventually (ex g hg _ (le_max_left d ((r+1)-1)) A ha)
  have strict : c*d < (c+1)*d := by rw [add_mul,one_mul]; exact lt_add_of_pos_right _ (by exact_mod_cast hd)
  have high := eventually_lt_of_limsup_lt (upper.trans_lt strict)
    (isBoundedUnder_of_eventually_le (a:=((r+1:ℕ):ℝ)) (.of_forall fun i =>
      at_most C S v ℓ g (le_max_left d ((r+1)-1)) A _ _ (p i)))
  obtain ⟨i,a,b⟩ := (low.and high).exists
  exact (a (p i)).not_ge b.le

end Chart

/-- The exponent in the displayed constant is chosen together with the
calendar. The witnesses remember the orbit before the factor of four. -/
def Matched71 : Prop :=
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
      (∀ i, ∀ A ∈ Chart.window S v i, ∀ B ∈ Chart.window S v i,
        Chart.onPlane (C.day i) (Chart.displacement (y:=y) (z:=z) (n:=v i) S ℓ A B)) ∧
      (∀ g, Reads y z g → ∀ d D, ∀ h : d ≤ D, ∀ A, Tests y z D A →
        ∀ n, Chart.verdict S v C ℓ g h A n) ∧
      ∃ e ∈ Set.Ioo (0:ℝ) 1, e = 3*C.η/(4+C.η) ∧ Chart.Selected C S v ℓ ((3-e)/e)

theorem matched (u : UniformCut) : Matched71 := by
  obtain ⟨good,adj,pay⟩ := u
  refine ⟨good,adj,?_⟩
  intro ι _ _ K y z adv
  obtain ⟨i₀,ht⟩ := adv.mov
  obtain ⟨C,T,fi,x,m,j,S,ℓ,v,slot,hit,le,hk,samp,orbit⟩ :=
    @Approximation.orbit_calendar ι K (@PolynomialGap.Sheets.of_estimates)
      (@_root_.Schanuel.Estimates.sheet_orbits) (@Places.PacketBound.of_estimates)
      good adj _ y z adv i₀ ht
  have hv := tendsto_atTop_mono le tendsto_id
  have upper : ∀ g, Reads y z g → ∀ d D, ∀ h : d ≤ D, ∀ A, Tests y z D A →
      ∀ n, Chart.verdict S v C ℓ g h A n := by
    intro g hg d D h A a n
    exact Chart.every_point S v hv C ℓ hk slot samp hg h A n
      (original_sequence pay adv ht C hg h a n)
  obtain ⟨range,coeff⟩ := parameter C.margin.1 C.margin.2
  refine ⟨i₀,ht,C,T,fi,x,m,j,S,ℓ,v,slot,hit,hv,S.scales.comp hv,hk,samp,orbit,?_,
    upper,_,range,rfl,?_⟩
  · intro i A ha
    obtain ⟨L,_,_,plane⟩ := Chart.orbit_plane S ℓ (C.day i) (orbit i)
    exact (plane A ha).2.2.2
  · obtain ⟨g,hg⟩ := reader_exists adv
    rw [coeff]
    intro d n _ _
    obtain ⟨A,ha⟩ := tests_exist y z (max d (n-1))
    refine ⟨g,hg,A,ha,id,tendsto_id,Chart.atCenter S v,?_⟩
    exact ((upper g hg d _ (le_max_left d (n-1)) A ha n).2 (Chart.atCenter S v)).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (Nat.cast_nonneg _))

theorem no_moving (h : Matched71) : NoCounterexample := by
  classical
  obtain ⟨_,_,serve⟩ := h
  intro ι _ K y z adv
  obtain ⟨i₀,ht,C,T,fi,x,m,j,S,ℓ,v,slot,_,hv,_,hk,samp,_,_,_,e,_,_,sel⟩ :=
    serve ι K y z adv
  exact Chart.exclude C S v hv ℓ hk slot samp adv ht sel

end Schanuel.Sheet

#print axioms Schanuel.Sheet.Chart.at_most
#print axioms Schanuel.Sheet.Chart.Selected
#print axioms Schanuel.Sheet.Chart.exclude
#print axioms Schanuel.Sheet.Matched71
#print axioms Schanuel.Sheet.matched
#print axioms Schanuel.Sheet.no_moving
