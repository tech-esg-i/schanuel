module
public import Affine.PacketMean
/-! Replace the comparison of all test entries with agreement on the
original coordinates. A fixed expression over the rationals with safe
denominators at the base point stays continuous on sufficiently late
sheets that approach that point uniformly on each coordinate. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1400000
open Filter Module Places Approximation
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {i₀ : Option ι} {good : Law → Prop} {d D n : ℕ}

open Topology

variable {s : Set K} {x : K} {f : (K → ℂ) → ℂ}

theorem Regular.arch (e : Regular s x f) (σ : Arch) {u v : K → ℂ}
    (agree : ∀ a ∈ s, u a = σ (v a)) : f u = σ (f v) := by
  induction e with
  | input x hx => exact agree x hx
  | rat q => exact (map_ratCast σ q).symm
  | add _ _ ih jh => dsimp only; rw [ih,jh,map_add]
  | mul _ _ ih jh => dsimp only; rw [ih,jh,map_mul]
  | inv _ _ ih => dsimp only; rw [ih,map_inv₀]

variable {Y : ℕ → Type} [∀ t, TopologicalSpace (Y t)] (a : ∀ t, Y t → K → ℂ)

def Near (a : ∀ t, Y t → K → ℂ) (x : K) (f : (K → ℂ) → ℂ) : Prop :=
  Tendsto (fun v : Σ t, Y t => f (a v.1 v.2)) (comap Sigma.fst atTop) (𝓝 (x:ℂ)) ∧
  ∀ᶠ t in atTop, Continuous (fun p => f (a t p))

theorem Regular.near (e : Regular s x f)
    (ha : ∀ b ∈ s, Near a b (fun u => u b)) : Near a x f := by
  induction e with
  | input b hb => exact ha b hb
  | rat q =>
    refine ⟨?_,.of_forall fun _ => continuous_const⟩
    rw [show ((q:K):ℂ) = (q:ℂ) from map_ratCast K.val.toRingHom q]
    exact tendsto_const_nhds
  | add _ _ ih jh =>
    exact ⟨ih.1.add jh.1,(ih.2.and jh.2).mono fun _ h => h.1.add h.2⟩
  | mul _ _ ih jh =>
    exact ⟨ih.1.mul jh.1,(ih.2.and jh.2).mono fun _ h => h.1.mul h.2⟩
  | @inv x g ne _ ih =>
    have nz : (x:ℂ) ≠ 0 := by exact_mod_cast ne
    have late : ∀ᶠ t in atTop, ∀ p : Y t, g (a t p) ≠ 0 := by
      have good := eventually_comap.mp (ih.1.eventually (eventually_ne_nhds nz))
      exact good.mono fun t ht p => ht ⟨t,p⟩ rfl
    exact ⟨ih.1.inv₀ nz,(ih.2.and late).mono fun _ h => h.1.inv₀ h.2⟩

def system (C : PacketSequence good y z i₀) (g : Reader K)
    (A : Test ι K D) (t : ℕ) (u : K → ℂ) :=
  (A.map (fun x => g x u)) *
    ((momentMap D ((C.day t).p : ℤ) (C.day t).W).map (Int.castRingHom ℂ))

omit [DecidableEq ι] in
theorem continuous_late (C : PacketSequence good y z i₀)
    {g : Reader K} (hg : Reads y z g) (A : Test ι K D)
    (ha : ∀ b ∈ Set.range y ∪ Set.range z, Near a b (fun u => u b)) :
    ∀ᶠ t in atTop, Continuous (fun p => system C g A t (a t p)) := by
  have ev : ∀ᶠ t in atTop, ∀ i j, Continuous (fun p => g (A i j) (a t p)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => ((hg (A i j)).near a ha).2
  filter_upwards [ev] with t ht
  have c : Continuous (fun p => A.map (fun x => g x (a t p))) := continuous_matrix ht
  exact c.matrix_mul continuous_const

omit [DecidableEq ι] in
theorem coordinate_match (C : PacketSequence good y z i₀)
    {g : Reader K} (hg : Reads y z g) (A : Test ι K D)
    (t : ℕ) (u : K → ℂ) (σ : Arch)
    (agree : ∀ b ∈ Set.range y ∪ Set.range z, u b = σ ((C.day t).sample b)) :
    system C g A t u = daily C g A t σ := by
  unfold system daily
  congr 1
  ext i j
  exact (hg (A i j)).arch σ agree

/-- Sheet input in the generating coordinates, before any jet matrices
or quotient ranks are compared. -/
def OnCoordinates (C : PacketSequence good y z i₀) (g : Reader K) (h : d ≤ D)
    (A : ℕ → Test ι K D) (n : ℕ) : Prop :=
  ∀ (Y : ℕ → Type) [∀ t, TopologicalSpace (Y t)] [∀ t, PreconnectedSpace (Y t)]
    (a : ∀ t, Y t → K → ℂ),
    (∀ b ∈ Set.range y ∪ Set.range z, Near a b (fun u => u b)) →
    (∀ᶠ t in atTop, ∀ l < n, MinorGap (fun p => system C g (A l) t (a t p))) →
    (∀ᶠ t in atTop, ∃ (p : Y t) (σ : Arch), ∀ b ∈ Set.range y ∪ Set.range z,
      a t p b = σ ((C.day t).sample b)) →
    let B := fun t p l => system C g (A l) t (a t p)
    (∀ᶠ t in atTop, ∀ x : Y t, SheetMean C h B n t x ≤ cost C.η (card (Pivots C.J)) * d) ∧
    ∀ p : (∀ t, Y t), limsup (fun t => SheetMean C h B n t (p t)) atTop ≤
      cost C.η (card (Pivots C.J)) * d

theorem from_coordinates (C : PacketSequence good y z i₀)
    {g : Reader K} (hg : Reads y z g) (h : d ≤ D) (A : ℕ → Test ι K D) (n : ℕ)
    (u : OnSheets C g h A n) : OnCoordinates C g h A n := by
  intro Y _ _ a near gap matchPt
  apply u Y (fun t p l => system C g (A l) t (a t p))
  · have ev : ∀ᶠ t in atTop, ∀ l ∈ Finset.range n,
        Continuous (fun p => system C g (A l) t (a t p)) :=
      (eventually_all_finset _).mpr fun l _ => continuous_late a C hg (A l) near
    filter_upwards [ev,gap] with t cont small
    intro l hl
    exact ⟨cont l (Finset.mem_range.mpr hl),small l hl⟩
  · filter_upwards [matchPt] with t ht
    obtain ⟨x,σ,e⟩ := ht
    exact ⟨x,σ,fun l _ => coordinate_match C hg (A l) t _ σ e⟩

def Coordinate71 : Prop :=
  ∃ good : Law → Prop, Adjustable good ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : IntermediateField ℚ ℂ) (y z : Option ι → K),
    Counterexample y z K.val.toRingHom →
    ∃ i₀ : Option ι, Transcendental ℚ (y i₀ : ℂ) ∧
    ∃ (C : PacketSequence good y z i₀) (g : Reader K) (A : Family y z),
      Reads y z g ∧ (∀ D, Tests y z D (A D)) ∧
      Tendsto (fun t => (C.day t).k) atTop atTop ∧
      ∀ d D, ∀ h : d ≤ D, ∀ n : ℕ,
        (∀ᶠ t in atTop, ∀ σ : Arch,
          packetMean C g h (A D) n t σ ≤ cost C.η (card (Pivots C.J)) * d) ∧
        OnCoordinates C g h (A D) n

theorem coordinates (u : Packet71) : Coordinate71 := by
  obtain ⟨good,adj,upper⟩ := u
  refine ⟨good,adj,?_⟩
  intro ι _ _ K y z adv
  obtain ⟨i,ht,C,g,A,hg,a,grows,all⟩ := upper ι K y z adv
  refine ⟨i,ht,C,g,A,hg,a,grows,?_⟩
  intro d D h n
  exact ⟨(all d D h n).1,from_coordinates C hg h (A D) n (all d D h n).2⟩

end Schanuel.Sheet

#print axioms Schanuel.Sheet.Regular.arch
#print axioms Schanuel.Sheet.Near
#print axioms Schanuel.Sheet.Regular.near
#print axioms Schanuel.Sheet.system
#print axioms Schanuel.Sheet.continuous_late
#print axioms Schanuel.Sheet.coordinate_match
#print axioms Schanuel.Sheet.OnCoordinates
#print axioms Schanuel.Sheet.from_coordinates
#print axioms Schanuel.Sheet.Coordinate71
#print axioms Schanuel.Sheet.coordinates
