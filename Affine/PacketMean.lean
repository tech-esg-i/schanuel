module
public import Affine.PacketTests

/-! The same bound on the original sequence of packets. Any unbounded
set of failures would itself give packet data after reindexing. The
coherent evaluation agrees on the finitely many tests used here. -/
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

local notation "U₀" => hyperfilter ℕ

def packetMean (C : PacketSequence good y z i₀) (g : Reader K) (h : d ≤ D)
    (A : ℕ → Test ι K D) (n t : ℕ) (σ : Arch) :=
  average (card (Mon (Pivots C.J) d)) (fun l => pointRank h (daily C g (A l) t σ)) n

theorem original_sequence (pay : ForLaw good)
    (adv : Counterexample y z K.val.toRingHom) (ht : Transcendental ℚ (y i₀ : ℂ))
    (C : PacketSequence good y z i₀) {g : Reader K} (hg : Reads y z g)
    (h : d ≤ D) {A : ℕ → Test ι K D} (a : Tests y z D A) (n : ℕ) :
    ∀ᶠ t in atTop, ∀ σ : Arch,
      packetMean C g h A n t σ ≤ cost C.η (card (Pivots C.J)) * d := by
  classical
  by_contra bad
  have freq : ∃ᶠ t in atTop, ¬∀ σ : Arch,
      packetMean C g h A n t σ ≤ cost C.η (card (Pivots C.J)) * d :=
    fun e => bad (e.mono fun _ he => not_not.mp he)
  choose v le fails using frequently_atTop.mp freq
  obtain ⟨P,hp,eta,data⟩ := (reindex C v le).realize adv ht
  have ev := read_back C hg P v (fun i => (data i).2) A n
  have pay' : Paid P := pay ι _ K y z U₀ P hp
  have bound := all_arch P pay' h a n
  obtain ⟨i,eq,upper⟩ := (ev.and bound).exists
  apply fails i
  intro σ
  have e : ∑ l ∈ Finset.range n, pointRank h (daily C g (A l) (v i) σ) =
      ∑ l ∈ Finset.range n, values P h A i σ l := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [eq l (Finset.mem_range.mp hl) σ]
    exact evaluation_rank P h _ i σ
  rw [packetMean,average,e]
  have fin := upper σ
  rw [eta] at fin
  exact fin

def SheetMean (C : PacketSequence good y z i₀) (h : d ≤ D) {Y : ℕ → Type}
    (B : ∀ t, Y t → ℕ → Matrix (Mon (Option ι) D) (Mon (Pivots C.J) D) ℂ)
    (n t : ℕ) (x : Y t) :=
  average (card (Mon (Pivots C.J) d)) (fun l => pointRank h (B t x l)) n

/-- The geometric hypothesis involves one common point at each late
scale, with exact equality of the fixed test matrices. -/
def OnSheets (C : PacketSequence good y z i₀) (g : Reader K) (h : d ≤ D)
    (A : ℕ → Test ι K D) (n : ℕ) : Prop :=
  ∀ (Y : ℕ → Type) [∀ t, TopologicalSpace (Y t)] [∀ t, PreconnectedSpace (Y t)]
    (B : ∀ t, Y t → ℕ → Matrix (Mon (Option ι) D) (Mon (Pivots C.J) D) ℂ),
    (∀ᶠ t in atTop, ∀ l < n, Continuous (fun x => B t x l) ∧ MinorGap (fun x => B t x l)) →
    (∀ᶠ t in atTop, ∃ (x : Y t) (σ : Arch), ∀ l < n, B t x l = daily C g (A l) t σ) →
    (∀ᶠ t in atTop, ∀ x : Y t, SheetMean C h B n t x ≤ cost C.η (card (Pivots C.J)) * d) ∧
    ∀ p : (∀ t, Y t), limsup (fun t => SheetMean C h B n t (p t)) atTop ≤
      cost C.η (card (Pivots C.J)) * d

theorem to_sheets (C : PacketSequence good y z i₀) (g : Reader K) (h : d ≤ D)
    (A : ℕ → Test ι K D) (n : ℕ)
    (upper : ∀ᶠ t in atTop, ∀ σ : Arch,
      packetMean C g h A n t σ ≤ cost C.η (card (Pivots C.J)) * d) :
    OnSheets C g h A n := by
  intro Y _ _ B gap wit
  have ev : ∀ᶠ t in atTop, ∀ x : Y t, SheetMean C h B n t x ≤ cost C.η (card (Pivots C.J))*d := by
    filter_upwards [gap,wit,upper] with t ht hw hu
    obtain ⟨x,σ,eq⟩ := hw
    intro x'
    have same : ∑ l ∈ Finset.range n, pointRank h (B t x' l) =
        ∑ l ∈ Finset.range n, pointRank h (daily C g (A l) t σ) := by
      apply Finset.sum_congr rfl
      intro l hl
      have lt := Finset.mem_range.mp hl
      obtain ⟨cont,gap⟩ := ht l lt
      rw [← eq l lt]
      exact constant h _ cont gap x' x
    rw [SheetMean,average,same]
    exact hu σ
  refine ⟨ev,fun p => limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x:=(0:ℝ)) ?_) ?_⟩
  · intro t; unfold SheetMean average; positivity
  · exact ev.mono fun t ht => ht (p t)

/-- The arithmetic construction supplies the sequence, all fixed test
matrices and a rule for evaluating them. Only the sheet comparison has
extra hypotheses. -/
def Packet71 : Prop :=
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
        OnSheets C g h (A D) n

theorem packet (q : UniformCut) : Packet71 := by
  obtain ⟨good,adj,all⟩ := q
  refine ⟨good,adj,?_⟩
  intro ι _ _ K y z adv
  obtain ⟨i₀,ht⟩ := adv.mov
  obtain ⟨C⟩ := @Approximation.calendar ι K
    (@PolynomialGap.Sheets.of_estimates) (@_root_.Schanuel.Estimates.sheet_orbits)
    (@Places.PacketBound.of_estimates) good adj _ y z adv i₀ ht
  obtain ⟨g,hg⟩ := reader_exists adv
  obtain ⟨A,a⟩ := family_exists y z
  refine ⟨i₀,ht,C,g,A,hg,a,tendsto_atTop_mono C.grows tendsto_id,?_⟩
  intro d D h n
  have upper := original_sequence all adv ht C hg h (a D) n
  exact ⟨upper,to_sheets C g h (A D) n upper⟩

end Schanuel.Sheet

#print axioms Schanuel.Sheet.packetMean
#print axioms Schanuel.Sheet.original_sequence
#print axioms Schanuel.Sheet.SheetMean
#print axioms Schanuel.Sheet.OnSheets
#print axioms Schanuel.Sheet.to_sheets
#print axioms Schanuel.Sheet.Packet71
#print axioms Schanuel.Sheet.packet
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Approximation.calendar
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Approximation.PacketSequence.realize
#print axioms OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets.of_estimates
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Places.PacketBound.of_estimates
