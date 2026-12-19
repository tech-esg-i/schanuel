module
public import Affine.SheetMinors

/-! Every point of the analytic sheets in a single constructed family.
The index map, scales, charts and pivots are chosen before the degrees.
A fixed rational reader and a fixed kernel presentation can be arbitrary. -/
@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
set_option maxHeartbeats 1500000
open Filter Module Places Approximation Topology
namespace Chart

variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    (S : PolynomialGap.Family x j) (v : ℕ → ℕ) (hv : Tendsto v atTop atTop)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {i₀ : Option ι} {good : Law → Prop} {d D n : ℕ}
    (C : PacketSequence good y z i₀) (ℓ : K → T)
    (hk : ∀ i, (C.day i).k = S.k (v i))

theorem point_le {H J : Type} [Fintype H] [Fintype J] [DecidableEq J]
    (h : d ≤ D) (B B' : Matrix H (Mon J D) ℂ)
    (same : ∀ (s : ℕ) (f : Fin s → H) (k : Fin s → Mon J D),
      (B.submatrix f k).det = 0 ↔ (B'.submatrix f k).det = 0) :
    pointRank h B' ≤ pointRank h B := by
  rw [rank_formula,rank_formula]
  refine one_sided (cut_pad h) (minor_gap same).1 (minor_gap ?_).2
  intro s f k
  rcases high_minor h f k with e | e
  · rw [e,e]
  · rw [e,e]
    exact same s f k

def verdict (g : Reader K) (h : d ≤ D) (A : ℕ → Test ι K D) (n : ℕ) : Prop :=
  let B := fun i a l => system C g (A l) i (coords S v ℓ i a)
  (∀ᶠ i in atTop, ∀ a : Point S v i,
    SheetMean C h B n i a ≤ cost C.η (card (Pivots C.J)) * d) ∧
  ∀ p : (∀ i, Point S v i), limsup (fun i => SheetMean C h B n i (p i)) atTop ≤
    cost C.η (card (Pivots C.J)) * d

include hv hk in
theorem every_point (slot : ∀ b ∈ Set.range y ∪ Set.range z, x (ℓ b) = (b:ℂ))
    (samp : ∀ i b, (C.day i).sample b = S.w (v i) (x ∘ j) (ℓ b))
    {g : Reader K} (hg : Reads y z g)
    (h : d ≤ D) (A : ℕ → Test ι K D) (n : ℕ)
    (upper : ∀ᶠ i in atTop, ∀ σ : Arch, packetMean C g h A n i σ ≤
      cost C.η (card (Pivots C.J)) * d) :
    verdict S v C ℓ g h A n := by
  let B := fun i a l => system C g (A l) i (coords S v ℓ i a)
  have cmp : ∀ᶠ i in atTop, ∀ l ∈ Finset.range n, ∀ a,
      pointRank h (B i a l) ≤ pointRank h (daily C g (A l) i 1) := by
    apply (eventually_all_finset _).mpr
    intro l _
    filter_upwards [all_minors S v hv C ℓ hk hg slot (A l)] with i hi a
    have eq : B i (atCenter S v i) l = daily C g (A l) i 1 :=
      coordinate_match C hg (A l) i _ 1 (fun b _ => (samp i b).symm)
    rw [← eq]
    exact point_le h _ _ (hi (atCenter S v i) a)
  have ev : ∀ᶠ i in atTop, ∀ a, SheetMean C h B n i a ≤
      cost C.η (card (Pivots C.J)) * d := by
    filter_upwards [cmp,upper] with i hi lim a
    apply le_trans _ (lim 1)
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.sum_le_sum fun l hl => hi l hl a)) (Nat.cast_nonneg _)
  refine ⟨ev, fun p => limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x:=(0:ℝ)) ?_) ?_⟩
  · intro i
    unfold SheetMean average
    positivity
  · exact ev.mono fun i hi => hi (p i)

end Chart

/-- Fine-sheet version for the normalized polynomial jet tests in the
integrated model. The statement requests no minor or point hypotheses. -/
def Fine71 : Prop :=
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
      (∃ g, Reads y z g) ∧ (∃ A : Family y z, ∀ D, Tests y z D (A D)) ∧
      ∀ g, Reads y z g → ∀ d D, ∀ h : d ≤ D, ∀ A, Tests y z D A →
        ∀ n, Chart.verdict S v C ℓ g h A n

theorem fine (u : UniformCut) : Fine71 := by
  obtain ⟨good,adj,pay⟩ := u
  refine ⟨good,adj,?_⟩
  intro ι _ _ K y z adv
  obtain ⟨i₀,ht⟩ := adv.mov
  obtain ⟨C,T,fi,x,m,j,S,ℓ,v,slot,hit,le,hk,samp⟩ :=
    @Approximation.chart_calendar ι K (@PolynomialGap.Sheets.of_estimates)
      (@_root_.Schanuel.Estimates.sheet_orbits) (@Places.PacketBound.of_estimates)
      good adj _ y z adv i₀ ht
  have hv := tendsto_atTop_mono le tendsto_id
  refine ⟨i₀,ht,C,T,fi,x,m,j,S,ℓ,v,slot,hit,hv,S.scales.comp hv,hk,samp,
    reader_exists adv,family_exists y z,?_⟩
  intro g hg d D h A a n
  exact Chart.every_point S v hv C ℓ hk slot samp hg h A n
    (original_sequence pay adv ht C hg h a n)

end Schanuel.Sheet

#print axioms Schanuel.Sheet.Chart.point_le
#print axioms Schanuel.Sheet.Chart.verdict
#print axioms Schanuel.Sheet.Chart.every_point
#print axioms Schanuel.Sheet.Fine71
#print axioms Schanuel.Sheet.fine
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Approximation.chart_calendar
