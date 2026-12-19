module
public import Affine.CutObstruction
public import Affine.FineSheets

@[expose] public noncomputable section
namespace Schanuel.Sheet
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel
open PolyAction Matrix Groups Specialization MovingFlags ArithmeticPlane MomentPacking JetBound Flags
open Fintype (card)
open Filter Module Places Approximation Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
    {i₀ : Option ι} {good : Law → Prop} {d D n : ℕ}
    (C : PacketSequence good y z i₀)

section
variable {α J : Type} [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    {F : IntermediateField ℚ ℂ} {a b : Option α → F}
    {U : Ultrafilter ℕ} (P : ApproxData J a b U)

/-- One finite obstruction for any prescribed real slope. -/
theorem excess (c : ℝ) (L : ℕ)
    (hs : max (c * (card (Option α)).choose (card J)) (0:ℝ) < L) :
    let d := Simplex.degree (card (Option α)) L
    let m := 2*L*d
    ∀ D, ∀ h : d ≤ D,
      c * d < average (card (Mon J d)) (fun l => finrank P.M (flag P h l)) (m+1) := by
  let n := card (Option α)
  let q := card J
  have hq : q ≤ n := Fintype.card_le_of_injective P.pivot P.pivot_injective
  have hL : 0 < L := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hs)
  intro d m
  have hd : 0 < d := Nat.succ_pos _
  intro D h
  obtain ⟨scale,room⟩ := Simplex.enough n hL
  have lo := Simplex.full_count hq (by omega : 1 ≤ 2*L+1) scale room (total_ge P d m)
  have hfin := lo.trans (Nat.mul_le_mul_right _ (count_below P h m))
  let s := ∑ l ∈ Finset.range (m+1), finrank P.M (flag P h l)
  have cast : (L * (d:ℝ) + 1) * Simplex.size q d ≤ (s:ℝ) * n.choose q := by
    exact_mod_cast hfin
  have hp : (0:ℝ) < Simplex.size q d := by exact_mod_cast Simplex.pos q d
  have hn : (0:ℝ) < n.choose q := by exact_mod_cast Nat.choose_pos hq
  have key : c * n.choose q * d < L * (d:ℝ) + 1 :=
    lt_trans (mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_max_left _ _) hs)
      (by exact_mod_cast hd)) (lt_add_one _)
  rw [average,Mon.card]
  apply (lt_div_iff₀ hp).mpr
  apply lt_of_mul_lt_mul_right _ hn.le
  calc
    _ = c * n.choose q * d * Simplex.size q d := by ring
    _ < _ := (mul_lt_mul_of_pos_right key hp).trans_le cast

end

/-- A failure has a single finite test size, independent of the reader,
the frame, the lift degree and every choice of conjugate. -/
theorem packet_excess
    (adv : Counterexample y z K.val.toRingHom) (ht : Transcendental ℚ (y i₀ : ℂ))
    (c : ℝ) :
    ∃ d m : ℕ, 0 < d ∧ d < m ∧
      ∀ g, Reads y z g → ∀ D, ∀ h : d ≤ D, ∀ A, Tests y z D A →
        ∀ᶠ i in atTop, ∀ σ : Arch, c*d < packetMean C g h A (m+1) i σ := by
  classical
  obtain ⟨L,hs⟩ := exists_nat_gt
    (max (c * (card (Option ι)).choose (card (Pivots C.J))) (0:ℝ))
  let d := Simplex.degree (card (Option ι)) L
  let m := 2*L*d
  have hd : 0 < d := Nat.succ_pos _
  have hL : 0 < L := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hs)
  have hm : d < m := by unfold m; nlinarith
  refine ⟨d,m,hd,hm,?_⟩
  intro g hg D h A a
  by_contra bad
  have freq : ∃ᶠ i in atTop, ¬∀ σ : Arch, c*d < packetMean C g h A (m+1) i σ :=
    fun e => bad (e.mono fun _ he => not_not.mp he)
  choose v le fails using frequently_atTop.mp freq
  obtain ⟨P,_,_,data⟩ := (reindex C v le).realize adv ht
  have ev := read_back C hg P v (fun i => (data i).2) A (m+1)
  obtain ⟨i,eq,rk⟩ := (ev.and (stable P h a (m+1))).exists
  apply fails i
  intro σ
  have e : ∑ l ∈ Finset.range (m+1), pointRank h (daily C g (A l) (v i) σ) =
      ∑ l ∈ Finset.range (m+1), finrank P.M (flag P h l) := by
    apply Finset.sum_congr rfl
    intro l hl
    have lt := Finset.mem_range.mp hl
    rw [eq l lt σ]
    exact (evaluation_rank P h (A l) i σ).trans (rk σ l lt)
  rw [packetMean,average,e]
  exact excess P c L hs D h

namespace Chart
variable {T : Type} [Fintype T] {m : ℕ} {x : T → ℂ} {j : Fin m → T}
    (S : PolynomialGap.Family x j) (v : ℕ → ℕ) (hv : Tendsto v atTop atTop)
variable (ℓ : K → T) (hk : ∀ i, (C.day i).k = S.k (v i))
    (slot : ∀ b ∈ Set.range y ∪ Set.range z, x (ℓ b) = (b:ℂ))
    (samp : ∀ i b, (C.day i).sample b = S.w (v i) (x ∘ j) (ℓ b))

def orderMean (g : Reader K) (h : d ≤ D) (A : ℕ → Test ι K D) (n i : ℕ)
    (p : Point S v i) :=
  SheetMean C h (fun t a l => system C g (A l) t (coords S v ℓ t a)) n i p

include hv hk slot samp in
theorem same_mean {g : Reader K} (hg : Reads y z g) (h : d ≤ D)
    (A : ℕ → Test ι K D) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ p, orderMean C S v ℓ g h A n i p = packetMean C g h A n i 1 := by
  have e := (eventually_all_finset (Finset.range n)).mpr
    (fun l _ => all_minors S v hv C ℓ hk hg slot (A l))
  filter_upwards [e] with i hi p
  unfold orderMean SheetMean packetMean average
  congr 2
  refine Finset.sum_congr rfl fun l hl => ?_
  have eq : system C g (A l) i (coords S v ℓ i (atCenter S v i)) = daily C g (A l) i 1 :=
    coordinate_match C hg (A l) i _ 1 (fun b _ => (samp i b).symm)
  dsimp only
  rw [← eq]
  exact le_antisymm (point_le h _ _ (hi l hl _ _)) (point_le h _ _ (hi l hl _ _))

include hv hk slot samp in
/-- A strict lower bound, simultaneously at *all* points of every late
sheet. No contact order, limiting plane or containment lemma is assumed. -/
theorem escape (adv : Counterexample y z K.val.toRingHom)
    (ht : Transcendental ℚ (y i₀ : ℂ)) (c : ℝ) :
    ∃ d m : ℕ, 0 < d ∧ d < m ∧
      ∀ g, Reads y z g → ∀ D, ∀ h : d ≤ D, ∀ A, Tests y z D A →
        ∀ᶠ i in atTop, ∀ p, c*d < orderMean C S v ℓ g h A (m+1) i p := by
  obtain ⟨d,m,hd,hm,large⟩ := packet_excess C adv ht c
  refine ⟨d,m,hd,hm,?_⟩
  intro g hg D h A a
  filter_upwards [large g hg D h A a,same_mean C S v hv ℓ hk slot samp hg h A (m+1)]
    with i hi eq p
  rw [eq p]
  exact hi 1

end Chart
end Schanuel.Sheet

#print axioms Schanuel.Sheet.packet_excess
#print axioms Schanuel.Sheet.Chart.orderMean
#print axioms Schanuel.Sheet.Chart.same_mean
#print axioms Schanuel.Sheet.Chart.escape
#print axioms Schanuel.Sheet.excess
