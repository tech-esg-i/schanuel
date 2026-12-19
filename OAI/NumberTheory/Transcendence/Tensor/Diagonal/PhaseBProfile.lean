module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Hom.Set
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

-- MathDB adaptation. Explicit proofs below replace the upstream tactic calls.
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
/-!
# Second cut of the tensor diagonal: factoring a soup

For phase B in `Final`. Compare *Exponential approximate stabilizer
rank and Pauli tests for product states*, "Diagonal assembly" (map
packing into short programs). Here, the second spatial cut shrinks
a multiset of rows.

* Group configurations by a profile: distinct keys, each with
  **net** charges, serialized sparsely. This profile must have
  small volume by hypothesis and pass the public conditions on the input.
* At a fixed profile, the sum factors. Each factor will be a small
  slab with few terminals, exposing just that key and summary.
* Since the total profile description budget is well below host
  bandwidth, we'll use slab compression, then repackage the result
  as the value of a new smaller soup.

Important: We sum over profiles passing only **simple** public checks.
Thus profiles can represent impossible key groups or even noncanonical
serializations. Their contributions are exactly zero at this stage.
Compression later deals with all profiles (not necessarily preserving
these zeros).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ## Canonical serialization of sparse vectors -/

namespace Sparse

variable {C : Type} {n b : ℕ}

/-- Summary of a packet list. -/
def summary (f : Fin n → C × Signed b) : C → ℤ :=
  ∑ i, postAt (f i).1 (f i).2.val

variable [LinearOrder C]

def Sorted (f : Fin n → C × Signed b) : Prop :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (fun i => (f i).1)

namespace Sorted

variable {f : Fin n → C × Signed b}

theorem read (hf : Sorted f) (i : Fin n) :
    summary f (f i).1 = (f i).2.val := by
  have h := hf.2.injective
  simp only [summary, Finset.sum_apply, postAt_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · exact fun j _ hji => ite_eq_right fun e => hji (h e.symm)

/-- The coordinate sequence maps onto the nonzero support. -/
private def index (hf : Sorted f) (q : C → ℤ) (hq : summary f = q) :
    Fin n ≃o {a // q a ≠ 0} := by
  let g (i : Fin n) : {a // q a ≠ 0} :=
    ⟨(f i).1, by rw [← hq, hf.read]; exact hf.1 i⟩
  have hg : StrictMono g := fun _ _ h => hf.2 h
  exact hg.orderIsoOfSurjective _ (by
    intro a; by_contra hn
    apply a.property
    rw [← congrFun hq a.val]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => hn ⟨i, Subtype.ext e.symm⟩)

theorem load_eq (hf : Sorted f) : load (summary f) = n :=
  (Nat.card_congr (hf.index _ rfl).symm.toEquiv).trans (Nat.card_fin _)

theorem unique {g : Fin n → C × Signed b} (hf : Sorted f) (hg : Sorted g)
    (he : summary f = summary g) : f = g := by
  have : hf.index _ he = hg.index _ rfl := Subsingleton.elim _ _
  funext i
  have e : (f i).1 = (g i).1 := congrArg (fun e => (e i).val) this
  refine Prod.ext e (Subtype.ext ?_)
  rw [← hf.read, ← hg.read, he, e]

end Sorted

theorem exists_sorted [Finite C] (q : C → ℤ) (hn : load q = n)
    (hq : ∀ a, (q a).natAbs ≤ 2^b) :
    ∃ f : Fin n → C × Signed b, Sorted f ∧ summary f = q := by
  let := Fintype.ofFinite C
  let e : Fin n ≃o {a // q a ≠ 0} :=
    Fintype.orderIsoFinOfCardEq _ (Nat.card_eq_fintype_card.symm.trans hn)
  let f (i : Fin n) := ((e i).val, (⟨q (e i), hq _⟩ : Signed b))
  have hf : Sorted f := ⟨fun i => (e i).property, fun _ _ h => e.strictMono h⟩
  refine ⟨f, hf, ?_⟩
  funext a
  by_cases ha : q a ≠ 0
  · obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    have : (e i).val = a := congrArg Subtype.val hi
    rw [← this]
    exact hf.read i
  · rw [not_ne_iff.mp ha]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun (he : a = (e i).val) =>
      ha (he.symm ▸ (e i).property)

end Sparse

/-! ## Public summary coordinates -/

variable (s : Scale)

/-- Fan-in budget for local recognition before the recut. -/
abbrev width := s.B 1000
/-- Cost budget for local recognition before the recut. -/
abbrev fuel := s.B (10^200)

structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData (width s) (fuel s)

/-- Group row-count bound. -/
abbrev block := s.B (10^950)
/-- Upper bound on packets per group. -/
abbrev packetLimit := s.B (10^960)
/-- Bit length budget for packet amounts. -/
abbrev amountFuel := s.B (10^220)
/-- Total volume (number of packets) budget. -/
def quota := 3 * (s.N * s.B (peak-gap))

abbrev Index := Fin (packetLimit s)
abbrev Slots {s : Scale} (n : Index s) := Fin (n.val+1)

/-- Extra public coordinates: cardinality, exponent, negative exponent. -/
abbrev Extra := Option Bool

def extra (c e ne : ℤ) : Extra → ℤ
  | none => c
  | some true => e
  | some false => ne

/-- Supply a fixed charge from one pid. -/
def once {C : Type} (v : C → ℤ) (p : s.pid) : C → ℤ :=
  if p = (fun _ => false) then v else 0

theorem sum_once {C : Type} (v : C → ℤ) (c : C) :
    ∑ p, once s v p c = v c := by
  rw [Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)]
  · simp [once]
  · intro p _ hp
    simp [once, hp]

namespace Starter

variable {s} (A : Starter s)

abbrev Public := A.Coord ⊕ Extra

def publicRow (r : A.Row) : A.Public → ℤ :=
  Sum.elim (A.charge r) (extra 1 (A.exp r) (- A.exp r))

def offsets : Extra → ℤ :=
  extra (- A.cap) 0 (- s.D)

def publicExt (p : s.pid) (b : Bool) : A.Public → ℤ :=
  Sum.elim (A.extCharge p b) (once s A.offsets p)

def publicThreshold : A.Public → Bool :=
  Sum.elim A.threshold (fun _ => false)

def hot : A.Public := .inr (some true)

/-- Test a public summary against the exterior data. -/
def Admits (x : s.Input) (q : A.Public → ℤ) : Prop :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat

abbrev publicSum := Jobs.total A.publicRow

theorem publicSum_eq (m : Multiset A.Row) :
    A.publicSum m =
    Sum.elim (A.charges m) (extra m.card (A.exponent m) (- A.exponent m)) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [map_zero]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;> simp [Soup.charges, extra, Soup.exponent]
  | cons r m ih =>
    have : A.publicSum (r ::ₘ m) = A.publicRow r + A.publicSum m := by
      simp [publicSum, Jobs.total]
    rw [this, ih]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;>
      simp [publicRow, Soup.charges, extra, Soup.exponent, add_comm]

theorem admits_iff (x : s.Input) (q : A.Public → ℤ) :
    A.Admits x q ↔
      (∀ c, q (.inl c) + ∑ p, A.extCharge p (x p) c ≤ (A.threshold c).toNat) ∧
      q (.inr none) ≤ A.cap ∧
      q (.inr (some false)) ≤ s.D ∧
      q A.hot ≤ 0 := by
  simp [Admits, Sum.forall, Option.forall, Bool.forall_bool, publicExt,
    sum_once, offsets, extra, publicThreshold, hot]

theorem valid_iff (x : s.Input) (m : Multiset A.Row) :
    A.Valid x m ↔ A.Admits x (A.publicSum m) := by
  rw [admits_iff, publicSum_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, extra, hot, Int.ofNat_le,
    show -(A.exponent m) ≤ s.D ↔ -(s.D : ℤ) ≤ A.exponent m from by omega]
  exact ⟨fun h => ⟨h.charges, h.size, h.lo, h.hi⟩, fun ⟨c, s, l, h⟩ => ⟨s, l, h, c⟩⟩

theorem load_publicSum (m : Multiset A.Row) :
    load (A.publicSum m) ≤ load (A.charges m) + 3 := by
  rw [publicSum_eq, load_sum_elim]
  exact Nat.add_le_add_left ((load_le_card _).trans (by simp [Extra])) _

/-- One small group has a short sequence of packets. -/
theorem public_bounds (m : Multiset A.Row) (hne : m ≠ 0) (hm : m.card ≤ block s) :
    0 < load (A.publicSum m) ∧
    load (A.publicSum m) ≤ packetLimit s ∧
    ∀ a, (A.publicSum m a).natAbs ≤ 2 ^ amountFuel s := by
  refine ⟨(load_pos_iff _).mpr ⟨.inr none, ?_⟩, (A.load_publicSum m).trans ?_, ?_⟩
  · simp [publicSum_eq, extra, hne]
  · exact (
      let +zeta cert14 := (@Recut.Starter.toSoup (@s) (@A));
      let +zeta cert23 := (@load (@Soup.Coord (@s) cert14) (@Soup.charges (@s) cert14 (@m)));
      let +zeta cert35 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2));
      let +zeta cert36 := (@BoundCore.v (@s) cert35);
      let +zeta cert38 := (@Recut.packetLimit (@s));
      let +zeta cert42 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert49 := (@_root_.Multiset.card (@Soup.Row (@s) cert14) (@m));
      let +zeta cert53 := (@BoundCore.v (@s) cert42);
      let +zeta cert62 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert64 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert67 := (@BoundCore.v (@s) cert62);
      let +zeta cert104 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
      let +zeta cert105 := (@BoundCore.v (@s) cert104);
      let +zeta cert113 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert119 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert120 := (@BoundCore.v (@s) cert119);
      (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert23 (nat_lit 3)) cert36
        cert38 (@BoundCore.R_add (@s) true cert23 (nat_lit 3) cert42 (nat_lit 1) (nat_lit 1) (@BoundCore.R_trans true
        cert23 (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert49 (@Recut.fuel (@s))) cert53
        (@Soup.FastData.load_charges (@s) cert14 (@Recut.width (@s)) (@Recut.fuel (@s)) (@Recut.Starter.data (@s) (@A))
        (@m)) (@BoundCore.R_mul (@s) true cert49 (@Recut.fuel (@s)) cert62 cert64 (@BoundCore.R_trans true cert49
        (@Recut.block (@s)) cert67 (@hm) (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ
        (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10)
        (nat_lit 950))) cert67 (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
        (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200))) (@BoundCore.v (@s) cert64)
        (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))
        (@BoundCore.R_trans true (nat_lit 3) cert105 cert53 (@BoundCore.R_of_eq true (nat_lit 3) cert105
        (@BoundCore.v_lit (@s) (nat_lit 3))) (@_root_.Nat.le_of_lt cert105 cert53 (@BoundCore.lt_of_dom (@s) cert104
        cert42 cert113)))) (@_root_.Nat.le_trans cert36 cert120 cert38 (@_root_.Nat.le_of_lt cert36 cert120
        (@BoundCore.lt_of_dom (@s) cert35 cert119 cert113)) (@BoundCore.R_of_eq false (@Scale.B (@s) (@_root_.HPow.hPow ℕ
        ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10)
        (nat_lit 960))) cert120 (@BoundCore.v_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
  · rw [publicSum_eq]
    have h : (A.exponent m).natAbs ≤ 2 ^ amountFuel s := by
      exact (
          let +zeta cert9 := (@Recut.Starter.toSoup (@s) (@A));
          let +zeta cert16 := (@_root_.Int.natAbs (@Soup.exponent (@s) cert9 (@m)));
          let +zeta cert23 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 2));
          let +zeta cert24 := (@BoundCore.v (@s) cert23);
          let +zeta cert25 := (@_root_.Nat.pow (nat_lit 2) cert24);
          let +zeta cert40 := (@Recut.amountFuel (@s));
          let +zeta cert41 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
            (@_root_.Nat.instMonoid)))) (nat_lit 2) cert40);
          let +zeta cert49 := (@_root_.Multiset.card (@Soup.Row (@s) cert9) (@m));
          let +zeta cert52 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
            (@_root_.Nat.instMonoid)))) (nat_lit 2) (@Recut.fuel (@s)));
          let +zeta cert62 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert64 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
          let +zeta cert65 := (@BoundCore.v (@s) cert64);
          let +zeta cert66 := (@_root_.Nat.pow (nat_lit 2) cert65);
          let +zeta cert67 := (@BoundCore.v (@s) cert62);
          let +zeta cert68 := (@_root_.Nat.pow (nat_lit 2) cert67);
          let +zeta cert94 := (@_root_.Eq.refl (@_root_.Bool) true);
          let +zeta cert100 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
          let +zeta cert115 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert116 := (@BoundCore.v (@s) cert115);
          let +zeta cert117 := (@_root_.Nat.pow (nat_lit 2) cert116);
          (@_root_.Nat.le_trans cert16 cert25 cert41 (@BoundCore.R_trans true cert16 (@_root_.HMul.hMul ℕ ℕ ℕ
            (@_root_.instHMul ℕ (@_root_.instMulNat)) cert49 cert52) cert25 (@Soup.FastData.exponent_bound (@s) cert9
            (@Recut.width (@s)) (@Recut.fuel (@s)) (@Recut.Starter.data (@s) (@A)) (@m)) (@BoundCore.L_mul (@s) true cert49
            cert52 cert62 (nat_lit 1) (nat_lit 1) (@BoundCore.R_trans true cert49 cert66 cert68 (@BoundCore.R_trans true
            cert49 (@Recut.block (@s)) cert66 (@hm) (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ
            (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10)
            (nat_lit 950))) cert66 (@BoundCore.L_B (@s) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
            (@_root_.Nat.le_of_lt cert66 cert68 (@BoundCore.two_lt cert65 cert67 (@BoundCore.lt_of_dom (@s) cert64 cert62
            cert94)))) (@BoundCore.L_pow (@s) true (nat_lit 2) (@Recut.fuel (@s)) cert100 cert62 (@BoundCore.L_lit_hi (@s)
            (nat_lit 2) (nat_lit 1) cert94) (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ
            (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10)
            (nat_lit 200))) cert67 (@BoundCore.v_B (@s) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
            (@_root_.Nat.le_trans cert25 cert117 cert41 (@_root_.Nat.le_of_lt cert25 cert117 (@BoundCore.two_lt cert24
            cert116 (@BoundCore.lt_of_dom (@s) cert23 cert115 cert94))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert40
            cert100 cert115 (@BoundCore.L_lit_lo (@s) (nat_lit 2) (nat_lit 1) cert94) (@BoundCore.R_of_eq false (@Scale.B
            (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
            (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 220))) cert116 (@BoundCore.v_B (@s) (nat_lit
            10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
    rintro (a | (_ | (_ | _))) <;> simp only [Sum.elim_inl, Sum.elim_inr, extra]
    · exact (
        let +zeta cert9 := (@Recut.Starter.toSoup (@s) (@A));
        let +zeta cert19 := (@_root_.Int.natAbs (@Soup.charges (@s) cert9 (@m) (@a)));
        let +zeta cert27 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 3));
        let +zeta cert28 := (@BoundCore.v (@s) cert27);
        let +zeta cert29 := (@_root_.Nat.pow (nat_lit 2) cert28);
        let +zeta cert44 := (@Recut.amountFuel (@s));
        let +zeta cert45 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert44);
        let +zeta cert53 := (@_root_.Multiset.card (@Soup.Row (@s) cert9) (@m));
        let +zeta cert56 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) (@Recut.fuel (@s)));
        let +zeta cert57 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (@Recut.fuel (@s)) cert56);
        let +zeta cert67 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert69 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
        let +zeta cert70 := (@BoundCore.v (@s) cert69);
        let +zeta cert71 := (@_root_.Nat.pow (nat_lit 2) cert70);
        let +zeta cert72 := (@BoundCore.v (@s) cert67);
        let +zeta cert73 := (@_root_.Nat.pow (nat_lit 2) cert72);
        let +zeta cert99 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert104 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
        let +zeta cert105 := (@BoundCore.v (@s) cert104);
        let +zeta cert106 := (@_root_.Nat.pow (nat_lit 2) cert105);
        let +zeta cert111 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200)));
        let +zeta cert119 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert130 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert131 := (@BoundCore.v (@s) cert130);
        let +zeta cert132 := (@_root_.Nat.pow (nat_lit 2) cert131);
        (@_root_.Nat.le_trans cert19 cert29 cert45 (@BoundCore.R_trans true cert19 (@_root_.HMul.hMul ℕ ℕ ℕ
          (@_root_.instHMul ℕ (@_root_.instMulNat)) cert53 cert57) cert29 (@Soup.FastData.charges_bound (@s) cert9
          (@Recut.width (@s)) (@Recut.fuel (@s)) (@Recut.Starter.data (@s) (@A)) (@m) (@a)) (@BoundCore.L_mul (@s) true
          cert53 cert57 cert67 (nat_lit 1) (nat_lit 2) (@BoundCore.R_trans true cert53 cert71 cert73 (@BoundCore.R_trans
          true cert53 (@Recut.block (@s)) cert71 (@hm) (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ
          (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10)
          (nat_lit 950))) cert71 (@BoundCore.L_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          (@_root_.Nat.le_of_lt cert71 cert73 (@BoundCore.two_lt cert70 cert72 (@BoundCore.lt_of_dom (@s) cert69 cert67
          cert99)))) (@BoundCore.L_mul (@s) true (@Recut.fuel (@s)) cert56 cert67 (nat_lit 1) (nat_lit 1)
          (@BoundCore.R_trans true (@Recut.fuel (@s)) cert106 cert73 (@BoundCore.R_of_eq true cert111 cert106
          (@BoundCore.L_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
          (@_root_.Nat.le_of_lt cert106 cert73 (@BoundCore.two_lt cert105 cert72 (@BoundCore.lt_of_dom (@s) cert104 cert67
          cert99)))) (@BoundCore.L_pow (@s) true (nat_lit 2) (@Recut.fuel (@s)) cert119 cert67 (@BoundCore.L_lit_hi (@s)
          (nat_lit 2) (nat_lit 1) cert99) (@BoundCore.R_of_eq true cert111 cert72 (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
          (@_root_.Nat.le_trans cert29 cert132 cert45 (@_root_.Nat.le_of_lt cert29 cert132 (@BoundCore.two_lt cert28
          cert131 (@BoundCore.lt_of_dom (@s) cert27 cert130 cert99))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert44
          cert119 cert130 (@BoundCore.L_lit_lo (@s) (nat_lit 2) (nat_lit 1) cert99) (@BoundCore.R_of_eq false (@Scale.B
          (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 220))) cert131 (@BoundCore.v_B (@s) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
    · rw [Int.natAbs_natCast]; exact (
        let +zeta cert14 := (@_root_.Multiset.card (@Soup.Row (@s) (@Recut.Starter.toSoup (@s) (@A))) (@m));
        let +zeta cert22 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
        let +zeta cert23 := (@BoundCore.v (@s) cert22);
        let +zeta cert24 := (@_root_.Nat.pow (nat_lit 2) cert23);
        let +zeta cert39 := (@Recut.amountFuel (@s));
        let +zeta cert40 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert39);
        let +zeta cert64 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert65 := (@BoundCore.v (@s) cert64);
        let +zeta cert66 := (@_root_.Nat.pow (nat_lit 2) cert65);
        let +zeta cert72 := (@_root_.Eq.refl (@_root_.Bool) true);
        (@_root_.Nat.le_trans cert14 cert24 cert40 (@BoundCore.R_trans true cert14 (@Recut.block (@s)) cert24 (@hm)
          (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 950))) cert24 (@BoundCore.L_B (@s)
          (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          (@_root_.Nat.le_trans cert24 cert66 cert40 (@_root_.Nat.le_of_lt cert24 cert66 (@BoundCore.two_lt cert23 cert65
          (@BoundCore.lt_of_dom (@s) cert22 cert64 cert72))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert39
          (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) cert64 (@BoundCore.L_lit_lo (@s) (nat_lit 2)
          (nat_lit 1) cert72) (@BoundCore.R_of_eq false (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ
          (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 220))) cert65
          (@BoundCore.v_B (@s) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
    · simpa
    · exact h

/-- Total serialized length budget, from **net** charges in each key group. -/
theorem grouped_bound (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m) :
    ∑ᶠ k, load (A.publicSum (A.group m k)) ≤ quota s := by
  suffices (∑ᶠ k, load (A.publicSum (A.group m k))) ≤ 3 * A.sparsity m from
    this.trans (Nat.mul_le_mul_left _ (A.small.sparse x m h))
  let := Fintype.ofFinite A.Key
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i e; rw [e, map_zero, load_zero]; exact Nat.zero_le _
  · refine (A.load_publicSum _).trans ?_
    unfold load
    omega

/-! ## Profiles -/

abbrev Packet := A.Public × Signed (amountFuel s)
abbrev Job := Capsule A.Key A.Packet (packetLimit s)
abbrev Profile := Finset A.Job

def summary (j : A.Job) : A.Public → ℤ := Sparse.summary j.packets
def net (p : A.Profile) : A.Public → ℤ := ∑ j : p, A.summary j.val
def temperature (p : A.Profile) := A.net p A.hot

structure Allowed (x : s.Input) (p : A.Profile) : Prop where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  admits : A.Admits x (A.net p)

theorem temperature_le {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    A.temperature p ≤ 0 :=
  ((A.admits_iff ..).mp h.admits).2.2.2

abbrev publicCodec : Codec A.Public :=
  A.data.coord.sum Codec.bool.option

abbrev packetCodec : Codec A.Packet :=
  A.publicCodec.prod (Codec.signed _)

/-! ## Executions

At each job, a sorted vector of rows with this key, presenting
exactly this job's summary. The job packets themselves must be canonically
sorted (and have nonzero amounts). These checks are private to one job.
-/

abbrev Vec := Fin (block s) → Option A.Row

def Sorted (j : A.Job) : Prop :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets

def Ordered (v : A.Vec) : Prop :=
  letI := A.data.row.option.order
  Monotone v

def Pure (k : A.Key) (v : A.Vec) : Prop :=
  ∀ r ∈ contents v, A.key r = k

def Pass (j : A.Job) (v : A.Vec) : Prop :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum (contents v) = A.summary j

abbrev State (j : A.Job) := {v // A.Pass j v}

def emit (j : A.Job) (v : A.State j) := contents v.val

theorem sorted_load {j : A.Job} (h : A.Sorted j) :
    load (A.summary j) = j.length :=
  letI := A.publicCodec.order
  Sparse.Sorted.load_eq h

theorem load_emit (j : A.Job) (v : A.State j) :
    load (A.publicSum (A.emit j v)) = j.length := by
  rw [emit, v.property.2.2.2]
  exact A.sorted_load v.property.1

theorem sorted_unique {i j : A.Job} (hi : A.Sorted i) (hj : A.Sorted j)
    (hk : i.key = j.key) (he : A.summary i = A.summary j) : i = j := by
  have hl : i.length = j.length := by rw [← A.sorted_load hi, he, A.sorted_load hj]
  have hn : i.index = j.index := Fin.ext (Nat.succ.inj hl)
  rcases i with ⟨_, _, _⟩
  rcases j with ⟨_, _, _⟩
  cases hk; cases hn
  let := A.publicCodec.order
  exact congrArg _ (Sparse.Sorted.unique hi hj he)

theorem emit_ne (j : A.Job) (v : A.State j) :
    A.emit j v ≠ 0 := by
  intro e
  have := A.load_emit j v
  rw [e, map_zero, load_zero] at this
  exact Nat.succ_ne_zero _ this.symm

theorem faithful : Jobs.Faithful Capsule.key A.key A.emit where
  tagged _ v := v.property.2.2.1
  ne := A.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (A.emit_ne i v)
    refine A.sorted_unique v.property.1 w.property.1
      ((v.property.2.2.1 _ hr).symm.trans (w.property.2.2.1 _ ?_)) ?_
    · rw [e] at hr; exact hr
    · rw [← v.property.2.2.2, ← w.property.2.2.2]
      exact congrArg _ e
  inj j v w e :=
    letI := A.data.row.option.order
    Subtype.ext (contents_inj v.property.2.1 w.property.2.1 e)

/-- Each nonempty fiber can be decoded separately. -/
theorem localize (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m)
    (k : A.Key) (hk : Jobs.fiber A.key m k ≠ 0) :
    ∃ j : A.Job, j.key = k ∧ ∃ v, A.emit j v = Jobs.fiber A.key m k := by
  let g := Jobs.fiber A.key m k
  have hg : g.card ≤ block s := A.small.group x m h k
  obtain ⟨h1, h2, h3⟩ := A.public_bounds g hk hg
  let n : Index s := ⟨load (A.publicSum g) - 1, by omega⟩
  let := A.publicCodec.order
  obtain ⟨f, hf, e⟩ := Sparse.exists_sorted _ (n := n.val+1)
    (Nat.sub_add_cancel h1).symm h3
  let := A.data.row.option.order
  obtain ⟨v, hv, ev⟩ := exists_contents_eq (I := Fin (block s)) g (by simpa)
  have hp : A.Pure k v := fun r hr => ((Jobs.mem_fiber A.key).mp (ev ▸ hr)).2
  let j : A.Job := ⟨k, n, f⟩
  exact ⟨j, rfl, ⟨v, hf, hv, hp, by rw [ev]; exact e.symm⟩, ev⟩

theorem public_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.publicSum (Jobs.aggregate A.emit p v) = A.net p := by
  rw [Jobs.aggregate, map_sum]
  exact Finset.sum_congr rfl fun j _ => (v j).property.2.2.2

theorem aggregate_valid (x : s.Input) (p : A.Profile)
    (hd : Jobs.Distinct Capsule.key p) (v : Jobs.Choices A.State p) :
    A.Valid x (Jobs.aggregate A.emit p v) ↔ A.Allowed x p := by
  let m := Jobs.aggregate A.emit p v
  have hm : A.Valid x m ↔ A.Admits x (A.net p) := by rw [valid_iff, A.public_aggregate]
  refine ⟨fun h => ⟨hd, ?_, hm.mp h⟩, fun h => hm.mpr h.admits⟩
  refine le_trans ?_ (A.grouped_bound x m h)
  let := Fintype.ofFinite A.Key
  rw [finsum_eq_sum_of_fintype]
  let e : p ↪ A.Key := ⟨fun j => j.val.key, hd⟩
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map e)))
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : A.group m (e j) = A.emit _ (v j) := A.faithful.read hd v j
  rw [this, A.load_emit]

/-! ## Factorization of the starting value -/

def factor (j : A.Job) : ℤ :=
  ∑ᶠ v : A.State j, A.weights (A.emit j v)

theorem exponent_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.exponent (Jobs.aggregate A.emit p v) = A.temperature p := by
  rw [temperature, ← A.public_aggregate p v, publicSum_eq]
  rfl

theorem weights_sum (S : Soup s) {I : Type} [Fintype I] (f : I → Multiset S.Row) :
    S.weights (∑ i, f i) = ∏ i, S.weights (f i) := by
  let g : Multiset S.Row →+ Multiset ℤ :=
    { toFun := Multiset.map S.weight
      map_add' := by simp
      map_zero' := by simp }
  change (g _).prod = _
  rw [map_sum, Multiset.prod_sum]
  rfl

theorem val_eq (x : s.Input) :
    A.val x =
      ∑ᶠ p : {p // A.Allowed x p},
        (2:ℝ) ^ A.temperature p.val * ((∏ j : p.val, A.factor j.val : ℤ) : ℝ) := by
  refine (A.faithful.tally_prod A.term (A.Valid x) (A.Allowed x)
    (fun p => (2:ℝ) ^ A.temperature p)
    (fun j v => (A.weights (A.emit j v) : ℝ))
    (A.localize x) (fun _ h => h.distinct) (A.aggregate_valid x) ?_).trans ?_
  · intro p v
    rw [Soup.term, exponent_aggregate, Jobs.aggregate, weights_sum, Int.cast_prod]
  · refine finsum_congr fun p => ?_
    rw [Int.cast_prod]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    let := Fintype.ofFinite (A.State j.val)
    simp [factor, finsum_eq_sum_of_fintype]

end Starter

/-! ## Encoding budget and profile entropy -/

/-- Bits per packet slot. -/
abbrev tape := s.B (10^230)
/-- Compression budget exponent. -/
def recutIndex := peak - gap / 2
/-- Total bits budget. -/
def volume := s.N * s.B recutIndex

variable {s}

/-- Terminals for a job of this length. -/
def terminals (n : Index s) := (n.val+1) * tape s

theorem terminals_pos (n : Index s) : 0 < terminals n :=
  Nat.mul_pos (Nat.succ_pos _) (s.B_pos _)

abbrev Terminals (n : Index s) := Fin (terminals n)

def terminal (n : Index s) : (Slots n × Fin (tape s)) ≃ Terminals n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl)

namespace Starter

variable (A : Starter s)

theorem sum_terminals {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    ∑ j : p, terminals j.val.index ≤ volume s := by
  simp only [terminals, ← Finset.sum_mul]
  change Capsule.volume p * tape s ≤ _
  exact (
      let +zeta cert23 := (@Recut.Capsule.volume (@Soup.Key (@s) (@Recut.Starter.toSoup (@s) (@A)))
        (@Recut.Starter.Packet (@s) (@A)) (@Recut.packetLimit (@s)) (@p));
      let +zeta cert33 := (@BoundCore.G.mk (nat_lit 1) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3));
      let +zeta cert34 := (@BoundCore.v (@s) cert33);
      let +zeta cert36 := (@Recut.volume (@s));
      let +zeta cert40 := (@BoundCore.G.mk (nat_lit 1) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3));
      let +zeta cert42 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert69 := (@Scale.B (@s) (@_root_.HSub.hSub ℕ ℕ ℕ (@_root_.instHSub ℕ (@_root_.instSubNat)) (@peak)
        (@gap)));
      let +zeta cert71 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
      let +zeta cert78 := (@BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert79 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert80 := (@BoundCore.v (@s) cert78);
      let +zeta cert82 := (@BoundCore.v_N (@s));
      let +zeta cert112 := (@BoundCore.G.mk (nat_lit 1) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert113 := (@BoundCore.v (@s) cert112);
      let +zeta cert123 := (@Scale.B (@s) (@Recut.recutIndex));
      let +zeta cert124 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      (@_root_.Nat.le_trans (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert23 (@Recut.tape (@s)))
        cert34 cert36 (@BoundCore.R_mul (@s) true cert23 (@Recut.tape (@s)) cert40 cert42 (@BoundCore.R_trans true cert23
        (@Recut.quota (@s)) (@BoundCore.v (@s) cert40) (@Recut.Starter.Allowed.volume (@s) (@A) (@x) (@p) (@h))
        (@BoundCore.R_mul (@s) true (nat_lit 3) (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat))
        (@Scale.N (@s)) cert69) cert71 (@BoundCore.G.mk (nat_lit 1) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1)) (@BoundCore.R_of_eq true (nat_lit 3) (@BoundCore.v (@s) cert71) (@BoundCore.v_lit (@s)
        (nat_lit 3))) (@BoundCore.R_mul (@s) true (@Scale.N (@s)) cert69 cert78 cert79 (@BoundCore.R_of_eq true (@Scale.N
        (@s)) cert80 cert82) (@BoundCore.R_of_eq true cert69 (@BoundCore.v (@s) cert79) (@BoundCore.v_B (@s) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
        (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 230))) (@BoundCore.v (@s) cert42)
        (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
        (@_root_.Nat.le_trans cert34 cert113 cert36 (@_root_.Nat.le_of_lt cert34 cert113 (@BoundCore.lt_of_dom (@s)
        cert33 cert112 (@_root_.Eq.refl (@_root_.Bool) true))) (@BoundCore.R_mul (@s) false (@Scale.N (@s)) cert123
        cert78 cert124 (@BoundCore.R_of_eq false (@Scale.N (@s)) cert80 cert82) (@BoundCore.R_of_eq false cert123
        (@BoundCore.v (@s) cert124) (@BoundCore.v_B (@s) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

theorem public_fast : A.publicCodec.Fast (width s) (s.B (10^210)) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono (by exact (
      let +zeta cert22 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 3) (nat_lit 1));
      let +zeta cert23 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert22 (nat_lit 1));
      let +zeta cert24 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@Recut.fuel (@s)) cert23);
      let +zeta cert25 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 3) cert24);
      let +zeta cert35 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 7));
      let +zeta cert36 := (@BoundCore.v (@s) cert35);
      let +zeta cert53 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 210)));
      let +zeta cert59 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
      let +zeta cert66 := (@BoundCore.R_of_eq true (nat_lit 3) (@BoundCore.v (@s) cert59) (@BoundCore.v_lit (@s) (nat_lit
        3)));
      let +zeta cert67 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert73 := (@BoundCore.v (@s) cert67);
      let +zeta cert79 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4));
      let +zeta cert80 := (@BoundCore.v (@s) cert79);
      let +zeta cert81 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert84 := (@BoundCore.R_of_eq true (nat_lit 1) (@BoundCore.v (@s) cert81) (@BoundCore.v_lit (@s) (nat_lit
        1)));
      let +zeta cert91 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert97 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5));
      let +zeta cert98 := (@BoundCore.v (@s) cert97);
      let +zeta cert106 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert107 := (@BoundCore.v (@s) cert106);
      (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert25 (nat_lit 5)) cert36
        cert53 (@BoundCore.R_add (@s) true cert25 (nat_lit 5) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (@BoundCore.R_mul (@s) true (nat_lit 3) cert24 cert59
        (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2)) cert66 (@BoundCore.R_add (@s) true (@Recut.fuel (@s)) cert23 cert67 (nat_lit 1) (nat_lit
        1) (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200))) cert73 (@BoundCore.v_B (@s)
        (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
        (@BoundCore.R_trans true cert23 cert80 cert73 (@BoundCore.R_add (@s) true cert22 (nat_lit 1) cert59 (nat_lit 3)
        (nat_lit 1) (@BoundCore.R_mul (@s) true (nat_lit 3) (nat_lit 1) cert59 cert81 cert66 cert84) cert84)
        (@_root_.Nat.le_of_lt cert80 cert73 (@BoundCore.lt_of_dom (@s) cert79 cert67 cert91))))) (@BoundCore.R_trans true
        (nat_lit 5) cert98 cert73 (@BoundCore.R_of_eq true (nat_lit 5) cert98 (@BoundCore.v_lit (@s) (nat_lit 5)))
        (@_root_.Nat.le_of_lt cert98 cert73 (@BoundCore.lt_of_dom (@s) cert97 cert67 cert91)))) (@_root_.Nat.le_trans
        cert36 cert107 cert53 (@_root_.Nat.le_of_lt cert36 cert107 (@BoundCore.lt_of_dom (@s) cert35 cert106 cert91))
        (@BoundCore.R_of_eq false cert53 cert107 (@BoundCore.v_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

theorem packet_fast : A.packetCodec.Fast (width s) (s.B (10^225)) :=
  (A.public_fast.prod (Codec.fast_signed _)).mono (by exact (
      let +zeta cert26 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 210)));
      let +zeta cert35 := (@Recut.amountFuel (@s));
      let +zeta cert36 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 7) cert35);
      let +zeta cert40 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert36 (nat_lit 37));
      let +zeta cert41 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert26 cert40);
      let +zeta cert50 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 10));
      let +zeta cert51 := (@BoundCore.v (@s) cert50);
      let +zeta cert56 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 225)));
      let +zeta cert61 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert65 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert66 := (@BoundCore.v (@s) cert65);
      let +zeta cert67 := (@BoundCore.v (@s) cert61);
      let +zeta cert76 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert82 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7));
      let +zeta cert95 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37));
      let +zeta cert96 := (@BoundCore.v (@s) cert95);
      let +zeta cert104 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert105 := (@BoundCore.v (@s) cert104);
      let +zeta cert113 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert114 := (@BoundCore.v (@s) cert113);
      (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert41 (nat_lit 1)) cert51
        cert56 (@BoundCore.R_add (@s) true cert41 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 9)) (nat_lit 9) (nat_lit 1) (@BoundCore.R_add (@s) true cert26 cert40 cert61 (nat_lit 1)
        (nat_lit 8) (@BoundCore.R_trans true cert26 cert66 cert67 (@BoundCore.R_of_eq true cert26 cert66 (@BoundCore.v_B
        (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
        (@_root_.Nat.le_of_lt cert66 cert67 (@BoundCore.lt_of_dom (@s) cert65 cert61 cert76))) (@BoundCore.R_add (@s)
        true cert36 (nat_lit 37) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 7)) (nat_lit 7) (nat_lit 1) (@BoundCore.R_mul (@s) true (nat_lit 7) cert35 cert82 cert61
        (@BoundCore.R_of_eq true (nat_lit 7) (@BoundCore.v (@s) cert82) (@BoundCore.v_lit (@s) (nat_lit 7)))
        (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 220))) cert67 (@BoundCore.v_B (@s)
        (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
        (@BoundCore.R_trans true (nat_lit 37) cert96 cert67 (@BoundCore.R_of_eq true (nat_lit 37) cert96
        (@BoundCore.v_lit (@s) (nat_lit 37))) (@_root_.Nat.le_of_lt cert96 cert67 (@BoundCore.lt_of_dom (@s) cert95
        cert61 cert76))))) (@BoundCore.R_trans true (nat_lit 1) cert105 cert67 (@BoundCore.R_of_eq true (nat_lit 1)
        cert105 (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert105 cert67 (@BoundCore.lt_of_dom (@s)
        cert104 cert61 cert76)))) (@_root_.Nat.le_trans cert51 cert114 cert56 (@_root_.Nat.le_of_lt cert51 cert114
        (@BoundCore.lt_of_dom (@s) cert50 cert113 cert76)) (@BoundCore.R_of_eq false cert56 cert114 (@BoundCore.v_B (@s)
        (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

theorem pair_fast : (A.data.key.prod A.packetCodec).Fast (width s) (tape s) :=
  (A.data.key_fast.prod A.packet_fast).mono (by exact (
      let +zeta cert28 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 225)));
      let +zeta cert29 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@Recut.fuel (@s)) cert28);
      let +zeta cert39 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3));
      let +zeta cert40 := (@BoundCore.v (@s) cert39);
      let +zeta cert47 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert50 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert51 := (@BoundCore.v (@s) cert50);
      let +zeta cert52 := (@BoundCore.v (@s) cert47);
      let +zeta cert66 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert73 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert74 := (@BoundCore.v (@s) cert73);
      let +zeta cert83 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert84 := (@BoundCore.v (@s) cert83);
      (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert29 (nat_lit 1)) cert40
        (@Recut.tape (@s)) (@BoundCore.R_add (@s) true cert29 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true (@Recut.fuel (@s)) cert28 cert47
        (nat_lit 1) (nat_lit 1) (@BoundCore.R_trans true (@Recut.fuel (@s)) cert51 cert52 (@BoundCore.R_of_eq true
        (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
        (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200))) cert51 (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
        (@_root_.Nat.le_of_lt cert51 cert52 (@BoundCore.lt_of_dom (@s) cert50 cert47 cert66))) (@BoundCore.R_of_eq true
        cert28 cert52 (@BoundCore.v_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
        (@BoundCore.R_trans true (nat_lit 1) cert74 cert52 (@BoundCore.R_of_eq true (nat_lit 1) cert74 (@BoundCore.v_lit
        (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert74 cert52 (@BoundCore.lt_of_dom (@s) cert73 cert47 cert66))))
        (@_root_.Nat.le_trans cert40 cert84 (@Recut.tape (@s)) (@_root_.Nat.le_of_lt cert40 cert84 (@BoundCore.lt_of_dom
        (@s) cert39 cert83 cert66)) (@BoundCore.R_of_eq false (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ
        ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 230))) cert84
        (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

/-- Serialize the key again for each packet, padding with zeros. -/
def word (k : A.Key) (p : A.Packet) : Fin (tape s) → Bool :=
  let c := A.data.key.prod A.packetCodec
  c.patch (c.intoFin A.pair_fast.len_le) (k, p)

theorem word_easy {σ : Type} {w r : ℕ} {S : Signals σ} {k : σ → A.Key} {p : σ → A.Packet}
    (hk : A.data.key.Easy w S r k) (hp : A.packetCodec.Easy w S r p) (i : Fin (tape s)) :
    Bit w S r (fun x => A.word (k x) (p x) i) :=
  (hk.prod hp).patch _ i

def bits (j : A.Job) (t : Terminals j.index) : Bool :=
  let sb := (terminal _).symm t
  A.word j.key (j.packets sb.1) sb.2

theorem bits_terminal (j : A.Job) (i : Slots j.index) (b : Fin (tape s)) :
    A.bits j (terminal j.index (i, b)) = A.word j.key (j.packets i) b := by
  simp [bits]

theorem bits_inj (n : Index s) {k k' : A.Key} {f f' : Slots n → A.Packet}
    (e : A.bits ⟨k, n, f⟩ = A.bits ⟨k', n, f'⟩) : k = k' ∧ f = f' := by
  have read (i : Slots n) : (k, f i) = (k', f' i) :=
    Codec.patch_injective ((A.data.key.prod A.packetCodec).intoFin A.pair_fast.len_le)
      (funext fun b => by simpa [bits, word] using congrFun e (terminal n (i, b)))
  exact ⟨congrArg Prod.fst (read 0), funext fun i => congrArg Prod.snd (read i)⟩

private theorem card_le {C : Type} {c : Codec C} {w k : ℕ} (h : c.Fast w k) :
    Nat.card C ≤ 2 ^ k := by
  have := Nat.card_le_card_of_injective _ c.encNat.injective
  rw [Nat.card_fin] at this
  exact this.trans (Nat.pow_le_pow_right (by decide) h.len_le)

/-- The compression error allows paying for all profiles. -/
theorem profile_card (x : s.Input) :
    Nat.card {p // A.Allowed x p} ≤ 2 ^ volume s := by
  refine (Capsule.profile_bound _ (quota s)
    (fun _ h => h.distinct) (fun _ h => h.volume)).trans ?_
  exact (
      let +zeta cert26 := (@Recut.Starter.toSoup (@s) (@A));
      let +zeta cert27 := (@Soup.Key (@s) cert26);
      let +zeta cert28 := (@_root_.Nat.card cert27);
      let +zeta cert30 := (@Recut.packetLimit (@s));
      let +zeta cert32 := (@Recut.Starter.Packet (@s) (@A));
      let +zeta cert33 := (@_root_.Nat.card cert32);
      let +zeta cert34 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert30 cert33);
      let +zeta cert35 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert28 cert34);
      let +zeta cert41 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert35 (nat_lit 1));
      let +zeta cert52 := (@BoundCore.G.mk (nat_lit 1) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 12));
      let +zeta cert53 := (@BoundCore.v (@s) cert52);
      let +zeta cert54 := (@_root_.Nat.pow (nat_lit 2) cert53);
      let +zeta cert58 := (@Recut.volume (@s));
      let +zeta cert59 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
        (@_root_.Nat.instMonoid)))) (nat_lit 2) cert58);
      let +zeta cert64 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 4));
      let +zeta cert70 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3));
      let +zeta cert71 := (@BoundCore.v (@s) cert70);
      let +zeta cert72 := (@_root_.Nat.add cert71 (nat_lit 1));
      let +zeta cert74 := (@BoundCore.v (@s) cert64);
      let +zeta cert78 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert80 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert81 := (@BoundCore.v (@s) cert80);
      let +zeta cert82 := (@_root_.Nat.pow (nat_lit 2) cert81);
      let +zeta cert83 := (@BoundCore.v (@s) cert78);
      let +zeta cert84 := (@_root_.Nat.pow (nat_lit 2) cert83);
      let +zeta cert93 := (@Recut.Starter.data (@s) (@A));
      let +zeta cert98 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert102 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert103 := (@BoundCore.L_lit_hi (@s) (nat_lit 2) (nat_lit 1) cert102);
      let +zeta cert127 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
      let +zeta cert128 := (@BoundCore.v (@s) cert127);
      let +zeta cert129 := (@_root_.Nat.pow (nat_lit 2) cert128);
      let +zeta cert146 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 225)));
      let +zeta cert159 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
      let +zeta cert160 := (@BoundCore.v (@s) cert159);
      let +zeta cert161 := (@_root_.Nat.pow (nat_lit 2) cert160);
      let +zeta cert162 := (@_root_.Nat.pow (nat_lit 2) cert71);
      let +zeta cert173 := (@BoundCore.v (@s) cert98);
      let +zeta cert195 := (@Scale.B (@s) (@_root_.HSub.hSub ℕ ℕ ℕ (@_root_.instHSub ℕ (@_root_.instSubNat)) (@peak)
        (@gap)));
      let +zeta cert197 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
      let +zeta cert202 := (@BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert203 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert204 := (@BoundCore.v (@s) cert202);
      let +zeta cert206 := (@BoundCore.v_N (@s));
      let +zeta cert215 := (@BoundCore.G.mk (nat_lit 1) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert216 := (@BoundCore.v (@s) cert215);
      let +zeta cert217 := (@_root_.Nat.pow (nat_lit 2) cert216);
      let +zeta cert225 := (@Scale.B (@s) (@Recut.recutIndex));
      let +zeta cert226 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      (@_root_.Nat.le_trans (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
        (@_root_.Nat.instMonoid)))) cert41 (@Recut.quota (@s))) cert54 cert59 (@BoundCore.L_pow (@s) true cert41
        (@Recut.quota (@s)) cert64 (@BoundCore.G.mk (nat_lit 1) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3)) (@BoundCore.R_trans true cert41 (@_root_.Nat.pow (nat_lit 2) cert72) (@_root_.Nat.pow
        (nat_lit 2) cert74) (@BoundCore.L_add cert35 (nat_lit 1) cert71 (@BoundCore.L_mul (@s) true cert28 cert34 cert78
        (nat_lit 1) (nat_lit 2) (@BoundCore.R_trans true cert28 cert82 cert84 (@BoundCore.R_trans true cert28
        (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
        (@_root_.Nat.instMonoid)))) (nat_lit 2) (@Recut.fuel (@s))) cert82 (@Recut.Starter.card_le cert27
        (@Soup.FastData.key (@s) cert26 (@Recut.width (@s)) (@Recut.fuel (@s)) cert93) (@Recut.width (@s)) (@Recut.fuel
        (@s)) (@Soup.FastData.key_fast (@s) cert26 (@Recut.width (@s)) (@Recut.fuel (@s)) cert93)) (@BoundCore.L_pow (@s)
        true (nat_lit 2) (@Recut.fuel (@s)) cert98 cert80 cert103 (@BoundCore.R_of_eq true (@Scale.B (@s)
        (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
        (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200))) cert81 (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))
        (@_root_.Nat.le_of_lt cert82 cert84 (@BoundCore.two_lt cert81 cert83 (@BoundCore.lt_of_dom (@s) cert80 cert78
        cert102)))) (@BoundCore.L_mul (@s) true cert30 cert33 cert78 (nat_lit 1) (nat_lit 1) (@BoundCore.R_trans true
        cert30 cert129 cert84 (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ
        (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 960))) cert129
        (@BoundCore.L_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
        (@_root_.Nat.le_of_lt cert129 cert84 (@BoundCore.two_lt cert128 cert83 (@BoundCore.lt_of_dom (@s) cert127 cert78
        cert102)))) (@BoundCore.R_trans true cert33 (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 2) cert146) cert84 (@Recut.Starter.card_le cert32
        (@Recut.Starter.packetCodec (@s) (@A)) (@Recut.width (@s)) cert146 (@Recut.Starter.packet_fast (@s) (@A)))
        (@BoundCore.L_pow (@s) true (nat_lit 2) cert146 cert98 cert78 cert103 (@BoundCore.R_of_eq true cert146 cert83
        (@BoundCore.v_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
        (@BoundCore.R_trans true (nat_lit 1) cert161 cert162 (@BoundCore.L_lit_hi (@s) (nat_lit 1) (nat_lit 0) cert102)
        (@_root_.Nat.le_of_lt cert161 cert162 (@BoundCore.two_lt cert160 cert71 (@BoundCore.lt_of_dom (@s) cert159 cert70
        cert102))))) (@BoundCore.R_two true cert72 cert74 (@BoundCore.R_add (@s) true cert71 (nat_lit 1) cert70 (nat_lit
        3) (nat_lit 1) (@_root_.Nat.le_refl cert71) (@BoundCore.R_trans true (nat_lit 1) cert173 cert83
        (@BoundCore.R_of_eq true (nat_lit 1) cert173 (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert173
        cert83 (@BoundCore.lt_of_dom (@s) cert98 cert78 cert102)))))) (@BoundCore.R_mul (@s) true (nat_lit 3)
        (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (@Scale.N (@s)) cert195) cert197
        (@BoundCore.G.mk (nat_lit 1) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1)) (@BoundCore.R_of_eq true (nat_lit 3) (@BoundCore.v (@s) cert197) (@BoundCore.v_lit (@s)
        (nat_lit 3))) (@BoundCore.R_mul (@s) true (@Scale.N (@s)) cert195 cert202 cert203 (@BoundCore.R_of_eq true
        (@Scale.N (@s)) cert204 cert206) (@BoundCore.R_of_eq true cert195 (@BoundCore.v (@s) cert203) (@BoundCore.v_B
        (@s) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
        (@_root_.Nat.le_trans cert54 cert217 cert59 (@_root_.Nat.le_of_lt cert54 cert217 (@BoundCore.two_lt cert53
        cert216 (@BoundCore.lt_of_dom (@s) cert52 cert215 cert102))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert58
        cert98 cert215 (@BoundCore.L_lit_lo (@s) (nat_lit 2) (nat_lit 1) cert102) (@BoundCore.R_mul (@s) false (@Scale.N
        (@s)) cert225 cert202 cert226 (@BoundCore.R_of_eq false (@Scale.N (@s)) cert204 cert206) (@BoundCore.R_of_eq
        false cert225 (@BoundCore.v (@s) cert226) (@BoundCore.v_B (@s) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))))

end Starter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
