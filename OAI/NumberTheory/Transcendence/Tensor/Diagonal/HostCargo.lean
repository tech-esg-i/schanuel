module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostNetwork
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic
public import Mathlib.Data.Prod.Lex
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

-- MathDB adaptation. Explicit proofs below replace the upstream tactic calls.
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
/-!
# Distributed cargo check

Each site fields a block of letters: signed amounts addressed to named
addresses. A global condition ("fit") asks, for each address, that the
total addressed to it is at most its threshold (0 or 1).

Certificate: traces. Sort all letters by address. For each segment of
equal-address letters, take the running sum (the certificate includes
these accumulator values). Shift a copy of this array by one to enable
local checking of

* correspondence with the sorted array;
* accumulator recurrence, including resets;
* bound at each segment end.

We prove this works with unique witnesses, a small enough certificate,
and a cheap local predicate. Later this will check global additive conditions
in the signed count computed by our host.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec
variable (s : Scale)

/-- Bit length for amounts and labels. -/
def span := s.B (10^610)

/-- Log letters per site. -/
def ch := (peak-gap/20) * s.T

theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm

abbrev Label := Fin (span s) → Bool
abbrev labelCodec : Codec (Label s) := word _

/-- Address used to model a soup coordinate; includes threshold. -/
abbrev Box := Bool × Label s
abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)

/-- Address space; besides boxes, three specials (cardinality
and two directions of exponent) and a space for permission requests. -/
abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)
abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum ((fin 3).sum s.pidCodec)

abbrev Amt := Signed (span s)
abbrev amtCodec : Codec (Amt s) := signed _

structure Letter where
  addr : Addr s
  amt : Amt s

def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev letterCodec := ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)

variable {s}

def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false

def limit (d : Addr s) : ℤ := (threshold d).toNat

theorem limit_nonneg (d : Addr s) : 0 ≤ limit d := Int.natCast_nonneg _

theorem limit_small (d : Addr s) : (limit d).natAbs ≤ 1 := by
  unfold limit
  cases threshold d <;> decide

def charge (l : Letter s) (d : Addr s) : ℤ :=
  postAt l.addr l.amt.val d

theorem charge_self (l : Letter s) : charge l l.addr = l.amt.val := by simp [charge, postAt_apply]
theorem charge_eq_zero (l : Letter s) {d} (h : d ≠ l.addr) : charge l d = 0 := ite_eq_right h

/-- Our global condition on a collection of letter blocks. -/
def Fits (x : s.pid → Block (ch s) (Letter s)) : Prop :=
  ∀ d, ∑ p, ∑ i, charge (x p i) d ≤ limit d

namespace Letter

def rank (l : Letter s) :=
  toLex ((addrCodec s).encNat l.addr, (amtCodec s).encNat l.amt)

instance : LinearOrder (Letter s) :=
  LinearOrder.lift' rank (fun _ _ h =>
    let h1 := Prod.mk.inj (toLex.injective h)
    (letterEquiv s).injective <| Prod.ext
      ((addrCodec s).encNat.injective h1.1)
      ((amtCodec s).encNat.injective h1.2))

private theorem key_mono {l m : Letter s} (h : l ≤ m) :
    (addrCodec s).encNat l.addr ≤ (addrCodec s).encNat m.addr :=
  Prod.Lex.monotone_fst l.rank m.rank h

theorem addr_middle {l m n : Letter s} (hl : l ≤ m) (hn : m ≤ n) (e : l.addr = n.addr) :
    l.addr = m.addr :=
  (addrCodec s).encNat.injective (le_antisymm (key_mono hl) (by rw [e]; exact key_mono hn))

end Letter

instance (s : Scale) : Finite (Letter s) := (letterCodec s).finite_dom


@[to_additive]
theorem prod_flatten {α M : Type} [CommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∏ i, f (flatten s h x i) = ∏ p, ∏ i, f (x p i) := by
  rw [← (slot s h).prod_comp, Fintype.prod_prod_type]
  simp only [flatten_slot]

namespace Cargo

abbrev b (s : Scale) := s.L + ch s
def accBits (s : Scale) := b s + span s
abbrev Acc (s : Scale) := Signed (accBits s)
abbrev accCodec (s : Scale) : Codec (Acc s) := signed _

abbrev Bundle (s : Scale) := Letter s × Acc s
abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)

/-- New segment? -/
def Cut (i : Pos (b s)) (l m : Letter s) : Prop :=
  i.val = 0 ∨ l.addr ≠ m.addr

open Classical

/-- The accumulator recurrence plus the test at segment end. -/
def Step (i : Pos (b s)) (curr before : Bundle s) : Prop :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)

section Running
variable (a : Block (b s) (Letter s))

/-- Correct accumulator value on a sorted array. -/
def running (i : Pos (b s)) : Acc s :=
  ⟨∑ j, if j ≤ i then charge (a j) (a i).addr else 0, by
    apply (Int.natAbs_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 2 ^ span s) _).trans
    · simp [Pos, accBits, pow_add]
    · intro j _
      rw [charge, postAt_apply]
      split_ifs
      · exact (a j).amt.property
      all_goals exact Nat.zero_le _⟩

private theorem reset_left (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : j < i) :
    (a i).addr ≠ (a j).addr := by
  change j.val < i.val at hj
  have hi : i.val ≠ 0 := by omega
  have hp : (prev i).val = i.val - 1 := ite_eq_right hi
  intro e
  exact hc.resolve_left hi <| e.trans <| Letter.addr_middle (ha (show j.val ≤ (prev i).val by omega))
    (ha (show (prev i).val ≤ i.val by omega)) e.symm

private theorem recurrence (ha : Monotone a) (i) :
    (running a i).val = (a i).amt.val +
      (if Cut i (a i) (a (prev i)) then 0 else (running a (prev i)).val) := by
  calc
    _ = (a i).amt.val + ∑ j, if j < i then charge (a j) (a i).addr else 0 := by
      dsimp only [running]
      have h := Fintype.sum_ite_eq' i (fun _ => (a i).amt.val)
      rw [← h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with e|rfl|e
      · simp [e, e.le, e.ne]
      · simp [charge_self]
      · simp [not_lt_of_ge e.le, not_le_of_gt e, e.ne']
    _ = _ := by
      congr 1
      split
      next hc =>
        refine Finset.sum_eq_zero fun j _ => ?_
        split
        next hj => exact charge_eq_zero _ (reset_left a ha hc hj)
        next => rfl
      next hn =>
        unfold Cut at hn
        push Not at hn
        have hp : (prev i).val = i.val - 1 := ite_eq_right hn.1
        dsimp only [running]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : j < i ↔ j ≤ prev i := show j.val < i.val ↔ j.val ≤ (prev i).val by omega
        simp only [he, hn.2]

private theorem reset_right (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : prev i < j) :
    (a (prev i)).addr ≠ (a j).addr := by
  change (prev i).val < j.val at hj
  by_cases hi : i.val = 0
  · have hp : (prev i).val = 2^(b s) - 1 := ite_eq_left hi
    omega
  have hp : (prev i).val = i.val - 1 := ite_eq_right hi
  intro e
  exact hc.resolve_left hi <| (Letter.addr_middle (ha (show (prev i).val ≤ i.val by omega))
    (ha (show i.val ≤ j.val by omega)) e).symm

private theorem total_at_cut (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) :
    (running a (prev i)).val = ∑ j, charge (a j) (a (prev i)).addr := by
  dsimp only [running]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact (charge_eq_zero _ (reset_right a ha hc (not_le.mp ‹_›))).symm

private theorem exists_cut {d} (hd : ∃ j, d = (a j).addr) :
    ∃ i, Cut i (a i) (a (prev i)) ∧ d = (a (prev i)).addr := by
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j => d = (a j).addr).exists_max_image Fin.val
    (by simpa [Finset.Nonempty])
  have e := (Finset.mem_filter.mp hj).2
  by_cases hl : j.val + 1 < 2^(b s)
  · let i := (⟨_, hl⟩ : Pos (b s))
    have hp : prev i = j := Fin.ext (by simp [prev, i])
    refine ⟨i, ?_⟩
    rw [hp]
    exact ⟨Or.inr fun h => (Nat.not_succ_le_self j.val)
      (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans h.symm⟩)), e⟩
  · have hp : prev (0 : Pos (b s)) = j := Fin.ext (by simp [prev]; omega)
    exact ⟨0, Or.inl rfl, by rwa [hp]⟩

theorem steps_iff (ha : Monotone a) (z : Block (b s) (Acc s)) :
    (∀ i, Step i (a i, z i) (a (prev i), z (prev i))) ↔
      z = running a ∧ ∀ d, ∑ i, charge (a i) d ≤ limit d := by
  constructor
  · intro h
    have e : z = running a := by
      funext i
      induction i using (wellFounded_lt (α := Pos (b s))).induction with
      | _ i ih =>
        apply Subtype.ext
        refine (h i).1.trans ?_
        rw [recurrence _ ha]
        dsimp only
        split
        · rfl
        next hn =>
          have hi : i.val ≠ 0 := fun he => hn (Or.inl he)
          have hp : (prev i).val = i.val - 1 := ite_eq_right hi
          rw [ih (prev i) (show (prev i).val < i.val by omega)]
    refine ⟨e, ?_⟩
    subst z
    intro d
    by_cases hd : ∃ j, d = (a j).addr
    · obtain ⟨i, hc, rfl⟩ := exists_cut a hd
      rw [← total_at_cut a ha hc]
      exact (h i).2 hc
    · rw [Finset.sum_eq_zero (fun j _ => charge_eq_zero _ (fun he => hd ⟨j, he⟩))]
      exact limit_nonneg _
  · rintro ⟨rfl, h⟩ i
    exact ⟨recurrence a ha i, fun hc => (total_at_cut a ha hc).le.trans (h _)⟩

end Running

/-! ## Certificate -/

abbrev sortNet (s : Scale) := sorter (s.L + ch s) (Letter s)
abbrev shiftNet (s : Scale) := shift (s.L + ch s) (Bundle s)

abbrev CargoBlock (s : Scale) := Block (ch s) (Letter s)
abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)

abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace

abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod <|
    (blockCodec _ (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s))

def bundle (t : (sortNet s).Trace) (z : AccBlock s) : Block (ch s) (Bundle s) :=
  fun i => ((sortNet s).last t i, z i)

def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s) : Prop :=
  let y := bundle (v none).1 (v none).2.1
  (sortNet s).Check p x (fun d => (v d).1) ∧
  (shiftNet s).Check p y (fun d => (v d).2.2) ∧
  ∀ i, Step (slot s _ (p, i)) (y i) ((shiftNet s).last (v none).2.2 i)

section
variable (x : s.pid → CargoBlock s)

def sorted := (sortNet s).output (flatten s _ x)

def totals := (flatten s _).symm (running (sorted x))

def message (z : s.pid → AccBlock s) (p : s.pid) :=
  bundle ((sortNet s).trace x p) (z p)

def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p, (shiftNet s).trace (message x (totals x)) p)

theorem fits_sorted :
    (∀ d, ∑ i, charge (sorted x i) d ≤ limit d) ↔ Fits x := by
  have e d : ∑ i, charge (sorted x i) d = ∑ p, ∑ i, charge (x p i) d :=
    (sorter_sum _ (charge · d)).trans (sum_flatten x (charge · d))
  simp only [e, Fits]

theorem flatten_message (z) (i) :
    flatten s _ (message x z) i = (sorted x i, flatten s _ z i) := by
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective i
  rw [flatten_slot, flatten_slot]
  rfl

theorem pass_iff (z : s.pid → AccBlock s) :
    (∀ p i, Step (slot s _ (p, i)) (message x z p i)
      ((shiftNet s).last ((shiftNet s).trace (message x z) p) i)) ↔
      z = totals x ∧ Fits x := by
  rw [totals, ← (flatten s _).injective.eq_iff, Equiv.apply_symm_apply, ← fits_sorted,
    ← steps_iff (sorted x) (sorter_monotone _)]
  conv => rhs; rw [← (slot s (ch s)).forall_congr_right, Prod.forall]
  refine forall_congr' fun p => forall_congr' fun i => ?_
  rw [Net.last_trace, shift_output, flatten_message, flatten_slot]
  rfl

theorem check_iff (v : s.pid → Cert s) :
    (∀ p, Check p (x p) (star v p)) ↔ v = cert x ∧ Fits x := by
  constructor
  · intro h
    have ht := ((sortNet s).check_iff x (fun p => (v p).1)).mp (fun p => (h p).1)
    let z p := (v p).2.1
    have ey p : bundle (star v p none).1 (star v p none).2.1 = message x z p :=
      congrArg (bundle · (z p)) (congrFun ht p)
    have hu := ((shiftNet s).check_iff (message x z) (fun p => (v p).2.2)).mp
      (fun p => ey p ▸ (h p).2.1)
    obtain ⟨ez, hf⟩ := (pass_iff x z).mp fun p i => by
      rw [← hu, ← ey]
      exact (h p).2.2 i
    rw [ez] at hu
    exact ⟨funext fun p => Prod.ext (congrFun ht p)
      (Prod.ext (congrFun ez p) (congrFun hu p)), hf⟩
  · rintro ⟨rfl, hf⟩ p
    exact ⟨(sortNet s).trace_check x p, (shiftNet s).trace_check (message x (totals x)) p,
      (pass_iff x _).mpr ⟨rfl, hf⟩ p⟩

end
end Cargo

/-! ## Complexity -/

theorem fast_word_fin (w n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (Fin n) (w := w)

section

variable (s) (w : ℕ)

theorem fast_label : (labelCodec s).Fast w (span s) :=
  fast_word_fin ..

theorem fast_box : (boxCodec s).Fast w (s.B (10^611)) :=
  (fast_bool.prod (fast_label s w)).mono (by exact (
      let +zeta cert15 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) (@Host.span
        (@s)));
      let +zeta cert22 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3));
      let +zeta cert23 := (@BoundCore.v (@s) cert22);
      let +zeta cert40 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 611)));
      let +zeta cert45 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert47 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert48 := (@BoundCore.v (@s) cert47);
      let +zeta cert49 := (@BoundCore.v (@s) cert45);
      let +zeta cert58 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert61 := (@BoundCore.R_trans true (nat_lit 1) cert48 cert49 (@BoundCore.R_of_eq true (nat_lit 1) cert48
        (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert48 cert49 (@BoundCore.lt_of_dom (@s) cert47 cert45
        cert58)));
      let +zeta cert73 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert74 := (@BoundCore.v (@s) cert73);
      (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert15 (nat_lit 1)) cert23
        cert40 (@BoundCore.R_add (@s) true cert15 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true (nat_lit 1) (@Host.span (@s)) cert45
        (nat_lit 1) (nat_lit 1) cert61 (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow
        ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 610)))
        cert49 (@BoundCore.v_B (@s) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
        cert61) (@_root_.Nat.le_trans cert23 cert74 cert40 (@_root_.Nat.le_of_lt cert23 cert74 (@BoundCore.lt_of_dom (@s)
        cert22 cert73 cert58)) (@BoundCore.R_of_eq false cert40 cert74 (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

theorem fast_addr : (addrCodec s).Fast w (s.B (10^612)) :=
  ((fast_box s w).sum ((fast_fin 3).sum (fast_word_fin w s.L))).mono (by
    rw [show Nat.clog 2 3 = 2 by decide]
    exact (
        let +zeta cert33 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 611)));
        let +zeta cert37 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 2) (nat_lit 3));
        let +zeta cert38 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert37 (nat_lit 3));
        let +zeta cert41 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert38 (@Scale.L (@s)));
        let +zeta cert42 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 3) cert41);
        let +zeta cert46 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert42 (nat_lit 5));
        let +zeta cert47 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert33 cert46);
        let +zeta cert48 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 3) cert47);
        let +zeta cert55 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 7));
        let +zeta cert56 := (@BoundCore.v (@s) cert55);
        let +zeta cert61 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 612)));
        let +zeta cert68 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
        let +zeta cert74 := (@BoundCore.R_of_eq true (nat_lit 3) (@BoundCore.v (@s) cert68) (@BoundCore.v_lit (@s) (nat_lit
          3)));
        let +zeta cert75 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert76 := (@BoundCore.v (@s) cert75);
        let +zeta cert82 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 7));
        let +zeta cert83 := (@BoundCore.v (@s) cert82);
        let +zeta cert86 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert88 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 15));
        let +zeta cert89 := (@BoundCore.v (@s) cert88);
        let +zeta cert90 := (@BoundCore.v (@s) cert86);
        let +zeta cert91 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5));
        let +zeta cert92 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
        let +zeta cert102 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert113 := (@BoundCore.v (@s) cert91);
        let +zeta cert115 := (@BoundCore.R_of_eq true (nat_lit 5) cert113 (@BoundCore.v_lit (@s) (nat_lit 5)));
        let +zeta cert130 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert131 := (@BoundCore.v (@s) cert130);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert48 (nat_lit 5)) cert56
          cert61 (@BoundCore.R_add (@s) true cert48 (nat_lit 5) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (@BoundCore.R_mul (@s) true (nat_lit 3) cert47 cert68
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 2)) cert74 (@BoundCore.R_add (@s) true cert33 cert46 cert75 (nat_lit 1) (nat_lit 1)
          (@BoundCore.R_of_eq true cert33 cert76 (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
          (@BoundCore.R_trans true cert46 cert83 cert76 (@BoundCore.R_add (@s) true cert42 (nat_lit 5) (@BoundCore.G.mk
          (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (@BoundCore.R_mul (@s) true
          (nat_lit 3) cert41 cert68 (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) cert74
          (@BoundCore.R_add (@s) true cert38 (@Scale.L (@s)) cert86 (nat_lit 1) (nat_lit 1) (@BoundCore.R_trans true cert38
          cert89 cert90 (@BoundCore.R_mul (@s) true cert37 (nat_lit 3) cert91 cert68 (@BoundCore.R_add (@s) true (nat_lit
          2) (nat_lit 3) cert92 (nat_lit 2) (nat_lit 3) (@BoundCore.R_of_eq true (nat_lit 2) (@BoundCore.v (@s) cert92)
          (@BoundCore.v_lit (@s) (nat_lit 2))) cert74) cert74) (@_root_.Nat.le_of_lt cert89 cert90 (@BoundCore.lt_of_dom
          (@s) cert88 cert86 cert102))) (@BoundCore.R_of_eq true (@Scale.B (@s) (nat_lit 1000000)) cert90 (@BoundCore.v_B
          (@s) (nat_lit 1000000))))) (@BoundCore.R_trans true (nat_lit 5) cert113 cert90 cert115 (@_root_.Nat.le_of_lt
          cert113 cert90 (@BoundCore.lt_of_dom (@s) cert91 cert86 cert102)))) (@_root_.Nat.le_of_lt cert83 cert76
          (@BoundCore.lt_of_dom (@s) cert82 cert75 cert102))))) (@BoundCore.R_trans true (nat_lit 5) cert113 cert76 cert115
          (@_root_.Nat.le_of_lt cert113 cert76 (@BoundCore.lt_of_dom (@s) cert91 cert75 cert102)))) (@_root_.Nat.le_trans
          cert56 cert131 cert61 (@_root_.Nat.le_of_lt cert56 cert131 (@BoundCore.lt_of_dom (@s) cert55 cert130 cert102))
          (@BoundCore.R_of_eq false cert61 cert131 (@BoundCore.v_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

theorem fast_amt : (amtCodec s).Fast w (s.B (10^612)) :=
  (fast_signed (span s)).mono (by exact (
      let +zeta cert19 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 7) (@Host.span
        (@s)));
      let +zeta cert29 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 8));
      let +zeta cert30 := (@BoundCore.v (@s) cert29);
      let +zeta cert47 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 612)));
      let +zeta cert53 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7));
      let +zeta cert54 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert65 := (@BoundCore.v (@s) cert54);
      let +zeta cert71 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37));
      let +zeta cert72 := (@BoundCore.v (@s) cert71);
      let +zeta cert79 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert85 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert86 := (@BoundCore.v (@s) cert85);
      (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert19 (nat_lit 37))
        cert30 cert47 (@BoundCore.R_add (@s) true cert19 (nat_lit 37) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 7)) (nat_lit 7) (nat_lit 1) (@BoundCore.R_mul (@s) true (nat_lit 7) (@Host.span (@s)) cert53
        cert54 (@BoundCore.R_of_eq true (nat_lit 7) (@BoundCore.v (@s) cert53) (@BoundCore.v_lit (@s) (nat_lit 7)))
        (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 610))) cert65 (@BoundCore.v_B (@s)
        (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
        (@BoundCore.R_trans true (nat_lit 37) cert72 cert65 (@BoundCore.R_of_eq true (nat_lit 37) cert72
        (@BoundCore.v_lit (@s) (nat_lit 37))) (@_root_.Nat.le_of_lt cert72 cert65 (@BoundCore.lt_of_dom (@s) cert71
        cert54 cert79)))) (@_root_.Nat.le_trans cert30 cert86 cert47 (@_root_.Nat.le_of_lt cert30 cert86
        (@BoundCore.lt_of_dom (@s) cert29 cert85 cert79)) (@BoundCore.R_of_eq false cert47 cert86 (@BoundCore.v_B (@s)
        (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

theorem fast_letter : (letterCodec s).Fast w (s.B (10^613)) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono (by exact (
      let +zeta cert26 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 612)));
      let +zeta cert27 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert26 cert26);
      let +zeta cert37 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3));
      let +zeta cert38 := (@BoundCore.v (@s) cert37);
      let +zeta cert43 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 613)));
      let +zeta cert48 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert50 := (@BoundCore.v (@s) cert48);
      let +zeta cert53 := (@BoundCore.R_of_eq true cert26 cert50 (@BoundCore.v_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
      let +zeta cert56 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert57 := (@BoundCore.v (@s) cert56);
      let +zeta cert65 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert71 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert72 := (@BoundCore.v (@s) cert71);
      (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert27 (nat_lit 1)) cert38
        cert43 (@BoundCore.R_add (@s) true cert27 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true cert26 cert26 cert48 (nat_lit 1)
        (nat_lit 1) cert53 cert53) (@BoundCore.R_trans true (nat_lit 1) cert57 cert50 (@BoundCore.R_of_eq true (nat_lit
        1) cert57 (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert57 cert50 (@BoundCore.lt_of_dom (@s)
        cert56 cert48 cert65)))) (@_root_.Nat.le_trans cert38 cert72 cert43 (@_root_.Nat.le_of_lt cert38 cert72
        (@BoundCore.lt_of_dom (@s) cert37 cert71 cert65)) (@BoundCore.R_of_eq false cert43 cert72 (@BoundCore.v_B (@s)
        (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

namespace Cargo

theorem fast_acc : (accCodec s).Fast w (s.B (10^613)) :=
  (fast_signed (accBits s)).mono (by exact (
      let +zeta cert18 := (@Host.Cargo.accBits (@s));
      let +zeta cert19 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 7) cert18);
      let +zeta cert29 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 15));
      let +zeta cert30 := (@BoundCore.v (@s) cert29);
      let +zeta cert47 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 613)));
      let +zeta cert54 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7));
      let +zeta cert63 := (@Host.Cargo.b (@s));
      let +zeta cert66 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert69 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2));
      let +zeta cert70 := (@BoundCore.v (@s) cert69);
      let +zeta cert71 := (@BoundCore.v (@s) cert66);
      let +zeta cert76 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
      let +zeta cert80 := (@BoundCore.v (@s) cert76);
      let +zeta cert85 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
      let +zeta cert86 := (@BoundCore.v (@s) cert85);
      let +zeta cert101 := (@_root_.HSub.hSub ℕ ℕ ℕ (@_root_.instHSub ℕ (@_root_.instSubNat)) (@peak) (@_root_.HDiv.hDiv
        ℕ ℕ ℕ (@_root_.instHDiv ℕ (@_root_.Nat.instDiv)) (@gap) (nat_lit 20)));
      let +zeta cert104 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
      let +zeta cert105 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1));
      let +zeta cert118 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert135 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37));
      let +zeta cert136 := (@BoundCore.v (@s) cert135);
      let +zeta cert144 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert145 := (@BoundCore.v (@s) cert144);
      (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert19 (nat_lit 37))
        cert30 cert47 (@BoundCore.R_add (@s) true cert19 (nat_lit 37) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 14)) (nat_lit 14) (nat_lit 1) (@BoundCore.R_mul (@s) true (nat_lit 7) cert18 cert54
        (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2)) (@BoundCore.R_of_eq true (nat_lit 7) (@BoundCore.v (@s) cert54) (@BoundCore.v_lit (@s)
        (nat_lit 7))) (@BoundCore.R_add (@s) true cert63 (@Host.span (@s)) cert66 (nat_lit 1) (nat_lit 1)
        (@BoundCore.R_trans true cert63 cert70 cert71 (@BoundCore.R_add (@s) true (@Scale.L (@s)) (@Host.ch (@s)) cert76
        (nat_lit 1) (nat_lit 1) (@BoundCore.R_of_eq true (@Scale.B (@s) (nat_lit 1000000)) cert80 (@BoundCore.v_B (@s)
        (nat_lit 1000000))) (@BoundCore.R_trans true (@Host.ch (@s)) cert86 cert80 (@BoundCore.R_mul (@s) true cert101
        (@Scale.T (@s)) cert104 cert105 (@BoundCore.R_of_eq true cert101 (@BoundCore.v (@s) cert104) (@BoundCore.v_lit
        (@s) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
        (@BoundCore.R_of_eq true (@Scale.T (@s)) (@BoundCore.v (@s) cert105) (@BoundCore.v_T (@s))))
        (@_root_.Nat.le_of_lt cert86 cert80 (@BoundCore.lt_of_dom (@s) cert85 cert76 cert118)))) (@_root_.Nat.le_of_lt
        cert70 cert71 (@BoundCore.lt_of_dom (@s) cert69 cert66 cert118))) (@BoundCore.R_of_eq true (@Scale.B (@s)
        (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
        (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 610))) cert71 (@BoundCore.v_B (@s) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))
        (@BoundCore.R_trans true (nat_lit 37) cert136 cert71 (@BoundCore.R_of_eq true (nat_lit 37) cert136
        (@BoundCore.v_lit (@s) (nat_lit 37))) (@_root_.Nat.le_of_lt cert136 cert71 (@BoundCore.lt_of_dom (@s) cert135
        cert66 cert118)))) (@_root_.Nat.le_trans cert30 cert145 cert47 (@_root_.Nat.le_of_lt cert30 cert145
        (@BoundCore.lt_of_dom (@s) cert29 cert144 cert118)) (@BoundCore.R_of_eq false cert47 cert145 (@BoundCore.v_B (@s)
        (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

theorem fast_bundle : (bundleCodec s).Fast w (s.B (10^614)) :=
  ((fast_letter s w).prod (fast_acc s w)).mono (by exact (
      let +zeta cert26 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 613)));
      let +zeta cert27 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert26 cert26);
      let +zeta cert37 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3));
      let +zeta cert38 := (@BoundCore.v (@s) cert37);
      let +zeta cert43 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 614)));
      let +zeta cert48 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert50 := (@BoundCore.v (@s) cert48);
      let +zeta cert53 := (@BoundCore.R_of_eq true cert26 cert50 (@BoundCore.v_B (@s) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
      let +zeta cert56 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert57 := (@BoundCore.v (@s) cert56);
      let +zeta cert65 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert71 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert72 := (@BoundCore.v (@s) cert71);
      (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert27 (nat_lit 1)) cert38
        cert43 (@BoundCore.R_add (@s) true cert27 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true cert26 cert26 cert48 (nat_lit 1)
        (nat_lit 1) cert53 cert53) (@BoundCore.R_trans true (nat_lit 1) cert57 cert50 (@BoundCore.R_of_eq true (nat_lit
        1) cert57 (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert57 cert50 (@BoundCore.lt_of_dom (@s)
        cert56 cert48 cert65)))) (@_root_.Nat.le_trans cert38 cert72 cert43 (@_root_.Nat.le_of_lt cert38 cert72
        (@BoundCore.lt_of_dom (@s) cert37 cert71 cert65)) (@BoundCore.R_of_eq false cert43 cert72 (@BoundCore.v_B (@s)
        (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le

theorem fast_cert : (certCodec s).Fast w (s.B (peak-gap/30)) :=
  (((sortNet s).fast_trace (fast_letter s w)).prod
    ((fast_pi_fin _ (fast_acc s w)).prod ((shiftNet s).fast_trace (fast_bundle s w)))).mono (by
      rw [pow_ch]
      exact (
          let +zeta cert17 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@Scale.L (@s)) (@Host.ch
            (@s)));
          let +zeta cert22 := (@Host.Net.depth cert17 (@Host.Letter (@s)) (@Host.Cargo.sortNet (@s)));
          let +zeta cert28 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert22 (nat_lit 1));
          let +zeta cert44 := (@_root_.HSub.hSub ℕ ℕ ℕ (@_root_.instHSub ℕ (@_root_.instSubNat)) (@peak) (@_root_.HDiv.hDiv ℕ
            ℕ ℕ (@_root_.instHDiv ℕ (@_root_.Nat.instDiv)) (@gap) (nat_lit 20)));
          let +zeta cert45 := (@Scale.B (@s) cert44);
          let +zeta cert61 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 613)));
          let +zeta cert62 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert61 (nat_lit 1));
          let +zeta cert63 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert45 cert62);
          let +zeta cert64 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert63 (nat_lit 1));
          let +zeta cert65 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert28 cert64);
          let +zeta cert70 := (@Host.Net.depth cert17 (@Host.Cargo.Bundle (@s)) (@Host.Cargo.shiftNet (@s)));
          let +zeta cert71 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert70 (nat_lit 1));
          let +zeta cert76 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 614)));
          let +zeta cert77 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert76 (nat_lit 1));
          let +zeta cert78 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert45 cert77);
          let +zeta cert79 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert78 (nat_lit 1));
          let +zeta cert80 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert71 cert79);
          let +zeta cert81 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert63 cert80);
          let +zeta cert82 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert81 (nat_lit 1));
          let +zeta cert83 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert65 cert82);
          let +zeta cert90 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
            (nat_lit 0) (nat_lit 13));
          let +zeta cert91 := (@BoundCore.v (@s) cert90);
          let +zeta cert97 := (@Scale.B (@s) (@_root_.HSub.hSub ℕ ℕ ℕ (@_root_.instHSub ℕ (@_root_.instSubNat)) (@peak)
            (@_root_.HDiv.hDiv ℕ ℕ ℕ (@_root_.instHDiv ℕ (@_root_.Nat.instDiv)) (@gap) (nat_lit 30))));
          let +zeta cert102 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert107 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000)
            (nat_lit 0) (nat_lit 15));
          let +zeta cert108 := (@BoundCore.v (@s) cert107);
          let +zeta cert109 := (@BoundCore.v (@s) cert102);
          let +zeta cert118 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 4));
          let +zeta cert120 := (@Host.Cargo.b (@s));
          let +zeta cert130 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2));
          let +zeta cert131 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert136 := (@BoundCore.v (@s) cert131);
          let +zeta cert141 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
          let +zeta cert142 := (@BoundCore.v (@s) cert141);
          let +zeta cert145 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
          let +zeta cert146 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1));
          let +zeta cert160 := (@_root_.Eq.refl (@_root_.Bool) true);
          let +zeta cert164 := (@BoundCore.R_add (@s) true (@Scale.L (@s)) (@Host.ch (@s)) cert131 (nat_lit 1) (nat_lit 1)
            (@BoundCore.R_of_eq true (@Scale.B (@s) (nat_lit 1000000)) cert136 (@BoundCore.v_B (@s) (nat_lit 1000000)))
            (@BoundCore.R_trans true (@Host.ch (@s)) cert142 cert136 (@BoundCore.R_mul (@s) true cert44 (@Scale.T (@s))
            cert145 cert146 (@BoundCore.R_of_eq true cert44 (@BoundCore.v (@s) cert145) (@BoundCore.v_lit (@s) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
            (@BoundCore.R_of_eq true (@Scale.T (@s)) (@BoundCore.v (@s) cert146) (@BoundCore.v_T (@s))))
            (@_root_.Nat.le_of_lt cert142 cert136 (@BoundCore.lt_of_dom (@s) cert141 cert131 cert160))));
          let +zeta cert167 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
          let +zeta cert168 := (@BoundCore.v (@s) cert167);
          let +zeta cert169 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert170 := (@BoundCore.v (@s) cert169);
          let +zeta cert172 := (@BoundCore.R_of_eq true (nat_lit 1) cert168 (@BoundCore.v_lit (@s) (nat_lit 1)));
          let +zeta cert177 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 2));
          let +zeta cert178 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert183 := (@BoundCore.R_of_eq true cert45 (@BoundCore.v (@s) cert178) (@BoundCore.v_B (@s) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
          let +zeta cert184 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert185 := (@BoundCore.v (@s) cert184);
          let +zeta cert192 := (@BoundCore.R_mul (@s) true cert45 cert62 cert178 (@BoundCore.G.mk (nat_lit 0) (nat_lit
            10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 2)) cert183 (@BoundCore.R_add (@s) true cert61 (nat_lit 1) cert184 (nat_lit 1) (nat_lit 1)
            (@BoundCore.R_of_eq true cert61 cert185 (@BoundCore.v_B (@s) (nat_lit
            10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
            (@BoundCore.R_trans true (nat_lit 1) cert168 cert185 cert172 (@_root_.Nat.le_of_lt cert168 cert185
            (@BoundCore.lt_of_dom (@s) cert167 cert184 cert160)))));
          let +zeta cert193 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert194 := (@BoundCore.v (@s) cert193);
          let +zeta cert205 := (@BoundCore.v (@s) cert177);
          let +zeta cert223 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert224 := (@BoundCore.v (@s) cert223);
          let +zeta cert232 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert233 := (@BoundCore.v (@s) cert232);
          let +zeta cert242 := (@BoundCore.R_trans true (nat_lit 1) cert168 cert109 cert172 (@_root_.Nat.le_of_lt cert168
            cert109 (@BoundCore.lt_of_dom (@s) cert167 cert102 cert160)));
          let +zeta cert247 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert248 := (@BoundCore.v (@s) cert247);
          (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert83 (nat_lit 1)) cert91
            cert97 (@BoundCore.R_add (@s) true cert83 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
            (nat_lit 0) (nat_lit 12)) (nat_lit 12) (nat_lit 1) (@BoundCore.R_add (@s) true cert65 cert82 cert102 (nat_lit 1)
            (nat_lit 11) (@BoundCore.R_trans true cert65 cert108 cert109 (@BoundCore.R_mul (@s) true cert28 cert64
            (@BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 5)) (@BoundCore.G.mk (nat_lit 0) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 3)) (@BoundCore.R_add (@s) true cert22 (nat_lit 1) cert118 (nat_lit 4) (nat_lit 1)
            (@BoundCore.R_trans true cert22 (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) cert120 (nat_lit 2)) (@BoundCore.v (@s) cert118)
            (@Host.Cargo.sort_depth (@s)) (@BoundCore.R_pow (@s) true cert120 (nat_lit 2) cert130 cert164))
            (@BoundCore.R_trans true (nat_lit 1) cert168 cert170 cert172 (@_root_.Nat.le_of_lt cert168 cert170
            (@BoundCore.lt_of_dom (@s) cert167 cert169 cert160)))) (@BoundCore.R_add (@s) true cert63 (nat_lit 1) cert177
            (nat_lit 2) (nat_lit 1) cert192 (@BoundCore.R_trans true (nat_lit 1) cert168 cert194 cert172
            (@_root_.Nat.le_of_lt cert168 cert194 (@BoundCore.lt_of_dom (@s) cert167 cert193 cert160)))))
            (@_root_.Nat.le_of_lt cert108 cert109 (@BoundCore.lt_of_dom (@s) cert107 cert102 cert160))) (@BoundCore.R_add
            (@s) true cert81 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
            (nat_lit 0) (nat_lit 10)) (nat_lit 10) (nat_lit 1) (@BoundCore.R_add (@s) true cert63 cert80 cert102 (nat_lit 1)
            (nat_lit 9) (@BoundCore.R_trans true cert63 cert205 cert109 cert192 (@_root_.Nat.le_of_lt cert205 cert109
            (@BoundCore.lt_of_dom (@s) cert177 cert102 cert160))) (@BoundCore.R_mul (@s) true cert71 cert79 (@BoundCore.G.mk
            (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)) (@BoundCore.G.mk (nat_lit 0) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 3)) (@BoundCore.R_add (@s) true cert70 (nat_lit 1) cert130 (nat_lit 2) (nat_lit 1)
            (@BoundCore.R_trans true cert70 cert120 (@BoundCore.v (@s) cert130) (@Host.Cargo.sh_depth (@s)) cert164)
            (@BoundCore.R_trans true (nat_lit 1) cert168 cert136 cert172 (@_root_.Nat.le_of_lt cert168 cert136
            (@BoundCore.lt_of_dom (@s) cert167 cert131 cert160)))) (@BoundCore.R_add (@s) true cert78 (nat_lit 1)
            (@BoundCore.G.mk (nat_lit 0) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_mul (@s) true cert45 cert77 cert178
            (@BoundCore.G.mk (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 2)) cert183 (@BoundCore.R_add (@s) true cert76 (nat_lit 1) cert223 (nat_lit 1) (nat_lit 1)
            (@BoundCore.R_of_eq true cert76 cert224 (@BoundCore.v_B (@s) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
            (@BoundCore.R_trans true (nat_lit 1) cert168 cert224 cert172 (@_root_.Nat.le_of_lt cert168 cert224
            (@BoundCore.lt_of_dom (@s) cert167 cert223 cert160))))) (@BoundCore.R_trans true (nat_lit 1) cert168 cert233
            cert172 (@_root_.Nat.le_of_lt cert168 cert233 (@BoundCore.lt_of_dom (@s) cert167 cert232 cert160)))))) cert242))
            cert242) (@_root_.Nat.le_trans cert91 cert248 cert97 (@_root_.Nat.le_of_lt cert91 cert248 (@BoundCore.lt_of_dom
            (@s) cert90 cert247 cert160)) (@BoundCore.R_of_eq false cert97 cert248 (@BoundCore.v_B (@s) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)))))))

end Cargo
end

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem bit_threshold {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Bit w S k (fun a => threshold (d a)) := by
  refine (hd (Sum.inl (Sum.inr (Sum.inl ())))).congr (fun a => ?_)
  cases d a <;> rfl

theorem digits_limit {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Digits w S (k+1) (fun a => limit (d a)) :=
  fun i => (bit_threshold hd).map (fun b => (b.toNat : ℤ).testBit i)

theorem easy_letter_iff {f : σ → Letter s} :
    (letterCodec s).Easy w S k f ↔
      (addrCodec s).Easy w S k (fun a => (f a).addr) ∧
      (amtCodec s).Easy w S k (fun a => (f a).amt) :=
  easy_equiv_iff.trans easy_prod_iff

namespace Cargo

theorem test_letter_le {f g : σ → Letter s}
    (hf : (letterCodec s).Easy w S 1 f) (hg : (letterCodec s).Easy w S 1 g) :
    Test w S (s.B (10^615)) (fun a => f a ≤ g a) := by
  obtain ⟨fx, fy⟩ := easy_letter_iff.mp hf
  obtain ⟨gx, gy⟩ := easy_letter_iff.mp hg
  refine (((fx.order_lt gx).or ((fx.eq gx).and (fy.order_le gy))).congr ?_).mono
    (by exact (
        let +zeta cert16 := (@Host.addrCodec (@s));
        let +zeta cert17 := (@Codec.len (@Host.Addr (@s)) cert16);
        let +zeta cert23 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert17 (nat_lit 3));
        let +zeta cert27 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) (nat_lit 1));
        let +zeta cert28 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert27 (nat_lit 3));
        let +zeta cert29 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert23 cert28);
        let +zeta cert33 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert27 (nat_lit 2));
        let +zeta cert34 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert17 cert33);
        let +zeta cert38 := (@Host.amtCodec (@s));
        let +zeta cert39 := (@Codec.len (@Host.Amt (@s)) cert38);
        let +zeta cert40 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert39 (nat_lit 3));
        let +zeta cert41 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert40 cert28);
        let +zeta cert42 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert41 (nat_lit 1));
        let +zeta cert43 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert34 cert42);
        let +zeta cert44 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert43 (nat_lit 1));
        let +zeta cert45 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert29 cert44);
        let +zeta cert52 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 27));
        let +zeta cert53 := (@BoundCore.v (@s) cert52);
        let +zeta cert70 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 615)));
        let +zeta cert75 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 10));
        let +zeta cert78 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 2));
        let +zeta cert80 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5));
        let +zeta cert81 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert87 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 612)));
        let +zeta cert88 := (@BoundCore.v (@s) cert81);
        let +zeta cert97 := (@BoundCore.R_of_eq true cert87 cert88 (@BoundCore.v_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
        let +zeta cert98 := (@BoundCore.R_trans true cert17 cert87 cert88 (@Codec.Fast.len_le (@Host.Addr (@s)) cert16 (@w)
          cert87 (@Host.fast_addr (@s) (@w))) cert97);
        let +zeta cert99 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
        let +zeta cert100 := (@BoundCore.v (@s) cert99);
        let +zeta cert103 := (@BoundCore.R_of_eq true (nat_lit 3) cert100 (@BoundCore.v_lit (@s) (nat_lit 3)));
        let +zeta cert108 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert111 := (@BoundCore.R_trans true (nat_lit 3) cert100 cert88 cert103 (@_root_.Nat.le_of_lt cert100
          cert88 (@BoundCore.lt_of_dom (@s) cert99 cert81 cert108)));
        let +zeta cert113 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
        let +zeta cert114 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert115 := (@BoundCore.v (@s) cert114);
        let +zeta cert117 := (@BoundCore.R_of_eq true (nat_lit 1) cert115 (@BoundCore.v_lit (@s) (nat_lit 1)));
        let +zeta cert118 := (@BoundCore.R_add (@s) true (nat_lit 1) (nat_lit 1) cert114 (nat_lit 1) (nat_lit 1) cert117
          cert117);
        let +zeta cert119 := (@BoundCore.R_add (@s) true cert27 (nat_lit 3) cert113 (nat_lit 2) (nat_lit 3) cert118
          cert103);
        let +zeta cert140 := (@BoundCore.R_trans true (nat_lit 1) cert115 cert88 cert117 (@_root_.Nat.le_of_lt cert115
          cert88 (@BoundCore.lt_of_dom (@s) cert114 cert81 cert108)));
        let +zeta cert147 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert148 := (@BoundCore.v (@s) cert147);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert45 (nat_lit 1)) cert53
          cert70 (@BoundCore.R_add (@s) true cert45 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 26)) (nat_lit 26) (nat_lit 1) (@BoundCore.R_add (@s) true cert29 cert44 cert75 (nat_lit 10)
          (nat_lit 16) (@BoundCore.R_mul (@s) true cert23 cert28 cert78 cert80 (@BoundCore.R_add (@s) true cert17 (nat_lit
          3) cert81 (nat_lit 1) (nat_lit 1) cert98 cert111) cert119) (@BoundCore.R_add (@s) true cert43 (nat_lit 1)
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 15)) (nat_lit 15) (nat_lit 1) (@BoundCore.R_add (@s) true cert34 cert42 (@BoundCore.G.mk
          (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 11) (@BoundCore.R_mul (@s) true cert17 cert33 cert81
          (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4)) cert98 (@BoundCore.R_add (@s) true cert27
          (nat_lit 2) cert113 (nat_lit 2) (nat_lit 2) cert118 (@BoundCore.R_of_eq true (nat_lit 2) (@BoundCore.v (@s)
          cert113) (@BoundCore.v_lit (@s) (nat_lit 2))))) (@BoundCore.R_add (@s) true cert41 (nat_lit 1) cert75 (nat_lit
          10) (nat_lit 1) (@BoundCore.R_mul (@s) true cert40 cert28 cert78 cert80 (@BoundCore.R_add (@s) true cert39
          (nat_lit 3) cert81 (nat_lit 1) (nat_lit 1) (@BoundCore.R_trans true cert39 cert87 cert88 (@Codec.Fast.len_le
          (@Host.Amt (@s)) cert38 (@w) cert87 (@Host.fast_amt (@s) (@w))) cert97) cert111) cert119) cert140)) cert140))
          cert140) (@_root_.Nat.le_trans cert53 cert148 cert70 (@_root_.Nat.le_of_lt cert53 cert148 (@BoundCore.lt_of_dom
          (@s) cert52 cert147 cert108)) (@BoundCore.R_of_eq false cert70 cert148 (@BoundCore.v_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
  intro a
  change _ ↔ (f a).rank ≤ (g a).rank
  rw [Prod.Lex.le_iff]
  simp only [Letter.rank, ofLex_toLex, EmbeddingLike.apply_eq_iff_eq]
  rfl

variable {p : σ → s.pid}

open Classical

theorem test_step {x y : σ → Bundle s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (bundleCodec s).Easy w S 1 x)
    (hy : (bundleCodec s).Easy w S 1 y) (i : Pos (ch s)) :
    Test w S (s.B (10^620)) (fun a => Step (slot s _ (p a, i)) (x a) (y a)) := by
  obtain ⟨xd, xm⟩ := easy_letter_iff.mp hx.fst
  obtain ⟨yd, _⟩ := easy_letter_iff.mp hy.fst
  let C a := Cut (slot s _ (p a, i)) (x a).1 (y a).1
  have hc : Test w S (s.B (10^615)) C :=
    ((test_slot_zero hp i).or (xd.eq yd).not).mono (by exact (
        let +zeta cert16 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@Scale.L (@s)) (@Host.ch
          (@s)));
        let +zeta cert25 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) (nat_lit 2));
        let +zeta cert26 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert16 cert25);
        let +zeta cert31 := (@Host.addrCodec (@s));
        let +zeta cert32 := (@Codec.len (@Host.Addr (@s)) cert31);
        let +zeta cert33 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) (nat_lit 1));
        let +zeta cert34 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert33 (nat_lit 2));
        let +zeta cert35 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert32 cert34);
        let +zeta cert36 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert35 (nat_lit 1));
        let +zeta cert37 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert26 cert36);
        let +zeta cert44 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 7));
        let +zeta cert45 := (@BoundCore.v (@s) cert44);
        let +zeta cert62 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 615)));
        let +zeta cert67 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert71 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 6));
        let +zeta cert72 := (@BoundCore.v (@s) cert71);
        let +zeta cert73 := (@BoundCore.v (@s) cert67);
        let +zeta cert78 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert83 := (@BoundCore.v (@s) cert78);
        let +zeta cert88 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
        let +zeta cert89 := (@BoundCore.v (@s) cert88);
        let +zeta cert104 := (@_root_.HSub.hSub ℕ ℕ ℕ (@_root_.instHSub ℕ (@_root_.instSubNat)) (@peak) (@_root_.HDiv.hDiv
          ℕ ℕ ℕ (@_root_.instHDiv ℕ (@_root_.Nat.instDiv)) (@gap) (nat_lit 20)));
        let +zeta cert107 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
        let +zeta cert108 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1));
        let +zeta cert122 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert127 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert128 := (@BoundCore.v (@s) cert127);
        let +zeta cert130 := (@BoundCore.R_of_eq true (nat_lit 1) cert128 (@BoundCore.v_lit (@s) (nat_lit 1)));
        let +zeta cert131 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
        let +zeta cert134 := (@BoundCore.R_of_eq true (nat_lit 2) (@BoundCore.v (@s) cert131) (@BoundCore.v_lit (@s)
          (nat_lit 2)));
        let +zeta cert147 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 612)));
        let +zeta cert161 := (@BoundCore.R_trans true (nat_lit 1) cert128 cert73 cert130 (@_root_.Nat.le_of_lt cert128
          cert73 (@BoundCore.lt_of_dom (@s) cert127 cert67 cert122)));
        let +zeta cert166 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert167 := (@BoundCore.v (@s) cert166);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert37 (nat_lit 1)) cert45
          cert62 (@BoundCore.R_add (@s) true cert37 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (@BoundCore.R_add (@s) true cert26 cert36 cert67 (nat_lit 1)
          (nat_lit 5) (@BoundCore.R_trans true cert26 cert72 cert73 (@BoundCore.R_mul (@s) true cert16 cert25
          (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (@BoundCore.G.mk (nat_lit 0) (nat_lit 0)
          (nat_lit 0) (nat_lit 3)) (@BoundCore.R_add (@s) true (@Scale.L (@s)) (@Host.ch (@s)) cert78 (nat_lit 1) (nat_lit
          1) (@BoundCore.R_of_eq true (@Scale.B (@s) (nat_lit 1000000)) cert83 (@BoundCore.v_B (@s) (nat_lit 1000000)))
          (@BoundCore.R_trans true (@Host.ch (@s)) cert89 cert83 (@BoundCore.R_mul (@s) true cert104 (@Scale.T (@s))
          cert107 cert108 (@BoundCore.R_of_eq true cert104 (@BoundCore.v (@s) cert107) (@BoundCore.v_lit (@s) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
          (@BoundCore.R_of_eq true (@Scale.T (@s)) (@BoundCore.v (@s) cert108) (@BoundCore.v_T (@s))))
          (@_root_.Nat.le_of_lt cert89 cert83 (@BoundCore.lt_of_dom (@s) cert88 cert78 cert122)))) (@BoundCore.R_add (@s)
          true (nat_lit 1) (nat_lit 2) cert127 (nat_lit 1) (nat_lit 2) cert130 cert134)) (@_root_.Nat.le_of_lt cert72
          cert73 (@BoundCore.lt_of_dom (@s) cert71 cert67 cert122))) (@BoundCore.R_add (@s) true cert35 (nat_lit 1)
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (@BoundCore.R_mul (@s) true cert32 cert34 cert67
          (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4)) (@BoundCore.R_trans true cert32 cert147 cert73
          (@Codec.Fast.len_le (@Host.Addr (@s)) cert31 (@w) cert147 (@Host.fast_addr (@s) (@w))) (@BoundCore.R_of_eq true
          cert147 cert73 (@BoundCore.v_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          (@BoundCore.R_add (@s) true cert33 (nat_lit 2) cert131 (nat_lit 2) (nat_lit 2) (@BoundCore.R_add (@s) true
          (nat_lit 1) (nat_lit 1) cert127 (nat_lit 1) (nat_lit 1) cert130 cert130) cert134)) cert161)) cert161)
          (@_root_.Nat.le_trans cert45 cert167 cert62 (@_root_.Nat.le_of_lt cert45 cert167 (@BoundCore.lt_of_dom (@s)
          cert44 cert166 cert122)) (@BoundCore.R_of_eq false cert62 cert167 (@BoundCore.v_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
  have hd := Digits.ite hc (.const (k := 0) 0) hy.snd.signed_val
  have hbd a : ((x a).1.amt.val + (if C a then 0 else (y a).2.val)).natAbs ≤ 2^(accBits s + 1) := by
    apply (Int.natAbs_add_le ..).trans
    rw [pow_succ, mul_two]
    apply Nat.add_le_add
    · exact (x a).1.amt.property.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
    · split
      · exact Nat.zero_le _
      · exact (y a).2.property
  have he := hx.snd.signed_val.eq (xm.signed_val.add hd _ hbd) _
    (fun a => (x a).2.property.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) hbd
  have hl := hy.snd.signed_val.le (digits_limit yd) _ (fun a => (y a).2.property)
    (fun _ => (limit_small _).trans (Nat.one_le_two_pow))
  exact (he.and (hc.imp hl)).mono (by exact (
      let +zeta cert14 := (@Host.Cargo.accBits (@s));
      let +zeta cert15 := (@_root_.Nat.succ cert14);
      let +zeta cert21 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert15 (nat_lit 2));
      let +zeta cert25 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert14 (nat_lit 1));
      let +zeta cert26 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert25 (nat_lit 2));
      let +zeta cert43 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 615)));
      let +zeta cert47 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert43 (nat_lit 0));
      let +zeta cert48 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert47 (nat_lit 1));
      let +zeta cert49 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert48 (nat_lit 1));
      let +zeta cert50 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) cert49);
      let +zeta cert51 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert50 (nat_lit 2));
      let +zeta cert52 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert26 cert51);
      let +zeta cert53 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) cert52);
      let +zeta cert54 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert53 (nat_lit 2));
      let +zeta cert55 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert21 cert54);
      let +zeta cert59 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert14 (nat_lit 3));
      let +zeta cert60 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) (nat_lit 1));
      let +zeta cert61 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) cert60);
      let +zeta cert62 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert61 (nat_lit 3));
      let +zeta cert63 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert59 cert62);
      let +zeta cert64 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert63 (nat_lit 1));
      let +zeta cert65 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert43 cert64);
      let +zeta cert66 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert65 (nat_lit 1));
      let +zeta cert67 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert55 cert66);
      let +zeta cert73 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 90));
      let +zeta cert74 := (@BoundCore.v (@s) cert73);
      let +zeta cert79 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 620)));
      let +zeta cert89 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 4));
      let +zeta cert93 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3));
      let +zeta cert94 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2));
      let +zeta cert96 := (@Host.Cargo.b (@s));
      let +zeta cert99 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert102 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2));
      let +zeta cert103 := (@BoundCore.v (@s) cert102);
      let +zeta cert104 := (@BoundCore.v (@s) cert99);
      let +zeta cert109 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
      let +zeta cert114 := (@BoundCore.v (@s) cert109);
      let +zeta cert119 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
      let +zeta cert120 := (@BoundCore.v (@s) cert119);
      let +zeta cert135 := (@_root_.HSub.hSub ℕ ℕ ℕ (@_root_.instHSub ℕ (@_root_.instSubNat)) (@peak) (@_root_.HDiv.hDiv
        ℕ ℕ ℕ (@_root_.instHDiv ℕ (@_root_.Nat.instDiv)) (@gap) (nat_lit 20)));
      let +zeta cert138 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
      let +zeta cert139 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1));
      let +zeta cert153 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert168 := (@BoundCore.R_add (@s) true cert96 (@Host.span (@s)) cert99 (nat_lit 1) (nat_lit 1)
        (@BoundCore.R_trans true cert96 cert103 cert104 (@BoundCore.R_add (@s) true (@Scale.L (@s)) (@Host.ch (@s))
        cert109 (nat_lit 1) (nat_lit 1) (@BoundCore.R_of_eq true (@Scale.B (@s) (nat_lit 1000000)) cert114
        (@BoundCore.v_B (@s) (nat_lit 1000000))) (@BoundCore.R_trans true (@Host.ch (@s)) cert120 cert114
        (@BoundCore.R_mul (@s) true cert135 (@Scale.T (@s)) cert138 cert139 (@BoundCore.R_of_eq true cert135
        (@BoundCore.v (@s) cert138) (@BoundCore.v_lit (@s) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
        (@BoundCore.R_of_eq true (@Scale.T (@s)) (@BoundCore.v (@s) cert139) (@BoundCore.v_T (@s))))
        (@_root_.Nat.le_of_lt cert120 cert114 (@BoundCore.lt_of_dom (@s) cert119 cert109 cert153))))
        (@_root_.Nat.le_of_lt cert103 cert104 (@BoundCore.lt_of_dom (@s) cert102 cert99 cert153))) (@BoundCore.R_of_eq
        true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
        (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 610))) cert104 (@BoundCore.v_B (@s) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))));
      let +zeta cert169 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert170 := (@BoundCore.v (@s) cert169);
      let +zeta cert171 := (@BoundCore.v_lit (@s) (nat_lit 1));
      let +zeta cert174 := (@_root_.Nat.le_of_lt cert170 cert104 (@BoundCore.lt_of_dom (@s) cert169 cert99 cert153));
      let +zeta cert177 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
      let +zeta cert178 := (@BoundCore.v (@s) cert177);
      let +zeta cert180 := (@BoundCore.R_of_eq true (nat_lit 2) cert178 (@BoundCore.v_lit (@s) (nat_lit 2)));
      let +zeta cert183 := (@BoundCore.R_trans true (nat_lit 2) cert178 cert104 cert180 (@_root_.Nat.le_of_lt cert178
        cert104 (@BoundCore.lt_of_dom (@s) cert177 cert99 cert153)));
      let +zeta cert187 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert188 := (@BoundCore.v (@s) cert187);
      let +zeta cert189 := (@BoundCore.R_of_eq true (nat_lit 1) cert170 cert171);
      let +zeta cert196 := (@BoundCore.R_trans true (nat_lit 1) cert170 cert104 cert189 cert174);
      let +zeta cert200 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert201 := (@BoundCore.v (@s) cert200);
      let +zeta cert204 := (@BoundCore.R_trans true (nat_lit 1) cert170 cert201 cert189 (@_root_.Nat.le_of_lt cert170
        cert201 (@BoundCore.lt_of_dom (@s) cert169 cert200 cert153)));
      let +zeta cert205 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2));
      let +zeta cert207 := (@BoundCore.R_of_eq true cert43 cert201 (@BoundCore.v_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
      let +zeta cert208 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
      let +zeta cert209 := (@BoundCore.v (@s) cert208);
      let +zeta cert210 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 0));
      let +zeta cert232 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3));
      let +zeta cert233 := (@BoundCore.v (@s) cert232);
      let +zeta cert234 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert235 := (@BoundCore.v (@s) cert234);
      let +zeta cert237 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 19));
      let +zeta cert238 := (@BoundCore.v (@s) cert237);
      let +zeta cert243 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
      let +zeta cert244 := (@BoundCore.v (@s) cert243);
      let +zeta cert246 := (@BoundCore.R_of_eq true (nat_lit 3) cert244 (@BoundCore.v_lit (@s) (nat_lit 3)));
      let +zeta cert270 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert271 := (@BoundCore.v (@s) cert270);
      (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert67 (nat_lit 1)) cert74
        cert79 (@BoundCore.R_add (@s) true cert67 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 89)) (nat_lit 89) (nat_lit 1) (@BoundCore.R_add (@s) true cert55 cert66 (@BoundCore.G.mk
        (nat_lit 0) (nat_lit
        1000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 88)) (nat_lit 88) (nat_lit 1) (@BoundCore.R_mul (@s) true cert21 cert54 cert89
        (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 22)) (@BoundCore.R_add (@s) true cert15 (nat_lit 2) cert93 (nat_lit 3) (nat_lit 1)
        (@BoundCore.R_add (@s) true cert14 (nat_lit 1) cert94 (nat_lit 2) (nat_lit 1) cert168 (@BoundCore.R_trans true
        (nat_lit 1) cert170 cert104 (@BoundCore.R_of_eq true (nat_lit 1) cert170 cert171) cert174)) cert183)
        (@BoundCore.R_add (@s) true cert53 (nat_lit 2) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 21)) (nat_lit 21) (nat_lit 1) (@BoundCore.R_add (@s) true (nat_lit 1) cert52 cert187
        (nat_lit 1) (nat_lit 20) (@BoundCore.R_trans true (nat_lit 1) cert170 cert188 cert189 (@_root_.Nat.le_of_lt
        cert170 cert188 (@BoundCore.lt_of_dom (@s) cert169 cert187 cert153))) (@BoundCore.R_mul (@s) true cert26 cert51
        cert89 (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 5)) (@BoundCore.R_add (@s) true cert25 (nat_lit 2) cert93 (nat_lit 3) (nat_lit 1)
        (@BoundCore.R_add (@s) true cert14 (nat_lit 1) cert94 (nat_lit 2) (nat_lit 1) cert168 cert196) cert183)
        (@BoundCore.R_add (@s) true cert50 (nat_lit 2) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (@BoundCore.R_add (@s) true (nat_lit 1) cert49 cert200 (nat_lit
        1) (nat_lit 3) cert204 (@BoundCore.R_add (@s) true cert48 (nat_lit 1) cert205 (nat_lit 2) (nat_lit 1)
        (@BoundCore.R_add (@s) true cert47 (nat_lit 1) cert200 (nat_lit 1) (nat_lit 1) (@BoundCore.R_add (@s) true cert43
        (nat_lit 0) cert200 (nat_lit 1) (nat_lit 0) cert207 (@BoundCore.R_trans true (nat_lit 0) cert209 (@BoundCore.v
        (@s) cert210) (@BoundCore.R_of_eq true (nat_lit 0) cert209 (@BoundCore.v_lit (@s) (nat_lit 0)))
        (@BoundCore.le_of_zeros (@s) cert208 cert210))) cert204) cert204)) (@BoundCore.R_trans true (nat_lit 2) cert178
        cert201 cert180 (@_root_.Nat.le_of_lt cert178 cert201 (@BoundCore.lt_of_dom (@s) cert177 cert200 cert153))))))
        (@BoundCore.R_trans true (nat_lit 2) cert178 cert188 cert180 (@_root_.Nat.le_of_lt cert178 cert188
        (@BoundCore.lt_of_dom (@s) cert177 cert187 cert153))))) (@BoundCore.R_trans true cert66 cert233 cert235
        (@BoundCore.R_add (@s) true cert65 (nat_lit 1) cert205 (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true cert43
        cert64 cert200 (nat_lit 1) (nat_lit 1) cert207 (@BoundCore.R_trans true cert64 cert238 cert201 (@BoundCore.R_add
        (@s) true cert63 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 18)) (nat_lit 18) (nat_lit 1) (@BoundCore.R_mul (@s) true cert59 cert62 cert93
        (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 6)) (@BoundCore.R_add (@s) true cert14 (nat_lit 3)
        cert94 (nat_lit 2) (nat_lit 1) cert168 (@BoundCore.R_trans true (nat_lit 3) cert244 cert104 cert246
        (@_root_.Nat.le_of_lt cert244 cert104 (@BoundCore.lt_of_dom (@s) cert243 cert99 cert153)))) (@BoundCore.R_add
        (@s) true cert61 (nat_lit 3) cert243 (nat_lit 3) (nat_lit 3) (@BoundCore.R_add (@s) true (nat_lit 1) cert60
        cert169 (nat_lit 1) (nat_lit 2) cert189 (@BoundCore.R_add (@s) true (nat_lit 1) (nat_lit 1) cert169 (nat_lit 1)
        (nat_lit 1) cert189 cert189)) cert246)) cert196) (@_root_.Nat.le_of_lt cert238 cert201 (@BoundCore.lt_of_dom (@s)
        cert237 cert200 cert153)))) cert204) (@_root_.Nat.le_of_lt cert233 cert235 (@BoundCore.lt_of_dom (@s) cert232
        cert234 cert153)))) (@BoundCore.R_trans true (nat_lit 1) cert170 cert235 cert189 (@_root_.Nat.le_of_lt cert170
        cert235 (@BoundCore.lt_of_dom (@s) cert169 cert234 cert153)))) (@_root_.Nat.le_trans cert74 cert271 cert79
        (@_root_.Nat.le_of_lt cert74 cert271 (@BoundCore.lt_of_dom (@s) cert73 cert270 cert153)) (@BoundCore.R_of_eq
        false cert79 cert271 (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

theorem test {x : σ → CargoBlock s} {v : σ → Dir s → Cert s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (blockCodec _ (letterCodec s)).Easy w S 1 x)
    (hv : ∀ d, (certCodec s).Easy w S 1 (fun a => v a d)) :
    Test w S (s.B (10^1020)) (fun a => Check (p a) (x a) (v a)) := by
  have hy : (blockCodec _ (bundleCodec s)).Easy w S 1
      (fun a => bundle (v a none).1 (v a none).2.1) :=
    easy_pi_iff.mpr fun i =>
      (((hv none).fst.apply (Fin.last _)).apply i).prod ((hv none).snd.fst.apply i)
  have hstep (i) := test_step hp (hy.apply i) (((hv none).snd.snd.apply (Fin.last _)).apply i) i
  have hsort := (sortNet s).test (v := fun a d => (v a d).1)
    (sorter_quick hp (fun _ _ => test_letter_le)) hx (fun d => (hv d).fst)
  have hshift := (shiftNet s).test (v := fun a d => (v a d).2.2)
    (shift_quick hp (bundleCodec s)) hy (fun d => (hv d).snd.snd)
  exact (hsort.and (hshift.and (test_all_fin hstep))).mono (by
    unfold Net.testCost
    rw [pow_ch]
    exact (
        let +zeta cert29 := (@_root_.HSub.hSub ℕ ℕ ℕ (@_root_.instHSub ℕ (@_root_.instSubNat)) (@peak) (@_root_.HDiv.hDiv ℕ
          ℕ ℕ (@_root_.instHDiv ℕ (@_root_.Nat.instDiv)) (@gap) (nat_lit 20)));
        let +zeta cert30 := (@Scale.B (@s) cert29);
        let +zeta cert35 := (@Host.letterCodec (@s));
        let +zeta cert36 := (@Codec.len (@Host.Letter (@s)) cert35);
        let +zeta cert40 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) (nat_lit 1));
        let +zeta cert44 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert40 (nat_lit 2));
        let +zeta cert45 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert36 cert44);
        let +zeta cert46 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert45 (nat_lit 1));
        let +zeta cert47 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert30 cert46);
        let +zeta cert53 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@Scale.L (@s)) (@Host.ch
          (@s)));
        let +zeta cert56 := (@Host.Net.depth cert53 (@Host.Letter (@s)) (@Host.Cargo.sortNet (@s)));
        let +zeta cert60 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 4) (nat_lit 1));
        let +zeta cert76 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 615)));
        let +zeta cert77 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert60 cert76);
        let +zeta cert81 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert77 (nat_lit 3));
        let +zeta cert82 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) cert81);
        let +zeta cert83 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert82 (nat_lit 2));
        let +zeta cert84 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert36 cert83);
        let +zeta cert85 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert84 (nat_lit 1));
        let +zeta cert86 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert30 cert85);
        let +zeta cert87 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert86 (nat_lit 1));
        let +zeta cert88 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert56 cert87);
        let +zeta cert89 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert47 cert88);
        let +zeta cert90 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert89 (nat_lit 1));
        let +zeta cert92 := (@Host.Cargo.Bundle (@s));
        let +zeta cert94 := (@Host.Cargo.bundleCodec (@s));
        let +zeta cert95 := (@Codec.len cert92 cert94);
        let +zeta cert96 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert95 cert44);
        let +zeta cert97 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert96 (nat_lit 1));
        let +zeta cert98 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert30 cert97);
        let +zeta cert101 := (@Host.Net.depth cert53 cert92 (@Host.Cargo.shiftNet (@s)));
        let +zeta cert102 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) (nat_lit 2));
        let +zeta cert103 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert53 cert102);
        let +zeta cert104 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert103 (nat_lit 1));
        let +zeta cert105 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert104 (nat_lit 1));
        let +zeta cert106 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert105 (nat_lit 1));
        let +zeta cert107 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) cert106);
        let +zeta cert108 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert107 (nat_lit 2));
        let +zeta cert109 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert95 cert108);
        let +zeta cert110 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert109 (nat_lit 1));
        let +zeta cert111 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert30 cert110);
        let +zeta cert112 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert111 (nat_lit 1));
        let +zeta cert113 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert101 cert112);
        let +zeta cert114 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert98 cert113);
        let +zeta cert115 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert114 (nat_lit 1));
        let +zeta cert120 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 620)));
        let +zeta cert121 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert120 (nat_lit 1));
        let +zeta cert122 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert30 cert121);
        let +zeta cert123 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert115 cert122);
        let +zeta cert124 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert123 (nat_lit 1));
        let +zeta cert125 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert90 cert124);
        let +zeta cert132 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 6));
        let +zeta cert133 := (@BoundCore.v (@s) cert132);
        let +zeta cert138 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 1020)));
        let +zeta cert143 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert147 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000)
          (nat_lit 0) (nat_lit 30));
        let +zeta cert148 := (@BoundCore.v (@s) cert147);
        let +zeta cert149 := (@BoundCore.v (@s) cert143);
        let +zeta cert152 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert155 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 5));
        let +zeta cert156 := (@BoundCore.v (@s) cert155);
        let +zeta cert157 := (@BoundCore.v (@s) cert152);
        let +zeta cert160 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert167 := (@BoundCore.R_of_eq true cert30 (@BoundCore.v (@s) cert160) (@BoundCore.v_B (@s) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
        let +zeta cert169 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert170 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4));
        let +zeta cert175 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 613)));
        let +zeta cert176 := (@BoundCore.v (@s) cert169);
        let +zeta cert184 := (@BoundCore.R_trans true cert36 cert175 cert176 (@Codec.Fast.len_le (@Host.Letter (@s)) cert35
          (@w) cert175 (@Host.fast_letter (@s) (@w))) (@BoundCore.R_of_eq true cert175 cert176 (@BoundCore.v_B (@s)
          (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))));
        let +zeta cert185 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
        let +zeta cert186 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert187 := (@BoundCore.v (@s) cert186);
        let +zeta cert190 := (@BoundCore.R_of_eq true (nat_lit 1) cert187 (@BoundCore.v_lit (@s) (nat_lit 1)));
        let +zeta cert192 := (@BoundCore.v (@s) cert185);
        let +zeta cert194 := (@BoundCore.R_of_eq true (nat_lit 2) cert192 (@BoundCore.v_lit (@s) (nat_lit 2)));
        let +zeta cert195 := (@BoundCore.R_add (@s) true cert40 (nat_lit 2) cert185 (nat_lit 2) (nat_lit 2)
          (@BoundCore.R_add (@s) true (nat_lit 1) (nat_lit 1) cert186 (nat_lit 1) (nat_lit 1) cert190 cert190) cert194);
        let +zeta cert201 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert211 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 4));
        let +zeta cert216 := (@Host.Cargo.b (@s));
        let +zeta cert223 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2));
        let +zeta cert224 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert228 := (@BoundCore.v (@s) cert224);
        let +zeta cert231 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
        let +zeta cert232 := (@BoundCore.v (@s) cert231);
        let +zeta cert235 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
        let +zeta cert236 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1));
        let +zeta cert248 := (@BoundCore.R_add (@s) true (@Scale.L (@s)) (@Host.ch (@s)) cert224 (nat_lit 1) (nat_lit 1)
          (@BoundCore.R_of_eq true (@Scale.B (@s) (nat_lit 1000000)) cert228 (@BoundCore.v_B (@s) (nat_lit 1000000)))
          (@BoundCore.R_trans true (@Host.ch (@s)) cert232 cert228 (@BoundCore.R_mul (@s) true cert29 (@Scale.T (@s))
          cert235 cert236 (@BoundCore.R_of_eq true cert29 (@BoundCore.v (@s) cert235) (@BoundCore.v_lit (@s) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
          (@BoundCore.R_of_eq true (@Scale.T (@s)) (@BoundCore.v (@s) cert236) (@BoundCore.v_T (@s))))
          (@_root_.Nat.le_of_lt cert232 cert228 (@BoundCore.lt_of_dom (@s) cert231 cert224 cert201))));
        let +zeta cert258 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert259 := (@BoundCore.v (@s) cert258);
        let +zeta cert264 := (@BoundCore.v (@s) cert170);
        let +zeta cert274 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
        let +zeta cert275 := (@BoundCore.v (@s) cert274);
        let +zeta cert288 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert289 := (@BoundCore.v (@s) cert288);
        let +zeta cert295 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert296 := (@BoundCore.v (@s) cert295);
        let +zeta cert312 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000)
          (nat_lit 0) (nat_lit 28));
        let +zeta cert313 := (@BoundCore.v (@s) cert312);
        let +zeta cert316 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert319 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 5));
        let +zeta cert320 := (@BoundCore.v (@s) cert319);
        let +zeta cert321 := (@BoundCore.v (@s) cert316);
        let +zeta cert325 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert330 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 614)));
        let +zeta cert331 := (@BoundCore.v (@s) cert325);
        let +zeta cert337 := (@BoundCore.R_trans true cert95 cert330 cert331 (@Codec.Fast.len_le cert92 cert94 (@w) cert330
          (@Host.Cargo.fast_bundle (@s) (@w))) (@BoundCore.R_of_eq true cert330 cert331 (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))));
        let +zeta cert365 := (@BoundCore.R_trans true (nat_lit 1) cert187 cert228 cert190 (@_root_.Nat.le_of_lt cert187
          cert228 (@BoundCore.lt_of_dom (@s) cert186 cert224 cert201)));
        let +zeta cert381 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert382 := (@BoundCore.v (@s) cert381);
        let +zeta cert388 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert389 := (@BoundCore.v (@s) cert388);
        let +zeta cert405 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert406 := (@BoundCore.v (@s) cert405);
        let +zeta cert417 := (@BoundCore.R_trans true (nat_lit 1) cert187 cert149 cert190 (@_root_.Nat.le_of_lt cert187
          cert149 (@BoundCore.lt_of_dom (@s) cert186 cert143 cert201)));
        let +zeta cert422 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert423 := (@BoundCore.v (@s) cert422);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert125 (nat_lit 1))
          cert133 cert138 (@BoundCore.R_add (@s) true cert125 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 5)) (nat_lit 5) (nat_lit 1) (@BoundCore.R_add (@s) true cert90 cert124 cert143 (nat_lit 1)
          (nat_lit 4) (@BoundCore.R_trans true cert90 cert148 cert149 (@BoundCore.R_add (@s) true cert89 (nat_lit 1)
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000)
          (nat_lit 0) (nat_lit 29)) (nat_lit 29) (nat_lit 1) (@BoundCore.R_add (@s) true cert47 cert88 cert152 (nat_lit 1)
          (nat_lit 28) (@BoundCore.R_trans true cert47 cert156 cert157 (@BoundCore.R_mul (@s) true cert30 cert46 cert160
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 5)) cert167 (@BoundCore.R_add (@s) true cert45 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0)
          (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (@BoundCore.R_mul (@s) true cert36 cert44 cert169 cert170
          cert184 cert195) (@BoundCore.R_trans true (nat_lit 1) cert187 cert176 cert190 (@_root_.Nat.le_of_lt cert187
          cert176 (@BoundCore.lt_of_dom (@s) cert186 cert169 cert201))))) (@_root_.Nat.le_of_lt cert156 cert157
          (@BoundCore.lt_of_dom (@s) cert155 cert152 cert201))) (@BoundCore.R_mul (@s) true cert56 cert87 cert211
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 7)) (@BoundCore.R_trans true cert56 (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ
          (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) cert216 (nat_lit 2)) (@BoundCore.v
          (@s) cert211) (@Host.Cargo.sort_depth (@s)) (@BoundCore.R_pow (@s) true cert216 (nat_lit 2) cert223 cert248))
          (@BoundCore.R_add (@s) true cert86 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (@BoundCore.R_mul (@s) true cert30 cert85 cert160
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 6)) cert167 (@BoundCore.R_add (@s) true cert84 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0)
          (nat_lit
          1010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 5)) (nat_lit 5) (nat_lit 1) (@BoundCore.R_mul (@s) true cert36 cert83 cert169
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 5)) cert184 (@BoundCore.R_add (@s) true cert82 (nat_lit 2) (@BoundCore.G.mk (nat_lit 0)
          (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (@BoundCore.R_add (@s) true (nat_lit 1) cert81 cert258 (nat_lit
          1) (nat_lit 3) (@BoundCore.R_trans true (nat_lit 1) cert187 cert259 cert190 (@_root_.Nat.le_of_lt cert187 cert259
          (@BoundCore.lt_of_dom (@s) cert186 cert258 cert201))) (@BoundCore.R_add (@s) true cert77 (nat_lit 3)
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true cert60 cert76 cert258 (nat_lit 1)
          (nat_lit 1) (@BoundCore.R_trans true cert60 cert264 cert259 (@BoundCore.R_mul (@s) true (nat_lit 4) (nat_lit 1)
          cert170 cert186 (@BoundCore.R_of_eq true (nat_lit 4) cert264 (@BoundCore.v_lit (@s) (nat_lit 4))) cert190)
          (@_root_.Nat.le_of_lt cert264 cert259 (@BoundCore.lt_of_dom (@s) cert170 cert258 cert201))) (@BoundCore.R_of_eq
          true cert76 cert259 (@BoundCore.v_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          (@BoundCore.R_trans true (nat_lit 3) cert275 cert259 (@BoundCore.R_of_eq true (nat_lit 3) cert275
          (@BoundCore.v_lit (@s) (nat_lit 3))) (@_root_.Nat.le_of_lt cert275 cert259 (@BoundCore.lt_of_dom (@s) cert274
          cert258 cert201))))) (@BoundCore.R_trans true (nat_lit 2) cert192 cert259 cert194 (@_root_.Nat.le_of_lt cert192
          cert259 (@BoundCore.lt_of_dom (@s) cert185 cert258 cert201))))) (@BoundCore.R_trans true (nat_lit 1) cert187
          cert289 cert190 (@_root_.Nat.le_of_lt cert187 cert289 (@BoundCore.lt_of_dom (@s) cert186 cert288 cert201)))))
          (@BoundCore.R_trans true (nat_lit 1) cert187 cert296 cert190 (@_root_.Nat.le_of_lt cert187 cert296
          (@BoundCore.lt_of_dom (@s) cert186 cert295 cert201)))))) (@BoundCore.R_trans true (nat_lit 1) cert187 cert157
          cert190 (@_root_.Nat.le_of_lt cert187 cert157 (@BoundCore.lt_of_dom (@s) cert186 cert152 cert201))))
          (@_root_.Nat.le_of_lt cert148 cert149 (@BoundCore.lt_of_dom (@s) cert147 cert143 cert201))) (@BoundCore.R_add
          (@s) true cert123 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (@BoundCore.R_add (@s) true cert115 cert122 cert143 (nat_lit 1)
          (nat_lit 2) (@BoundCore.R_trans true cert115 cert313 cert149 (@BoundCore.R_add (@s) true cert114 (nat_lit 1)
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000)
          (nat_lit 0) (nat_lit 27)) (nat_lit 27) (nat_lit 1) (@BoundCore.R_add (@s) true cert98 cert113 cert316 (nat_lit 1)
          (nat_lit 26) (@BoundCore.R_trans true cert98 cert320 cert321 (@BoundCore.R_mul (@s) true cert30 cert97 cert160
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 5)) cert167 (@BoundCore.R_add (@s) true cert96 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0)
          (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (@BoundCore.R_mul (@s) true cert95 cert44 cert325 cert170
          cert337 cert195) (@BoundCore.R_trans true (nat_lit 1) cert187 cert331 cert190 (@_root_.Nat.le_of_lt cert187
          cert331 (@BoundCore.lt_of_dom (@s) cert186 cert325 cert201))))) (@_root_.Nat.le_of_lt cert320 cert321
          (@BoundCore.lt_of_dom (@s) cert319 cert316 cert201))) (@BoundCore.R_mul (@s) true cert101 cert112 cert223
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
          (nat_lit 0) (nat_lit 13)) (@BoundCore.R_trans true cert101 cert216 (@BoundCore.v (@s) cert223)
          (@Host.Cargo.sh_depth (@s)) cert248) (@BoundCore.R_add (@s) true cert111 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0)
          (nat_lit
          9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
          (nat_lit 0) (nat_lit 12)) (nat_lit 12) (nat_lit 1) (@BoundCore.R_mul (@s) true cert30 cert110 cert160
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
          (nat_lit 0) (nat_lit 12)) cert167 (@BoundCore.R_add (@s) true cert109 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0)
          (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
          (nat_lit 0) (nat_lit 11)) (nat_lit 11) (nat_lit 1) (@BoundCore.R_mul (@s) true cert95 cert108 cert325
          (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 11)) cert337 (@BoundCore.R_add (@s) true
          cert107 (nat_lit 2) (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 10)) (nat_lit 10)
          (nat_lit 1) (@BoundCore.R_add (@s) true (nat_lit 1) cert106 cert224 (nat_lit 1) (nat_lit 9) cert365
          (@BoundCore.R_add (@s) true cert105 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0)
          (nat_lit 8)) (nat_lit 8) (nat_lit 1) (@BoundCore.R_add (@s) true cert104 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0)
          (nat_lit 1000000) (nat_lit 0) (nat_lit 7)) (nat_lit 7) (nat_lit 1) (@BoundCore.R_add (@s) true cert103 (nat_lit
          1) (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1)
          (@BoundCore.R_mul (@s) true cert53 cert102 cert223 cert274 cert248 (@BoundCore.R_add (@s) true (nat_lit 1)
          (nat_lit 2) cert186 (nat_lit 1) (nat_lit 2) cert190 cert194)) cert365) cert365) cert365)) (@BoundCore.R_trans
          true (nat_lit 2) cert192 cert228 cert194 (@_root_.Nat.le_of_lt cert192 cert228 (@BoundCore.lt_of_dom (@s) cert185
          cert224 cert201))))) (@BoundCore.R_trans true (nat_lit 1) cert187 cert382 cert190 (@_root_.Nat.le_of_lt cert187
          cert382 (@BoundCore.lt_of_dom (@s) cert186 cert381 cert201))))) (@BoundCore.R_trans true (nat_lit 1) cert187
          cert389 cert190 (@_root_.Nat.le_of_lt cert187 cert389 (@BoundCore.lt_of_dom (@s) cert186 cert388 cert201))))))
          (@BoundCore.R_trans true (nat_lit 1) cert187 cert321 cert190 (@_root_.Nat.le_of_lt cert187 cert321
          (@BoundCore.lt_of_dom (@s) cert186 cert316 cert201)))) (@_root_.Nat.le_of_lt cert313 cert149
          (@BoundCore.lt_of_dom (@s) cert312 cert143 cert201))) (@BoundCore.R_mul (@s) true cert30 cert121 cert160
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 2)) cert167 (@BoundCore.R_add (@s) true cert120 (nat_lit 1) cert405 (nat_lit 1) (nat_lit 1)
          (@BoundCore.R_of_eq true cert120 cert406 (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
          (@BoundCore.R_trans true (nat_lit 1) cert187 cert406 cert190 (@_root_.Nat.le_of_lt cert187 cert406
          (@BoundCore.lt_of_dom (@s) cert186 cert405 cert201)))))) cert417)) cert417) (@_root_.Nat.le_trans cert133 cert423
          cert138 (@_root_.Nat.le_of_lt cert133 cert423 (@BoundCore.lt_of_dom (@s) cert132 cert422 cert201))
          (@BoundCore.R_of_eq false cert138 cert423 (@BoundCore.v_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

end Cargo

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
