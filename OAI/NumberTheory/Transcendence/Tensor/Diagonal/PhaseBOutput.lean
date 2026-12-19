module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBRows
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupCalculus
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
import Mathlib.Algebra.BigOperators.Ring.Finset

-- MathDB adaptation. Explicit proofs below replace the upstream tactic calls.
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
/-!
# Second cut of the tensor diagonal: assembling the smaller soup

The public coordinates, gate dimensions and volume check are
global. The root count check is local to a key. All remaining checks
are local to a worker, i.e. key and packet count.

This file constructs the output soup `Stage.output`, and proves
its value is exactly the sum of compressed bundle values. The
re-indexing lemma is `Jobs.Faithful.tally`: the heart here is the
iff for validity at each aggregate (`aggregate_valid`) and the
ability to read out a kit execution in each valid worker fiber
(`localize`, using `Rows`).

The second half checks fast local description of this smaller soup;
we finally deduce phase B.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ### Row statistics -/

private theorem total_at {X C : Type} (q : X → C → ℤ) (m : Multiset X) (c : C) :
    Jobs.total q m c = Jobs.total (fun r => q r c) m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Jobs.total, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]

private theorem total_mix {X : Type} (p q : X → ℤ) (a : ℤ) (m : Multiset X) :
    Jobs.total (fun r => p r + a * q r) m = Jobs.total p m + a * Jobs.total q m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp [Jobs.total, Multiset.sum_tab, Finset.mul_sum]

namespace Stage

variable {s : Scale} {A : Starter s} (E : Stage A)

def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0

def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0

def fee (t : E.Tile) := (E.kit t.1).charge t.2

def score (t : E.Tile) := (E.kit t.1).wt t.2

def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot

abbrev aggregate := Jobs.aggregate E.emit

variable (p : A.Profile) (v : Jobs.Choices E.State p)

theorem total_post (c : A.Public) :
    Jobs.total (fun r => E.post r c) (E.aggregate p v) = A.net p c := by
  rw [← total_at, aggregate, Jobs.aggregate, map_sum]
  refine congrFun (Finset.sum_congr rfl fun j _ => ?_) c
  exact E.anchor_sum _ (v j) (fun a => postAt a.1 a.2.val)

theorem total_unit :
    Jobs.total E.unitCharge (E.aggregate p v) = (Capsule.volume p : ℤ) := by
  rw [aggregate, Jobs.aggregate, map_sum, Capsule.volume, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [Capsule.length] using! E.anchor_sum _ (v j) (fun _ => (1:ℤ))

theorem total_fee :
    Jobs.total (fun r => E.fee (E.tile r)) (E.aggregate p v) = E.cost p v := by
  rw [aggregate, Jobs.aggregate, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((v j).rows.map _).map _).sum = _
  rw [Multiset.map_map]
  rfl

theorem total_blend (d : E.C.D) (a : ℤ) :
    Jobs.total (fun r => E.mix r d a) (E.aggregate p v) =
      E.cost p v d + a * A.temperature p := by
  unfold mix
  rw [total_mix, total_post, ← total_at, total_fee]
  rfl

/-! ### The soup -/

local instance colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance

abbrev Small := Option E.C.D
abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)

def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))

def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit

def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))

def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0

/-- The output rows are the decorated kit records.

Charge components:
* packets posted into the original public coordinates;
* grammar acceptance plus one volume coordinate, with constant offsets supplied
  at the exterior;
* key uniqueness via root count (threshold 1);
* per-worker check charges from `Rows` (threshold zero).

The output exponent adds the packet contribution to the kit fee exponent. -/
abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2

theorem small : E.output.SmallB := by
  change volume s * s.B 1 ≤ _
  exact (
      let +zeta cert9 := (@Recut.volume (@s));
      let +zeta cert16 := (@Scale.B (@s) (nat_lit 1));
      let +zeta cert22 := (@BoundCore.G.mk (nat_lit 1) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert23 := (@BoundCore.v (@s) cert22);
      let +zeta cert41 := (@Scale.B (@s) (@_root_.HSub.hSub ℕ ℕ ℕ (@_root_.instHSub ℕ (@_root_.instSubNat)) (@peak)
        (@_root_.HDiv.hDiv ℕ ℕ ℕ (@_root_.instHDiv ℕ (@_root_.Nat.instDiv)) (@gap) (nat_lit 10))));
      let +zeta cert42 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (@Scale.N (@s)) cert41);
      let +zeta cert47 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1));
      let +zeta cert49 := (@Scale.B (@s) (@Recut.recutIndex));
      let +zeta cert50 := (@BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert51 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert53 := (@BoundCore.v (@s) cert50);
      let +zeta cert55 := (@BoundCore.v_N (@s));
      let +zeta cert67 := (@BoundCore.G.mk (nat_lit 1) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert68 := (@BoundCore.v (@s) cert67);
      let +zeta cert77 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      (@_root_.Nat.le_trans (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert9 cert16) cert23
        cert42 (@BoundCore.R_mul (@s) true cert9 cert16 (@BoundCore.G.mk (nat_lit 1) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1)) cert47 (@BoundCore.R_mul (@s) true (@Scale.N (@s)) cert49 cert50 cert51
        (@BoundCore.R_of_eq true (@Scale.N (@s)) cert53 cert55) (@BoundCore.R_of_eq true cert49 (@BoundCore.v (@s)
        cert51) (@BoundCore.v_B (@s) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
        (@BoundCore.R_of_eq true cert16 (@BoundCore.v (@s) cert47) (@BoundCore.v_B (@s) (nat_lit 1))))
        (@_root_.Nat.le_trans cert23 cert68 cert42 (@_root_.Nat.le_of_lt cert23 cert68 (@BoundCore.lt_of_dom (@s) cert22
        cert67 (@_root_.Eq.refl (@_root_.Bool) true))) (@BoundCore.R_mul (@s) false (@Scale.N (@s)) cert41 cert50 cert77
        (@BoundCore.R_of_eq false (@Scale.N (@s)) cert53 cert55) (@BoundCore.R_of_eq false cert41 (@BoundCore.v (@s)
        cert77) (@BoundCore.v_B (@s) (nat_lit
        9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat

theorem charges_iff (x : s.Input) (m : Multiset E.Row) :
    E.ChargesOK x m ↔
      (∀ c, Jobs.total (fun r => E.post r c) m + ∑ a, A.publicExt a (x a) c ≤
        (A.publicThreshold c).toNat) ∧
      (∀ d, Jobs.total (fun r => E.tax r d) m + E.offset d ≤ 0) ∧
      (∀ k, Jobs.total (fun r => E.perKey r k) m ≤ 1) ∧
      ∀ u, Jobs.total (fun r => E.perWorker r u) m ≤ 0 := by
  change (∀ c, Jobs.total E.output.charge m c + _ ≤ _) ↔ _
  simp_rw [total_at]
  simp only [Coord, Sum.forall, Sum.elim_inl, Sum.elim_inr, sum_once, Pi.zero_apply,
    Finset.sum_const_zero, add_zero]
  rfl

theorem total_worker (m : Multiset E.Row) (w : A.Worker) (c : E.Local) :
    Jobs.total (fun r => E.perWorker r (w, c)) m =
      Jobs.total (fun r => E.check r c) (Jobs.fiber E.tag m w) := by
  simp only [Jobs.total, Jobs.fiber, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_filter_post]
  simp only [perWorker, eq_comm (a := w)]
  congr 2
  funext r; split_ifs <;> rfl

private theorem roots_fiber (m : Multiset E.Row) (w : A.Worker) :
    E.roots (Jobs.fiber E.tag m w) ≤ Jobs.total (fun r => E.perKey r w.1) m := by
  simp only [roots, Jobs.total, Jobs.fiber, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_filter_post]
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Multiset.map_tab, Multiset.sum_tab, perKey, postAt_apply]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · rename_i h; subst w; simp [tag]
  · split
    · exact E.root_nonneg _
    · exact le_rfl

theorem localize (x : s.Input) (m : Multiset E.Row) (h : E.output.Valid x m)
    (w : A.Worker) (hne : Jobs.fiber E.tag m w ≠ 0) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = Jobs.fiber E.tag m w := by
  obtain ⟨_, _, hk, hw⟩ := (E.charges_iff x m).mp h.charges
  exact E.decode w _ hne (fun _ hr => ((Jobs.mem_fiber _).mp hr).2)
    ((E.roots_fiber ..).trans (hk _))
    (fun c => (E.total_worker m w c) ▸ hw (w, c))

/-! ### Validity of an aggregate -/

theorem worker_checks (hd : Jobs.Distinct A.worker p) (u : A.Worker × E.Local) :
    Jobs.total (fun r => E.perWorker r u) (E.aggregate p v) ≤ 0 := by
  rcases u with ⟨w, c⟩
  rw [total_worker]
  by_cases h : ∃ j : p, A.worker j.val = w
  · obtain ⟨j, rfl⟩ := h
    rw [aggregate, E.faithful.read hd]
    exact E.good_emit _ _ _
  · rw [aggregate, E.faithful.read_miss _ _ _ (not_exists.mp h), map_zero]

private theorem key_job (k : A.Key) (j : A.Job) (t : E.State j) :
    Jobs.total (fun r => E.perKey r k) (E.emit j t) =
      if k = j.key then 1 else 0 := by
  obtain ⟨V, _, f, hf⟩ := Multiset.exists_tab (E.emit j t)
  have hk (a : V) : E.key (f a) = j.key :=
    congrArg Prod.fst (E.emit_tagged j t _ (hf ▸ Multiset.mem_tab.mpr ⟨a, rfl⟩))
  rw [← E.roots_emit j t, ← hf]
  simp only [roots, Jobs.total, AddMonoidHom.coe_mk, ZeroHom.coe_mk, perKey,
    Multiset.map_tab, Multiset.sum_tab, postAt_apply, hk]
  split <;> simp_all

theorem key_checks :
    (∀ k, Jobs.total (fun r => E.perKey r k) (E.aggregate p v) ≤ 1) ↔
      Jobs.Distinct Capsule.key p := by
  simp only [aggregate, Jobs.aggregate, map_sum, key_job, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one,
    Finset.card_le_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h _ _ e => h _ rfl e, fun h _ _ _ e f => h (e.symm.trans f)⟩

theorem tax_checks :
    (∀ d, Jobs.total (fun r => E.tax r d) (E.aggregate p v) + E.offset d ≤ 0) ↔
      Capsule.volume p ≤ quota s ∧ E.Accept p v := by
  simp only [Small, Option.forall, tax, offset, Option.elim_none, Option.elim_some,
    total_unit, total_blend, ← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
  rfl

theorem aggregate_charges (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.ChargesOK x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  rw [charges_iff, key_checks, tax_checks]
  simp_rw [total_post]
  exact ⟨fun ⟨a, ⟨vol, h⟩, d, _⟩ => ⟨⟨d, vol, a⟩, h⟩, fun ⟨hp, h⟩ =>
    ⟨hp.admits, ⟨hp.volume, h⟩, hp.distinct, E.worker_checks _ _ hd⟩⟩

theorem aggregate_size :
    (E.aggregate p v).card = ∑ j : p, (v j).rows.card := by
  simp [aggregate, Jobs.aggregate, Multiset.card_sum, emit]

theorem aggregate_exponent :
    E.output.exponent (E.aggregate p v) = E.exponent p v :=
  (E.total_blend p v _ _).trans (by rw [one_mul, add_comm]; rfl)

/-- Exact public validity at output = profile validity and gate acceptance.
In particular the bounds from compression give size and exponent
bounds, *conditional* on the RHS. -/
theorem aggregate_valid (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.output.Valid x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  refine ⟨fun hv => (E.aggregate_charges p v x hd).mp hv.charges, fun h => ?_⟩
  obtain ⟨hs, hl, hu⟩ := E.bounds h.1 h.2
  exact ⟨(E.aggregate_size p v).trans_le hs,
    hl.trans_eq (E.aggregate_exponent p v).symm,
    (E.aggregate_exponent p v).trans_le hu,
    (E.aggregate_charges p v x hd).mpr h⟩

theorem aggregate_term :
    E.output.term (E.aggregate p v) = E.term p v := by
  rw [Soup.term, aggregate_exponent, aggregate, Jobs.aggregate,
      Starter.weights_sum, term]
  refine congrArg (_ * ·) (congrArg Int.cast (Finset.prod_congr rfl fun j _ => ?_))
  rw [Soup.weights, emit, Multiset.map_map]
  rfl

/-- Reassembly, exactly. -/
theorem value_eq (x : s.Input) :
    E.output.val x = E.value x := by
  refine (E.faithful.tally _ _ (A.Allowed x) E.Accept (E.localize x)
    (fun p h _ _ e => h.distinct (congrArg Prod.fst e))
    (fun p hd v => E.aggregate_valid p v x hd)).trans ?_
  refine finsum_congr fun p => ?_
  rw [bundle_eq]
  exact finsum_congr fun _ => E.aggregate_term _ _

/-! ## Output complexity

Index is *very numerous*, but has very-short encoding; the same
for tiles, colors and local token queries. The key and packet, on
the other hand, may use bit strings much longer than the fan-in
budget, but they interact simply with the local fields.
-/

open Codec

abbrev w (s : Scale) := s.B 30000
abbrev budget (s : Scale) := s.B (10^600)

abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec

abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed

abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))

abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))

abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))

private theorem short {X : Type} [Finite X]
    (h : Nat.card X ≤ 2 ^ s.B 20000) :
    (tiny X).Fast (w s) (s.B 21000) := by
  have hlen : Nat.clog 2 (Nat.card X) ≤ s.B 20000 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr h
  exact (fast_tiny _).mono (by exact (
      let +zeta cert20 := (@_root_.Nat.clog (nat_lit 2) (@_root_.Nat.card (@X)));
      let +zeta cert24 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert20 (nat_lit 3));
      let +zeta cert33 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 20000) (nat_lit 0) (nat_lit 6));
      let +zeta cert34 := (@BoundCore.v (@s) cert33);
      let +zeta cert39 := (@Scale.B (@s) (nat_lit 21000));
      let +zeta cert43 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
      let +zeta cert46 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 20000) (nat_lit 0) (nat_lit 1));
      let +zeta cert50 := (@Scale.B (@s) (nat_lit 20000));
      let +zeta cert51 := (@BoundCore.v (@s) cert46);
      let +zeta cert61 := (@BoundCore.v (@s) cert43);
      let +zeta cert64 := (@BoundCore.R_of_eq true (nat_lit 3) cert61 (@BoundCore.v_lit (@s) (nat_lit 3)));
      let +zeta cert69 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert75 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 21000) (nat_lit 0) (nat_lit 1));
      let +zeta cert76 := (@BoundCore.v (@s) cert75);
      (@_root_.Nat.le_trans (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert24 (nat_lit 3)) cert34
        cert39 (@BoundCore.R_mul (@s) true cert24 (nat_lit 3) (@BoundCore.G.mk (nat_lit 0) (nat_lit 20000) (nat_lit 0)
        (nat_lit 2)) cert43 (@BoundCore.R_add (@s) true cert20 (nat_lit 3) cert46 (nat_lit 1) (nat_lit 1)
        (@BoundCore.R_trans true cert20 cert50 cert51 (@hlen) (@BoundCore.R_of_eq true cert50 cert51 (@BoundCore.v_B (@s)
        (nat_lit 20000)))) (@BoundCore.R_trans true (nat_lit 3) cert61 cert51 cert64 (@_root_.Nat.le_of_lt cert61 cert51
        (@BoundCore.lt_of_dom (@s) cert43 cert46 cert69)))) cert64) (@_root_.Nat.le_trans cert34 cert76 cert39
        (@_root_.Nat.le_of_lt cert34 cert76 (@BoundCore.lt_of_dom (@s) cert33 cert75 cert69)) (@BoundCore.R_of_eq false
        cert39 cert76 (@BoundCore.v_B (@s) (nat_lit 21000)))))))

private theorem short_sigma {F : Index s → Type} [∀ n, Finite (F n)]
    (h : ∀ n, Nat.card (F n) ≤ 2 ^ s.B 10100) :
    Nat.card (Sigma F) ≤ 2 ^ s.B 20000 := by
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum (fun n _ => h n)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact (
      let +zeta cert9 := (@Recut.packetLimit (@s));
      let +zeta cert27 := (@Scale.B (@s) (nat_lit 10100));
      let +zeta cert28 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
        (@_root_.Nat.instMonoid)))) (nat_lit 2) cert27);
      let +zeta cert34 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 10100) (nat_lit 0) (nat_lit 2));
      let +zeta cert35 := (@BoundCore.v (@s) cert34);
      let +zeta cert36 := (@_root_.Nat.pow (nat_lit 2) cert35);
      let +zeta cert40 := (@Scale.B (@s) (nat_lit 20000));
      let +zeta cert41 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
        (@_root_.Nat.instMonoid)))) (nat_lit 2) cert40);
      let +zeta cert45 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 10100) (nat_lit 0) (nat_lit 1));
      let +zeta cert48 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
      let +zeta cert49 := (@BoundCore.v (@s) cert48);
      let +zeta cert50 := (@_root_.Nat.pow (nat_lit 2) cert49);
      let +zeta cert51 := (@BoundCore.v (@s) cert45);
      let +zeta cert52 := (@_root_.Nat.pow (nat_lit 2) cert51);
      let +zeta cert70 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert76 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert84 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 20000) (nat_lit 0) (nat_lit 1));
      let +zeta cert85 := (@BoundCore.v (@s) cert84);
      let +zeta cert86 := (@_root_.Nat.pow (nat_lit 2) cert85);
      (@_root_.Nat.le_trans (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert9 cert28) cert36
        cert41 (@BoundCore.L_mul (@s) true cert9 cert28 cert45 (nat_lit 1) (nat_lit 1) (@BoundCore.R_trans true cert9
        cert50 cert52 (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ
        (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 960))) cert50
        (@BoundCore.L_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
        (@_root_.Nat.le_of_lt cert50 cert52 (@BoundCore.two_lt cert49 cert51 (@BoundCore.lt_of_dom (@s) cert48 cert45
        cert70)))) (@BoundCore.L_pow (@s) true (nat_lit 2) cert27 cert76 cert45 (@BoundCore.L_lit_hi (@s) (nat_lit 2)
        (nat_lit 1) cert70) (@BoundCore.R_of_eq true cert27 cert51 (@BoundCore.v_B (@s) (nat_lit 10100)))))
        (@_root_.Nat.le_trans cert36 cert86 cert41 (@_root_.Nat.le_of_lt cert36 cert86 (@BoundCore.two_lt cert35 cert85
        (@BoundCore.lt_of_dom (@s) cert34 cert84 cert70))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert40 cert76 cert84
        (@BoundCore.L_lit_lo (@s) (nat_lit 2) (nat_lit 1) cert70) (@BoundCore.R_of_eq false cert40 cert85 (@BoundCore.v_B
        (@s) (nat_lit 20000)))))))

private theorem tile_fast : (tiny E.Tile).Fast (w s) (s.B 21000) :=
  short (short_sigma (fun n => (E.C.tiny n).records))

private theorem tile_len : (tiny E.Tile).len ≤ max 4 (w s) := by
  exact (
      let +zeta cert11 := (@Recut.Stage.Tile (@s) (@A) (@E));
      let +zeta cert33 := (@Grammar.Compression.D (@s) (@Recut.recutIndex) (nat_lit 10000) (@Recut.Index (@s))
        (@Recut.terminals (@s)) (@Recut.Stage.S (@s) (@A) (@E)) (@Recut.Stage.C (@s) (@A) (@E)));
      let +zeta cert50 := (@Codec.tiny cert11 (@_root_.Finite.instSigma (@Recut.Index (@s)) (@fun (xarg1 : (@Recut.Index
        (@s))) => let +zeta cert19 := (@Recut.terminals (@s) (@xarg1));
      let +zeta cert37 := (@Kit.toKnit cert19 cert33 (@Recut.Stage.kit (@s) (@A) (@E) (@xarg1)));
      (@Knit.R cert19 cert33 cert37)) (@_root_.Finite.of_fintype (@Recut.Index (@s)) (@_root_.Fin.fintype
        (@Recut.packetLimit (@s)))) (@fun (xarg1 : (@Recut.Index (@s))) => let +zeta cert19 := (@Recut.terminals (@s)
        (@xarg1));
      let +zeta cert37 := (@Kit.toKnit cert19 cert33 (@Recut.Stage.kit (@s) (@A) (@E) (@xarg1)));
      (@Knit.finite cert19 cert33 cert37))));
      let +zeta cert51 := (@Codec.len cert11 cert50);
      let +zeta cert57 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 21000) (nat_lit 0) (nat_lit 1));
      let +zeta cert58 := (@BoundCore.v (@s) cert57);
      let +zeta cert65 := (@Recut.Stage.w (@s));
      let +zeta cert66 := (@_root_.Max.max ℕ (@_root_.Nat.instMax) (nat_lit 4) cert65);
      let +zeta cert72 := (@Scale.B (@s) (nat_lit 21000));
      let +zeta cert83 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1));
      let +zeta cert84 := (@BoundCore.v (@s) cert83);
      (@_root_.Nat.le_trans cert51 cert58 cert66 (@BoundCore.R_trans true cert51 cert72 cert58 (@Codec.Fast.len_le cert11
        cert50 cert65 cert72 (@Recut.Stage.tile_fast (@s) (@A) (@E))) (@BoundCore.R_of_eq true cert72 cert58
        (@BoundCore.v_B (@s) (nat_lit 21000)))) (@_root_.Nat.le_trans cert58 cert84 cert66 (@_root_.Nat.le_of_lt cert58
        cert84 (@BoundCore.lt_of_dom (@s) cert57 cert83 (@_root_.Eq.refl (@_root_.Bool) true))) (@BoundCore.R_trans false
        cert66 cert65 cert84 (@_root_.Nat.le_max_right (nat_lit 4) cert65) (@BoundCore.R_of_eq false (@Scale.B (@s)
        (nat_lit 30000)) cert84 (@BoundCore.v_B (@s) (nat_lit 30000)))))))

private theorem small_card : Nat.card E.Small ≤ s.B 2 := by
  let := Fintype.ofFinite E.C.D
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  exact (
      let +zeta cert19 := (@Recut.terminals (@s));
      let +zeta cert27 := (@Recut.Stage.S (@s) (@A) (@E));
      let +zeta cert29 := (@Recut.Stage.C (@s) (@A) (@E));
      let +zeta cert31 := (@_root_.Nat.card (@Grammar.Compression.D (@s) (@Recut.recutIndex) (nat_lit 10000)
        (@Recut.Index (@s)) cert19 cert27 cert29));
      let +zeta cert40 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 2));
      let +zeta cert41 := (@BoundCore.v (@s) cert40);
      let +zeta cert45 := (@Scale.B (@s) (nat_lit 2));
      let +zeta cert48 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1));
      let +zeta cert50 := (@Scale.B (@s) (nat_lit 1));
      let +zeta cert51 := (@BoundCore.v (@s) cert48);
      let +zeta cert59 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert60 := (@BoundCore.v (@s) cert59);
      let +zeta cert68 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert73 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 2) (nat_lit 0) (nat_lit 1));
      let +zeta cert74 := (@BoundCore.v (@s) cert73);
      (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert31 (nat_lit 1)) cert41
        cert45 (@BoundCore.R_add (@s) true cert31 (nat_lit 1) cert48 (nat_lit 1) (nat_lit 1) (@BoundCore.R_trans true
        cert31 cert50 cert51 (@Grammar.Compression.dim (@s) (@Recut.recutIndex) (nat_lit 10000) (@Recut.Index (@s))
        cert19 cert27 cert29) (@BoundCore.R_of_eq true cert50 cert51 (@BoundCore.v_B (@s) (nat_lit 1))))
        (@BoundCore.R_trans true (nat_lit 1) cert60 cert51 (@BoundCore.R_of_eq true (nat_lit 1) cert60 (@BoundCore.v_lit
        (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert60 cert51 (@BoundCore.lt_of_dom (@s) cert59 cert48 cert68))))
        (@_root_.Nat.le_trans cert41 cert74 cert45 (@_root_.Nat.le_of_lt cert41 cert74 (@BoundCore.lt_of_dom (@s) cert40
        cert73 cert68)) (@BoundCore.R_of_eq false cert45 cert74 (@BoundCore.v_B (@s) (nat_lit 2))))))

private theorem query_card : Fintype.card (Query s) ≤ s.B (10^240) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact (
      let +zeta cert20 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2));
      let +zeta cert21 := (@BoundCore.v (@s) cert20);
      let +zeta cert38 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 240)));
      let +zeta cert42 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert43 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
      let +zeta cert60 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert61 := (@BoundCore.v (@s) cert60);
      (@_root_.Nat.le_trans (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (@Recut.tape (@s))
        (nat_lit 2)) cert21 cert38 (@BoundCore.R_mul (@s) true (@Recut.tape (@s)) (nat_lit 2) cert42 cert43
        (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 230))) (@BoundCore.v (@s) cert42)
        (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
        (@BoundCore.R_of_eq true (nat_lit 2) (@BoundCore.v (@s) cert43) (@BoundCore.v_lit (@s) (nat_lit 2))))
        (@_root_.Nat.le_trans cert21 cert61 cert38 (@_root_.Nat.le_of_lt cert21 cert61 (@BoundCore.lt_of_dom (@s) cert20
        cert60 (@_root_.Eq.refl (@_root_.Bool) true))) (@BoundCore.R_of_eq false cert38 cert61 (@BoundCore.v_B (@s)
        (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

private theorem widen : width s ≤ w s := by exact (
    let +zeta cert10 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000) (nat_lit 0) (nat_lit 1));
    let +zeta cert11 := (@BoundCore.v (@s) cert10);
    let +zeta cert13 := (@Recut.Stage.w (@s));
    let +zeta cert27 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1));
    let +zeta cert28 := (@BoundCore.v (@s) cert27);
    (@_root_.Nat.le_trans (@Recut.width (@s)) cert11 cert13 (@BoundCore.R_of_eq true (@Scale.B (@s) (nat_lit 1000))
      cert11 (@BoundCore.v_B (@s) (nat_lit 1000))) (@_root_.Nat.le_trans cert11 cert28 cert13 (@_root_.Nat.le_of_lt
      cert11 cert28 (@BoundCore.lt_of_dom (@s) cert10 cert27 (@_root_.Eq.refl (@_root_.Bool) true)))
      (@BoundCore.R_of_eq false (@Scale.B (@s) (nat_lit 30000)) cert28 (@BoundCore.v_B (@s) (nat_lit 30000))))))

private theorem coord_fast : E.coordCodec.Fast (w s) (budget s) := by
  have C : (tiny E.Color).Fast (w s) (s.B 21000) := by
    let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
    exact short (short_sigma (fun n => (E.C.tiny n).alphabet))
  have I : (tiny (Index s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_fin]; exact (
        let +zeta cert12 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
        let +zeta cert13 := (@BoundCore.v (@s) cert12);
        let +zeta cert14 := (@_root_.Nat.pow (nat_lit 2) cert13);
        let +zeta cert32 := (@Scale.B (@s) (nat_lit 20000));
        let +zeta cert33 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert32);
        let +zeta cert47 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 20000) (nat_lit 0) (nat_lit 1));
        let +zeta cert48 := (@BoundCore.v (@s) cert47);
        let +zeta cert49 := (@_root_.Nat.pow (nat_lit 2) cert48);
        let +zeta cert55 := (@_root_.Eq.refl (@_root_.Bool) true);
        (@_root_.Nat.le_trans (@Recut.packetLimit (@s)) cert14 cert33 (@BoundCore.R_of_eq true (@Scale.B (@s)
          (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 960))) cert14 (@BoundCore.L_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
          (@_root_.Nat.le_trans cert14 cert49 cert33 (@_root_.Nat.le_of_lt cert14 cert49 (@BoundCore.two_lt cert13 cert48
          (@BoundCore.lt_of_dom (@s) cert12 cert47 cert55))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert32
          (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) cert47 (@BoundCore.L_lit_lo (@s) (nat_lit 2)
          (nat_lit 1) cert55) (@BoundCore.R_of_eq false cert32 cert48 (@BoundCore.v_B (@s) (nat_lit 20000))))))))
  have D : (tiny E.Small).Fast (w s) (s.B 21000) :=
    short (by exact (
        let +zeta cert12 := (@_root_.Nat.card (@Recut.Stage.Small (@s) (@A) (@E)));
        let +zeta cert19 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 2));
        let +zeta cert20 := (@BoundCore.v (@s) cert19);
        let +zeta cert21 := (@_root_.Nat.pow (nat_lit 2) cert20);
        let +zeta cert39 := (@Scale.B (@s) (nat_lit 20000));
        let +zeta cert40 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert39);
        let +zeta cert43 := (@Scale.B (@s) (nat_lit 2));
        let +zeta cert51 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 20000) (nat_lit 0) (nat_lit 1));
        let +zeta cert52 := (@BoundCore.v (@s) cert51);
        let +zeta cert53 := (@_root_.Nat.pow (nat_lit 2) cert52);
        let +zeta cert59 := (@_root_.Eq.refl (@_root_.Bool) true);
        (@_root_.Nat.le_trans cert12 cert21 cert40 (@BoundCore.R_trans true cert12 cert43 cert21 (@Recut.Stage.small_card
          (@s) (@A) (@E)) (@BoundCore.R_of_eq true cert43 cert21 (@BoundCore.L_B (@s) (nat_lit 2)))) (@_root_.Nat.le_trans
          cert21 cert53 cert40 (@_root_.Nat.le_of_lt cert21 cert53 (@BoundCore.two_lt cert20 cert52 (@BoundCore.lt_of_dom
          (@s) cert19 cert51 cert59))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert39 (@BoundCore.G.mk (nat_lit 0)
          (nat_lit 0) (nat_lit 0) (nat_lit 1)) cert51 (@BoundCore.L_lit_lo (@s) (nat_lit 2) (nat_lit 1) cert59)
          (@BoundCore.R_of_eq false cert39 cert52 (@BoundCore.v_B (@s) (nat_lit 20000))))))))
  have Q : (tiny (Query s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_eq_fintype_card]; exact (
        let +zeta cert16 := (@_root_.Fintype.card (@Recut.Stage.Query (@s)) (@_root_.instFintypeProd (@_root_.Fin
          (@Recut.tape (@s))) (@_root_.Bool) (@_root_.Fin.fintype (@Recut.tape (@s))) (@_root_.Bool.fintype)));
        let +zeta cert24 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
        let +zeta cert25 := (@BoundCore.v (@s) cert24);
        let +zeta cert26 := (@_root_.Nat.pow (nat_lit 2) cert25);
        let +zeta cert44 := (@Scale.B (@s) (nat_lit 20000));
        let +zeta cert45 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert44);
        let +zeta cert55 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 240)));
        let +zeta cert63 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 20000) (nat_lit 0) (nat_lit 1));
        let +zeta cert64 := (@BoundCore.v (@s) cert63);
        let +zeta cert65 := (@_root_.Nat.pow (nat_lit 2) cert64);
        let +zeta cert70 := (@_root_.Eq.refl (@_root_.Bool) true);
        (@_root_.Nat.le_trans cert16 cert26 cert45 (@BoundCore.R_trans true cert16 cert55 cert26 (@Recut.Stage.query_card
          (@s)) (@BoundCore.R_of_eq true cert55 cert26 (@BoundCore.L_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          (@_root_.Nat.le_trans cert26 cert65 cert45 (@_root_.Nat.le_of_lt cert26 cert65 (@BoundCore.two_lt cert25 cert64
          (@BoundCore.lt_of_dom (@s) cert24 cert63 cert70))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert44
          (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) cert63 (@BoundCore.L_lit_lo (@s) (nat_lit 2)
          (nat_lit 1) cert70) (@BoundCore.R_of_eq false cert44 cert64 (@BoundCore.v_B (@s) (nat_lit 20000))))))))
  have L := (C.prod C).sum (I.prod Q)
  have K := A.data.key_fast.widen widen
  exact ((A.public_fast.widen widen).sum (D.sum (K.sum ((K.prod I).prod L)))).mono
    (by exact (
        let +zeta cert33 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 210)));
        let +zeta cert37 := (@Scale.B (@s) (nat_lit 21000));
        let +zeta cert40 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@Recut.fuel (@s)) cert37);
        let +zeta cert44 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert40 (nat_lit 1));
        let +zeta cert45 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert37 cert37);
        let +zeta cert46 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert45 (nat_lit 1));
        let +zeta cert47 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert46 cert46);
        let +zeta cert48 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 3) cert47);
        let +zeta cert52 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert48 (nat_lit 5));
        let +zeta cert53 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert44 cert52);
        let +zeta cert54 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert53 (nat_lit 1));
        let +zeta cert55 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@Recut.fuel (@s)) cert54);
        let +zeta cert56 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 3) cert55);
        let +zeta cert57 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert56 (nat_lit 5));
        let +zeta cert58 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert37 cert57);
        let +zeta cert59 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 3) cert58);
        let +zeta cert60 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert59 (nat_lit 5));
        let +zeta cert61 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert33 cert60);
        let +zeta cert62 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 3) cert61);
        let +zeta cert69 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 7));
        let +zeta cert70 := (@BoundCore.v (@s) cert69);
        let +zeta cert72 := (@Recut.Stage.budget (@s));
        let +zeta cert78 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
        let +zeta cert85 := (@BoundCore.R_of_eq true (nat_lit 3) (@BoundCore.v (@s) cert78) (@BoundCore.v_lit (@s) (nat_lit
          3)));
        let +zeta cert86 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert87 := (@BoundCore.v (@s) cert86);
        let +zeta cert94 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 61));
        let +zeta cert95 := (@BoundCore.v (@s) cert94);
        let +zeta cert100 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert102 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 21000) (nat_lit 0) (nat_lit 1));
        let +zeta cert103 := (@BoundCore.v (@s) cert102);
        let +zeta cert104 := (@BoundCore.v (@s) cert100);
        let +zeta cert106 := (@BoundCore.R_of_eq true cert37 cert103 (@BoundCore.v_B (@s) (nat_lit 21000)));
        let +zeta cert111 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert114 := (@BoundCore.R_trans true cert37 cert103 cert104 cert106 (@_root_.Nat.le_of_lt cert103 cert104
          (@BoundCore.lt_of_dom (@s) cert102 cert100 cert111)));
        let +zeta cert124 := (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ
          (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200))) cert104
          (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
        let +zeta cert130 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert131 := (@BoundCore.v (@s) cert130);
        let +zeta cert133 := (@BoundCore.R_of_eq true (nat_lit 1) cert131 (@BoundCore.v_lit (@s) (nat_lit 1)));
        let +zeta cert136 := (@BoundCore.R_trans true (nat_lit 1) cert131 cert104 cert133 (@_root_.Nat.le_of_lt cert131
          cert104 (@BoundCore.lt_of_dom (@s) cert130 cert100 cert111)));
        let +zeta cert138 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 21000) (nat_lit 0) (nat_lit 19));
        let +zeta cert139 := (@BoundCore.v (@s) cert138);
        let +zeta cert148 := (@BoundCore.R_add (@s) true cert45 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit 21000)
          (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true cert37 cert37 cert102 (nat_lit 1)
          (nat_lit 1) cert106 cert106) (@BoundCore.R_trans true (nat_lit 1) cert131 cert103 cert133 (@_root_.Nat.le_of_lt
          cert131 cert103 (@BoundCore.lt_of_dom (@s) cert130 cert102 cert111))));
        let +zeta cert151 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5));
        let +zeta cert152 := (@BoundCore.v (@s) cert151);
        let +zeta cert154 := (@BoundCore.R_of_eq true (nat_lit 5) cert152 (@BoundCore.v_lit (@s) (nat_lit 5)));
        let +zeta cert168 := (@BoundCore.R_trans true (nat_lit 5) cert152 cert104 cert154 (@_root_.Nat.le_of_lt cert152
          cert104 (@BoundCore.lt_of_dom (@s) cert151 cert100 cert111)));
        let +zeta cert183 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert184 := (@BoundCore.v (@s) cert183);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert62 (nat_lit 5)) cert70
          cert72 (@BoundCore.R_add (@s) true cert62 (nat_lit 5) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (@BoundCore.R_mul (@s) true (nat_lit 3) cert61 cert78
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 2)) cert85 (@BoundCore.R_add (@s) true cert33 cert60 cert86 (nat_lit 1) (nat_lit 1)
          (@BoundCore.R_of_eq true cert33 cert87 (@BoundCore.v_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
          (@BoundCore.R_trans true cert60 cert95 cert87 (@BoundCore.R_add (@s) true cert59 (nat_lit 5) (@BoundCore.G.mk
          (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 60)) (nat_lit 60) (nat_lit 1) (@BoundCore.R_mul (@s) true (nat_lit 3) cert58 cert78
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 20)) cert85 (@BoundCore.R_add (@s) true cert37 cert57 cert100 (nat_lit 1) (nat_lit 19)
          cert114 (@BoundCore.R_add (@s) true cert56 (nat_lit 5) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 18)) (nat_lit 18) (nat_lit 1) (@BoundCore.R_mul (@s) true (nat_lit 3) cert55 cert78
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 6)) cert85 (@BoundCore.R_add (@s) true (@Recut.fuel (@s)) cert54 cert100 (nat_lit 1)
          (nat_lit 5) cert124 (@BoundCore.R_add (@s) true cert53 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (@BoundCore.R_add (@s) true cert44 cert52 (@BoundCore.G.mk
          (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (@BoundCore.R_add (@s) true cert40 (nat_lit 1) (@BoundCore.G.mk
          (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true (@Recut.fuel (@s)) cert37 cert100
          (nat_lit 1) (nat_lit 1) cert124 cert114) cert136) (@BoundCore.R_trans true cert52 cert139 cert104
          (@BoundCore.R_add (@s) true cert48 (nat_lit 5) (@BoundCore.G.mk (nat_lit 0) (nat_lit 21000) (nat_lit 0) (nat_lit
          18)) (nat_lit 18) (nat_lit 1) (@BoundCore.R_mul (@s) true (nat_lit 3) cert47 cert78 (@BoundCore.G.mk (nat_lit 0)
          (nat_lit 21000) (nat_lit 0) (nat_lit 6)) cert85 (@BoundCore.R_add (@s) true cert46 cert46 (@BoundCore.G.mk
          (nat_lit 0) (nat_lit 21000) (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 3) cert148 cert148))
          (@BoundCore.R_trans true (nat_lit 5) cert152 cert103 cert154 (@_root_.Nat.le_of_lt cert152 cert103
          (@BoundCore.lt_of_dom (@s) cert151 cert102 cert111)))) (@_root_.Nat.le_of_lt cert139 cert104
          (@BoundCore.lt_of_dom (@s) cert138 cert100 cert111)))) cert136))) cert168))) cert168) (@_root_.Nat.le_of_lt
          cert95 cert87 (@BoundCore.lt_of_dom (@s) cert94 cert86 cert111))))) (@BoundCore.R_trans true (nat_lit 5) cert152
          cert87 cert154 (@_root_.Nat.le_of_lt cert152 cert87 (@BoundCore.lt_of_dom (@s) cert151 cert86 cert111))))
          (@_root_.Nat.le_trans cert70 cert184 cert72 (@_root_.Nat.le_of_lt cert70 cert184 (@BoundCore.lt_of_dom (@s)
          cert69 cert183 cert111)) (@BoundCore.R_of_eq false (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ
          (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 600))) cert184
          (@BoundCore.v_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

private theorem threshold_easy :
    Bit (w s) E.coordCodec.src (budget s) E.output.threshold := by
  exact (((A.data.threshold_easy.widen widen).sumElim (.const (k := 0) _)).sumElim
    ((Bit.const (k := 0) _).sumElim
      ((Bit.const (k := 0) _).sumElim (.const (k := 0) _)))).mono (by exact (
          let +zeta cert15 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@Recut.fuel (@s)) (nat_lit
            0));
          let +zeta cert19 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert15 (nat_lit 1));
          let +zeta cert20 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) (nat_lit 0));
          let +zeta cert21 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert20 (nat_lit 1));
          let +zeta cert22 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) cert21);
          let +zeta cert23 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert22 (nat_lit 1));
          let +zeta cert24 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert19 cert23);
          let +zeta cert30 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 4));
          let +zeta cert31 := (@BoundCore.v (@s) cert30);
          let +zeta cert33 := (@Recut.Stage.budget (@s));
          let +zeta cert40 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert59 := (@BoundCore.v (@s) cert40);
          let +zeta cert64 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
          let +zeta cert65 := (@BoundCore.v (@s) cert64);
          let +zeta cert66 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 0));
          let +zeta cert70 := (@BoundCore.R_of_eq true (nat_lit 0) cert65 (@BoundCore.v_lit (@s) (nat_lit 0)));
          let +zeta cert75 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
          let +zeta cert76 := (@BoundCore.v (@s) cert75);
          let +zeta cert78 := (@BoundCore.R_of_eq true (nat_lit 1) cert76 (@BoundCore.v_lit (@s) (nat_lit 1)));
          let +zeta cert83 := (@_root_.Eq.refl (@_root_.Bool) true);
          let +zeta cert86 := (@BoundCore.R_trans true (nat_lit 1) cert76 cert59 cert78 (@_root_.Nat.le_of_lt cert76 cert59
            (@BoundCore.lt_of_dom (@s) cert75 cert40 cert83)));
          let +zeta cert88 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
          let +zeta cert89 := (@BoundCore.v (@s) cert88);
          let +zeta cert100 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert101 := (@BoundCore.v (@s) cert100);
          (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert24 (nat_lit 1)) cert31
            cert33 (@BoundCore.R_add (@s) true cert24 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (@BoundCore.R_add (@s) true cert19 cert23 (@BoundCore.G.mk
            (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true cert15 (nat_lit 1) cert40 (nat_lit
            1) (nat_lit 1) (@BoundCore.R_add (@s) true (@Recut.fuel (@s)) (nat_lit 0) cert40 (nat_lit 1) (nat_lit 0)
            (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200))) cert59 (@BoundCore.v_B (@s)
            (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
            (@BoundCore.R_trans true (nat_lit 0) cert65 (@BoundCore.v (@s) cert66) cert70 (@BoundCore.le_of_zeros (@s) cert64
            cert66))) cert86) (@BoundCore.R_trans true cert23 cert89 cert59 (@BoundCore.R_add (@s) true cert22 (nat_lit 1)
            cert75 (nat_lit 1) (nat_lit 1) (@BoundCore.R_add (@s) true (nat_lit 0) cert21 cert64 (nat_lit 0) (nat_lit 1)
            cert70 (@BoundCore.R_add (@s) true cert20 (nat_lit 1) cert64 (nat_lit 0) (nat_lit 1) (@BoundCore.R_add (@s) true
            (nat_lit 0) (nat_lit 0) cert64 (nat_lit 0) (nat_lit 0) cert70 cert70) cert78)) cert78) (@_root_.Nat.le_of_lt
            cert89 cert59 (@BoundCore.lt_of_dom (@s) cert88 cert40 cert83)))) cert86) (@_root_.Nat.le_trans cert31 cert101
            cert33 (@_root_.Nat.le_of_lt cert31 cert101 (@BoundCore.lt_of_dom (@s) cert30 cert100 cert83))
            (@BoundCore.R_of_eq false (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 600))) cert101 (@BoundCore.v_B (@s)
            (nat_lit
            1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

private theorem row_fast : E.rowCodec.Fast (w s) (budget s) := by
  have F := ((A.data.key_fast.widen widen).prod E.tile_fast).prod (A.packet_fast.widen widen)
  have h := Easy.id (w := w s) (k := 0) E.rawCodec
  refine (F.subtype (((h.fst.snd.gate_test E.tile_len E.Anchor).not).imp
    (h.snd.eq_const A.blank))).mono ?_
  rw [Nat.mul_zero]; exact (
      let +zeta cert16 := (@Scale.B (@s) (nat_lit 21000));
      let +zeta cert17 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@Recut.fuel (@s)) cert16);
      let +zeta cert21 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert17 (nat_lit 1));
      let +zeta cert37 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 225)));
      let +zeta cert38 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert21 cert37);
      let +zeta cert39 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert38 (nat_lit 1));
      let +zeta cert43 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) (nat_lit 1));
      let +zeta cert44 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert43 (nat_lit 1));
      let +zeta cert54 := (@Recut.Starter.Packet (@s) (@A));
      let +zeta cert56 := (@Recut.Starter.packetCodec (@s) (@A));
      let +zeta cert57 := (@Codec.len cert54 cert56);
      let +zeta cert61 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) (nat_lit 2));
      let +zeta cert62 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert57 cert61);
      let +zeta cert63 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert44 cert62);
      let +zeta cert64 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert63 (nat_lit 1));
      let +zeta cert65 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert39 cert64);
      let +zeta cert71 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 8));
      let +zeta cert72 := (@BoundCore.v (@s) cert71);
      let +zeta cert74 := (@Recut.Stage.budget (@s));
      let +zeta cert80 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3));
      let +zeta cert83 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert86 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3));
      let +zeta cert87 := (@BoundCore.v (@s) cert86);
      let +zeta cert88 := (@BoundCore.v (@s) cert83);
      let +zeta cert90 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert97 := (@BoundCore.v (@s) cert90);
      let +zeta cert101 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 21000) (nat_lit 0) (nat_lit 1));
      let +zeta cert102 := (@BoundCore.v (@s) cert101);
      let +zeta cert109 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert114 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert115 := (@BoundCore.v (@s) cert114);
      let +zeta cert118 := (@BoundCore.R_of_eq true (nat_lit 1) cert115 (@BoundCore.v_lit (@s) (nat_lit 1)));
      let +zeta cert127 := (@BoundCore.R_of_eq true cert37 cert88 (@BoundCore.v_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
      let +zeta cert131 := (@BoundCore.R_trans true (nat_lit 1) cert115 cert88 cert118 (@_root_.Nat.le_of_lt cert115
        cert88 (@BoundCore.lt_of_dom (@s) cert114 cert83 cert109)));
      let +zeta cert133 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
      let +zeta cert134 := (@BoundCore.v (@s) cert133);
      let +zeta cert135 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
      let +zeta cert138 := (@BoundCore.R_of_eq true (nat_lit 0) (@BoundCore.v (@s) cert135) (@BoundCore.v_lit (@s)
        (nat_lit 0)));
      let +zeta cert161 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert162 := (@BoundCore.v (@s) cert161);
      (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert65 (nat_lit 1)) cert72
        cert74 (@BoundCore.R_add (@s) true cert65 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 7)) (nat_lit 7) (nat_lit 1) (@BoundCore.R_add (@s) true cert39 cert64 cert80 (nat_lit 3)
        (nat_lit 4) (@BoundCore.R_add (@s) true cert38 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true cert21 cert37 cert83 (nat_lit 1)
        (nat_lit 1) (@BoundCore.R_trans true cert21 cert87 cert88 (@BoundCore.R_add (@s) true cert17 (nat_lit 1)
        (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true (@Recut.fuel (@s)) cert16 cert90
        (nat_lit 1) (nat_lit 1) (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ
        (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200))) cert97
        (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
        (@BoundCore.R_trans true cert16 cert102 cert97 (@BoundCore.R_of_eq true cert16 cert102 (@BoundCore.v_B (@s)
        (nat_lit 21000))) (@_root_.Nat.le_of_lt cert102 cert97 (@BoundCore.lt_of_dom (@s) cert101 cert90 cert109))))
        (@BoundCore.R_trans true (nat_lit 1) cert115 cert97 cert118 (@_root_.Nat.le_of_lt cert115 cert97
        (@BoundCore.lt_of_dom (@s) cert114 cert90 cert109)))) (@_root_.Nat.le_of_lt cert87 cert88 (@BoundCore.lt_of_dom
        (@s) cert86 cert83 cert109))) cert127) cert131) (@BoundCore.R_add (@s) true cert63 (nat_lit 1) cert80 (nat_lit 3)
        (nat_lit 1) (@BoundCore.R_add (@s) true cert44 cert62 cert83 (nat_lit 1) (nat_lit 2) (@BoundCore.R_trans true
        cert44 cert134 cert88 (@BoundCore.R_add (@s) true cert43 (nat_lit 1) cert114 (nat_lit 1) (nat_lit 1)
        (@BoundCore.R_add (@s) true (nat_lit 0) (nat_lit 1) cert135 (nat_lit 0) (nat_lit 1) cert138 cert118) cert118)
        (@_root_.Nat.le_of_lt cert134 cert88 (@BoundCore.lt_of_dom (@s) cert133 cert83 cert109))) (@BoundCore.R_mul (@s)
        true cert57 cert61 cert83 cert133 (@BoundCore.R_trans true cert57 cert37 cert88 (@Codec.Fast.len_le cert54 cert56
        (@Recut.width (@s)) cert37 (@Recut.Starter.packet_fast (@s) (@A))) cert127) (@BoundCore.R_add (@s) true (nat_lit
        0) (nat_lit 2) cert135 (nat_lit 0) (nat_lit 2) cert138 (@BoundCore.R_of_eq true (nat_lit 2) cert134
        (@BoundCore.v_lit (@s) (nat_lit 2)))))) cert131)) cert131) (@_root_.Nat.le_trans cert72 cert162 cert74
        (@_root_.Nat.le_of_lt cert72 cert162 (@BoundCore.lt_of_dom (@s) cert71 cert161 cert109)) (@BoundCore.R_of_eq
        false (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow
        ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 600))) cert162 (@BoundCore.v_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

private theorem key_easy {k} : A.data.key.Easy (w s) E.rowCodec.src k E.key :=
  (Easy.id E.rowCodec).val.fst.fst

private theorem packet_easy {k} : A.packetCodec.Easy (w s) E.rowCodec.src k E.packet :=
  (Easy.id E.rowCodec).val.snd

private theorem tile_easy : (tiny E.Tile).Easy (w s) E.rowCodec.src 0 E.tile :=
  (Easy.id E.rowCodec).val.fst.snd

private theorem anchor_easy :
    Test (w s) E.rowCodec.src 1 (fun r => E.Anchor (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_test E.tile_len E.Anchor

private theorem any_tile {X : Type} {c : Codec X} (f : E.Tile → X) :
    c.Easy (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_easy (d := c) E.tile_len f

private theorem any_amount (f : E.Tile → ℤ) :
    Digits (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_digits E.tile_len f

/-! ### Gate fees -/

private theorem post_emits :
    A.publicCodec.Emits (w s) E.rowCodec.src (s.B (10^250)) E.post :=
  (Emits.ite E.anchor_easy (A.posting E.packet_easy) (Emits.zero (k := 0))).mono
    (by exact (
        let +zeta cert14 := (@Recut.amountFuel (@s));
        let +zeta cert15 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) cert14);
        let +zeta cert19 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert15 (nat_lit 0));
        let +zeta cert25 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 3));
        let +zeta cert26 := (@BoundCore.v (@s) cert25);
        let +zeta cert43 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 250)));
        let +zeta cert47 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 2));
        let +zeta cert48 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert50 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert51 := (@BoundCore.v (@s) cert50);
        let +zeta cert52 := (@BoundCore.v (@s) cert48);
        let +zeta cert61 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert64 := (@BoundCore.R_trans true (nat_lit 1) cert51 cert52 (@BoundCore.R_of_eq true (nat_lit 1) cert51
          (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert51 cert52 (@BoundCore.lt_of_dom (@s) cert50 cert48
          cert61)));
        let +zeta cert74 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
        let +zeta cert75 := (@BoundCore.v (@s) cert74);
        let +zeta cert76 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 0));
        let +zeta cert86 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert87 := (@BoundCore.v (@s) cert86);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert19 (nat_lit 1)) cert26
          cert43 (@BoundCore.R_add (@s) true cert19 (nat_lit 1) cert47 (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true
          cert15 (nat_lit 0) cert47 (nat_lit 2) (nat_lit 0) (@BoundCore.R_add (@s) true (nat_lit 1) cert14 cert48 (nat_lit
          1) (nat_lit 1) cert64 (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ
          (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 220))) cert52
          (@BoundCore.v_B (@s) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          (@BoundCore.R_trans true (nat_lit 0) cert75 (@BoundCore.v (@s) cert76) (@BoundCore.R_of_eq true (nat_lit 0)
          cert75 (@BoundCore.v_lit (@s) (nat_lit 0))) (@BoundCore.le_of_zeros (@s) cert74 cert76))) cert64)
          (@_root_.Nat.le_trans cert26 cert87 cert43 (@_root_.Nat.le_of_lt cert26 cert87 (@BoundCore.lt_of_dom (@s) cert25
          cert86 cert61)) (@BoundCore.R_of_eq false cert43 cert87 (@BoundCore.v_B (@s) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

private theorem mix_fast (d : E.C.D) {a : ℤ} (ha : |a| ≤ 1) :
    Digits (w s) E.rowCodec.src (s.B (10^300)) (fun r => E.mix r d a) ∧
      ∀ r, (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
  have hm (r : E.Row) : (a * E.post r A.hot).natAbs ≤ 2 ^ s.B (10^260) := by
    have : a.natAbs ≤ 1 := by simpa [← Int.ofNat_le]
    rw [Int.natAbs_mul]
    exact (
        let +zeta cert9 := (@_root_.Int.natAbs (@a));
        let +zeta cert25 := (@Recut.Starter.hot (@s) (@A));
        let +zeta cert27 := (@_root_.Int.natAbs (@Recut.Stage.post (@s) (@A) (@E) (@r) cert25));
        let +zeta cert35 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 2));
        let +zeta cert36 := (@BoundCore.v (@s) cert35);
        let +zeta cert37 := (@_root_.Nat.pow (nat_lit 2) cert36);
        let +zeta cert58 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 260)));
        let +zeta cert59 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert58);
        let +zeta cert62 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 0));
        let +zeta cert64 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
        let +zeta cert65 := (@BoundCore.v (@s) cert64);
        let +zeta cert66 := (@_root_.Nat.pow (nat_lit 2) cert65);
        let +zeta cert67 := (@BoundCore.v (@s) cert62);
        let +zeta cert84 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert100 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 250)));
        let +zeta cert101 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert100 cert100);
        let +zeta cert104 := (@Recut.Stage.Row (@s) (@A) (@E));
        let +zeta cert120 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert123 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert128 := (@BoundCore.R_of_eq true cert100 (@BoundCore.v (@s) cert123) (@BoundCore.v_B (@s) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
        let +zeta cert134 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert135 := (@BoundCore.v (@s) cert134);
        let +zeta cert136 := (@_root_.Nat.pow (nat_lit 2) cert135);
        (@_root_.Nat.le_trans (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert9 cert27) cert37
          cert59 (@BoundCore.L_mul (@s) true cert9 cert27 cert62 (nat_lit 0) (nat_lit 2) (@BoundCore.R_trans true cert9
          cert66 (@_root_.Nat.pow (nat_lit 2) cert67) (@BoundCore.R_trans true cert9 (nat_lit 1) cert66 (@this)
          (@BoundCore.L_lit_hi (@s) (nat_lit 1) (nat_lit 0) cert84)) (@BoundCore.R_two true cert65 cert67
          (@BoundCore.le_of_zeros (@s) cert64 cert62))) (@BoundCore.R_trans true cert27 (@_root_.HPow.hPow ℕ ℕ ℕ
          (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 2)
          cert101) cert37 (@Codec.Emits.bound_two cert104 (@Recut.Starter.Public (@s) (@A)) (@Codec.src cert104
          (@Recut.Stage.rowCodec (@s) (@A) (@E))) (@Recut.Stage.w (@s)) cert100 (@Recut.Starter.publicCodec (@s) (@A))
          (@Recut.Stage.post (@s) (@A) (@E)) (@Recut.Stage.post_emits (@s) (@A) (@E)) (@r) cert25) (@BoundCore.L_pow (@s)
          true (nat_lit 2) cert101 cert120 cert35 (@BoundCore.L_lit_hi (@s) (nat_lit 2) (nat_lit 1) cert84)
          (@BoundCore.R_add (@s) true cert100 cert100 cert123 (nat_lit 1) (nat_lit 1) cert128 cert128))))
          (@_root_.Nat.le_trans cert37 cert136 cert59 (@_root_.Nat.le_of_lt cert37 cert136 (@BoundCore.two_lt cert36
          cert135 (@BoundCore.lt_of_dom (@s) cert35 cert134 cert84))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert58
          cert120 cert134 (@BoundCore.L_lit_lo (@s) (nat_lit 2) (nat_lit 1) cert84) (@BoundCore.R_of_eq false cert58
          cert135 (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
  have hf (t : E.Tile) : (E.fee t d).natAbs ≤ 2 ^ s.B 1 := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_pow]
    exact (E.C.tiny _).charge t.2 d
  have h (r) : (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
    refine (Int.natAbs_add_le ..).trans ?_
    exact (
        let +zeta cert19 := (@Recut.Stage.tile (@s) (@A) (@E) (@r));
        let +zeta cert38 := (@_root_.Int.natAbs (@Recut.Stage.fee (@s) (@A) (@E) cert19 (@d)));
        let +zeta cert50 := (@_root_.Int.natAbs (@_root_.HMul.hMul (@_root_.Int) (@_root_.Int) (@_root_.Int)
          (@_root_.instHMul (@_root_.Int) (@_root_.Int.instMul)) (@a) (@Recut.Stage.post (@s) (@A) (@E) (@r)
          (@Recut.Starter.hot (@s) (@A)))));
        let +zeta cert51 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert38 cert50);
        let +zeta cert58 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 2));
        let +zeta cert59 := (@BoundCore.v (@s) cert58);
        let +zeta cert60 := (@_root_.Nat.pow (nat_lit 2) cert59);
        let +zeta cert79 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 270)));
        let +zeta cert80 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert79);
        let +zeta cert85 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert86 := (@BoundCore.v (@s) cert85);
        let +zeta cert87 := (@_root_.Nat.add cert86 (nat_lit 1));
        let +zeta cert90 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1));
        let +zeta cert91 := (@BoundCore.v (@s) cert90);
        let +zeta cert92 := (@_root_.Nat.pow (nat_lit 2) cert91);
        let +zeta cert93 := (@_root_.Nat.pow (nat_lit 2) cert86);
        let +zeta cert96 := (@Scale.B (@s) (nat_lit 1));
        let +zeta cert114 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert118 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert119 := (@BoundCore.L_lit_hi (@s) (nat_lit 2) (nat_lit 1) cert118);
        let +zeta cert137 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 260)));
        let +zeta cert174 := (@BoundCore.v (@s) cert114);
        let +zeta cert185 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert186 := (@BoundCore.v (@s) cert185);
        let +zeta cert187 := (@_root_.Nat.pow (nat_lit 2) cert186);
        (@_root_.Nat.le_trans cert51 cert60 cert80 (@BoundCore.R_trans true cert51 (@_root_.Nat.pow (nat_lit 2) cert87)
          cert60 (@BoundCore.L_add cert38 cert50 cert86 (@BoundCore.R_trans true cert38 cert92 cert93 (@BoundCore.R_trans
          true cert38 (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert96) cert92 (@hf cert19) (@BoundCore.L_pow (@s) true (nat_lit 2)
          cert96 cert114 cert90 cert119 (@BoundCore.R_of_eq true cert96 cert91 (@BoundCore.v_B (@s) (nat_lit 1)))))
          (@_root_.Nat.le_of_lt cert92 cert93 (@BoundCore.two_lt cert91 cert86 (@BoundCore.lt_of_dom (@s) cert90 cert85
          cert118)))) (@BoundCore.R_trans true cert50 (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 2) cert137) cert93 (@hm (@r)) (@BoundCore.L_pow
          (@s) true (nat_lit 2) cert137 cert114 cert85 cert119 (@BoundCore.R_of_eq true cert137 cert86 (@BoundCore.v_B (@s)
          (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
          (@BoundCore.R_two true cert87 cert59 (@BoundCore.R_add (@s) true cert86 (nat_lit 1) cert85 (nat_lit 1) (nat_lit
          1) (@_root_.Nat.le_refl cert86) (@BoundCore.R_trans true (nat_lit 1) cert174 cert86 (@BoundCore.R_of_eq true
          (nat_lit 1) cert174 (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert174 cert86
          (@BoundCore.lt_of_dom (@s) cert114 cert85 cert118)))))) (@_root_.Nat.le_trans cert60 cert187 cert80
          (@_root_.Nat.le_of_lt cert60 cert187 (@BoundCore.two_lt cert59 cert186 (@BoundCore.lt_of_dom (@s) cert58 cert185
          cert118))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert79 cert114 cert185 (@BoundCore.L_lit_lo (@s) (nat_lit 2)
          (nat_lit 1) cert118) (@BoundCore.R_of_eq false cert79 cert186 (@BoundCore.v_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
  have hp := E.post_emits.eval (Easy.const (k := 0) A.hot)
  refine ⟨((E.any_amount (E.fee · d)).add
    ((Digits.const (k := 0) a).mul hp _ hm) _ h).mono ?_, h⟩
  exact (
      let +zeta cert30 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 270)));
      let +zeta cert34 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert30 (nat_lit 2));
      let +zeta cert42 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 260)));
      let +zeta cert43 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert42 (nat_lit 2));
      let +zeta cert53 := (@Recut.Starter.Public (@s) (@A));
      let +zeta cert55 := (@Recut.Starter.publicCodec (@s) (@A));
      let +zeta cert56 := (@Codec.len cert53 cert55);
      let +zeta cert61 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 250)));
      let +zeta cert62 := (@Codec.Emits.evalCost cert56 cert61 (nat_lit 0));
      let +zeta cert63 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) cert62);
      let +zeta cert67 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 3) cert43);
      let +zeta cert68 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert63 cert67);
      let +zeta cert69 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert43 cert68);
      let +zeta cert70 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) cert69);
      let +zeta cert71 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert70 (nat_lit 2));
      let +zeta cert77 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 32));
      let +zeta cert78 := (@BoundCore.v (@s) cert77);
      let +zeta cert83 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 300)));
      let +zeta cert92 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert94 := (@BoundCore.v (@s) cert92);
      let +zeta cert99 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
      let +zeta cert100 := (@BoundCore.v (@s) cert99);
      let +zeta cert103 := (@BoundCore.R_of_eq true (nat_lit 2) cert100 (@BoundCore.v_lit (@s) (nat_lit 2)));
      let +zeta cert108 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert115 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert117 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert118 := (@BoundCore.v (@s) cert117);
      let +zeta cert119 := (@BoundCore.v (@s) cert115);
      let +zeta cert126 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2));
      let +zeta cert129 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert130 := (@BoundCore.v (@s) cert129);
      let +zeta cert136 := (@BoundCore.R_add (@s) true cert42 (nat_lit 2) cert129 (nat_lit 1) (nat_lit 1)
        (@BoundCore.R_of_eq true cert42 cert130 (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
        (@BoundCore.R_trans true (nat_lit 2) cert100 cert130 cert103 (@_root_.Nat.le_of_lt cert100 cert130
        (@BoundCore.lt_of_dom (@s) cert99 cert129 cert108))));
      let +zeta cert140 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        30000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 12));
      let +zeta cert141 := (@BoundCore.v (@s) cert140);
      let +zeta cert142 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        30000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 0));
      let +zeta cert143 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
      let +zeta cert144 := (@BoundCore.v (@s) cert143);
      let +zeta cert147 := (@BoundCore.R_of_eq true (nat_lit 0) cert144 (@BoundCore.v_lit (@s) (nat_lit 0)));
      let +zeta cert151 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert61 cert61);
      let +zeta cert152 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert151 (nat_lit 2));
      let +zeta cert153 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) cert61);
      let +zeta cert154 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert153 (nat_lit 2));
      let +zeta cert155 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert56 cert154);
      let +zeta cert156 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert155 cert61);
      let +zeta cert157 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert156 (nat_lit 3));
      let +zeta cert160 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert163 := (@BoundCore.v (@s) cert160);
      let +zeta cert165 := (@BoundCore.R_of_eq true cert61 cert163 (@BoundCore.v_B (@s) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
      let +zeta cert170 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2));
      let +zeta cert174 := (@BoundCore.R_trans true (nat_lit 2) cert100 cert163 cert103 (@_root_.Nat.le_of_lt cert100
        cert163 (@BoundCore.lt_of_dom (@s) cert99 cert160 cert108)));
      let +zeta cert179 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert184 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 210)));
      let +zeta cert185 := (@BoundCore.v (@s) cert179);
      let +zeta cert195 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 0));
      let +zeta cert202 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert203 := (@BoundCore.v (@s) cert202);
      let +zeta cert208 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
      let +zeta cert209 := (@BoundCore.v (@s) cert208);
      let +zeta cert211 := (@BoundCore.R_of_eq true (nat_lit 3) cert209 (@BoundCore.v_lit (@s) (nat_lit 3)));
      let +zeta cert232 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert233 := (@BoundCore.v (@s) cert232);
      (@_root_.Nat.le_trans (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert34 cert71) cert78
        cert83 (@BoundCore.R_mul (@s) true cert34 cert71 (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2)) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 16)) (@BoundCore.R_add (@s) true cert30 (nat_lit 2) cert92 (nat_lit 1) (nat_lit 1)
        (@BoundCore.R_of_eq true cert30 cert94 (@BoundCore.v_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
        (@BoundCore.R_trans true (nat_lit 2) cert100 cert94 cert103 (@_root_.Nat.le_of_lt cert100 cert94
        (@BoundCore.lt_of_dom (@s) cert99 cert92 cert108)))) (@BoundCore.R_add (@s) true cert70 (nat_lit 2)
        (@BoundCore.G.mk (nat_lit 0) (nat_lit
        200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 15)) (nat_lit 15) (nat_lit 1) (@BoundCore.R_add (@s) true (nat_lit 1) cert69 cert115
        (nat_lit 1) (nat_lit 14) (@BoundCore.R_trans true (nat_lit 1) cert118 cert119 (@BoundCore.R_of_eq true (nat_lit
        1) cert118 (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert118 cert119 (@BoundCore.lt_of_dom (@s)
        cert117 cert115 cert108))) (@BoundCore.R_mul (@s) true cert43 cert68 cert126 (@BoundCore.G.mk (nat_lit 0)
        (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 7)) cert136 (@BoundCore.R_add (@s) true cert63 cert67 cert129 (nat_lit 1) (nat_lit 6)
        (@BoundCore.R_trans true cert63 cert141 cert130 (@BoundCore.R_add (@s) true (nat_lit 0) cert62 cert142 (nat_lit
        0) (nat_lit 12) (@BoundCore.R_trans true (nat_lit 0) cert144 (@BoundCore.v (@s) cert142) cert147
        (@BoundCore.le_of_zeros (@s) cert143 cert142)) (@BoundCore.R_mul (@s) true cert61 (@_root_.HMul.hMul ℕ ℕ ℕ
        (@_root_.instHMul ℕ (@_root_.instMulNat)) cert152 cert157) cert160 (@BoundCore.G.mk (nat_lit 0) (nat_lit
        20000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 12)) cert165 (@BoundCore.R_mul (@s) true cert152 cert157 (@BoundCore.G.mk (nat_lit 0)
        (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3)) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 4)) (@BoundCore.R_add (@s) true cert151 (nat_lit 2) cert170 (nat_lit 2) (nat_lit 1)
        (@BoundCore.R_add (@s) true cert61 cert61 cert160 (nat_lit 1) (nat_lit 1) cert165 cert165) cert174)
        (@BoundCore.R_add (@s) true cert156 (nat_lit 3) (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (@BoundCore.R_add (@s) true cert155 cert61 (@BoundCore.G.mk
        (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_mul (@s) true cert56 cert154 cert179 cert170
        (@BoundCore.R_trans true cert56 cert184 cert185 (@Codec.Fast.len_le cert53 cert55 (@Recut.width (@s)) cert184
        (@Recut.Starter.public_fast (@s) (@A))) (@BoundCore.R_of_eq true cert184 cert185 (@BoundCore.v_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
        (@BoundCore.R_add (@s) true cert153 (nat_lit 2) cert160 (nat_lit 1) (nat_lit 1) (@BoundCore.R_add (@s) true
        (nat_lit 0) cert61 cert195 (nat_lit 0) (nat_lit 1) (@BoundCore.R_trans true (nat_lit 0) cert144 (@BoundCore.v
        (@s) cert195) cert147 (@BoundCore.le_of_zeros (@s) cert143 cert195)) cert165) cert174)) (@BoundCore.R_trans true
        cert61 cert163 cert203 cert165 (@_root_.Nat.le_of_lt cert163 cert203 (@BoundCore.lt_of_dom (@s) cert160 cert202
        cert108)))) (@BoundCore.R_trans true (nat_lit 3) cert209 cert203 cert211 (@_root_.Nat.le_of_lt cert209 cert203
        (@BoundCore.lt_of_dom (@s) cert208 cert202 cert108))))))) (@_root_.Nat.le_of_lt cert141 cert130
        (@BoundCore.lt_of_dom (@s) cert140 cert129 cert108))) (@BoundCore.R_mul (@s) true (nat_lit 3) cert43 cert208
        cert126 cert211 cert136)))) (@BoundCore.R_trans true (nat_lit 2) cert100 cert119 cert103 (@_root_.Nat.le_of_lt
        cert100 cert119 (@BoundCore.lt_of_dom (@s) cert99 cert115 cert108))))) (@_root_.Nat.le_trans cert78 cert233
        cert83 (@_root_.Nat.le_of_lt cert78 cert233 (@BoundCore.lt_of_dom (@s) cert77 cert232 cert108))
        (@BoundCore.R_of_eq false cert83 cert233 (@BoundCore.v_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

private theorem tax_emits :
    (tiny E.Small).Emits (w s) E.rowCodec.src (s.B (10^300)) E.tax := by
  let := Fintype.ofFinite E.Small
  refine .dense ?_ ?_ ?_
  · rintro (_ | d)
    · exact (E.any_amount (fun t => if E.Anchor t then 1 else 0)).mono (s.B_pos _)
    · exact (E.mix_fast d (E.C.slope d)).1
  · rintro r (_ | d)
    · change (E.unitCharge r).natAbs ≤ _
      unfold unitCharge
      split
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
    · exact ((E.mix_fast d (E.C.slope d)).2 r).trans (by exact (
        let +zeta cert25 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 270)));
        let +zeta cert33 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert34 := (@BoundCore.v (@s) cert33);
        let +zeta cert35 := (@_root_.Nat.pow (nat_lit 2) cert34);
        let +zeta cert40 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 300)));
        let +zeta cert41 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert40);
        let +zeta cert44 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert48 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert56 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert57 := (@BoundCore.v (@s) cert56);
        let +zeta cert58 := (@_root_.Nat.pow (nat_lit 2) cert57);
        (@_root_.Nat.le_trans (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert25) cert35 cert41 (@BoundCore.L_pow (@s) true (nat_lit 2) cert25
          cert44 cert33 (@BoundCore.L_lit_hi (@s) (nat_lit 2) (nat_lit 1) cert48) (@BoundCore.R_of_eq true cert25 cert34
          (@BoundCore.v_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          (@_root_.Nat.le_trans cert35 cert58 cert41 (@_root_.Nat.le_of_lt cert35 cert58 (@BoundCore.two_lt cert34 cert57
          (@BoundCore.lt_of_dom (@s) cert33 cert56 cert48))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert40 cert44 cert56
          (@BoundCore.L_lit_lo (@s) (nat_lit 2) (nat_lit 1) cert48) (@BoundCore.R_of_eq false cert40 cert57 (@BoundCore.v_B
          (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))))
  · rw [← Nat.card_eq_fintype_card]; exact (
      let +zeta cert12 := (@_root_.Nat.card (@Recut.Stage.Small (@s) (@A) (@E)));
      let +zeta cert18 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 2) (nat_lit 0) (nat_lit 1));
      let +zeta cert19 := (@BoundCore.v (@s) cert18);
      let +zeta cert39 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 300)));
      let +zeta cert44 := (@Scale.B (@s) (nat_lit 2));
      let +zeta cert53 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert54 := (@BoundCore.v (@s) cert53);
      (@_root_.Nat.le_trans cert12 cert19 cert39 (@BoundCore.R_trans true cert12 cert44 cert19 (@Recut.Stage.small_card
        (@s) (@A) (@E)) (@BoundCore.R_of_eq true cert44 cert19 (@BoundCore.v_B (@s) (nat_lit 2)))) (@_root_.Nat.le_trans
        cert19 cert54 cert39 (@_root_.Nat.le_of_lt cert19 cert54 (@BoundCore.lt_of_dom (@s) cert18 cert53
        (@_root_.Eq.refl (@_root_.Bool) true))) (@BoundCore.R_of_eq false cert39 cert54 (@BoundCore.v_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

/-! ### Local checks -/

private theorem key_emits :
    A.data.key.Emits (w s) E.rowCodec.src 1 E.perKey := by
  refine .single E.key_easy (E.any_amount E.root) ?_ le_rfl
  intro r
  unfold root
  split <;> decide

private theorem ballot_emits :
    (tiny (Query s)).Emits (w s) E.rowCodec.src (s.B (10^250)) E.ballot := by
  refine .dense ?_ ?_ (by exact (
      let +zeta cert16 := (@_root_.Fintype.card (@Recut.Stage.Query (@s)) (@_root_.instFintypeProd (@_root_.Fin
        (@Recut.tape (@s))) (@_root_.Bool) (@_root_.Fin.fintype (@Recut.tape (@s))) (@_root_.Bool.fintype)));
      let +zeta cert22 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert23 := (@BoundCore.v (@s) cert22);
      let +zeta cert43 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 250)));
      let +zeta cert50 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 240)));
      let +zeta cert59 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert60 := (@BoundCore.v (@s) cert59);
      (@_root_.Nat.le_trans cert16 cert23 cert43 (@BoundCore.R_trans true cert16 cert50 cert23 (@Recut.Stage.query_card
        (@s)) (@BoundCore.R_of_eq true cert50 cert23 (@BoundCore.v_B (@s) (nat_lit
        1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
        (@_root_.Nat.le_trans cert23 cert60 cert43 (@_root_.Nat.le_of_lt cert23 cert60 (@BoundCore.lt_of_dom (@s) cert22
        cert59 (@_root_.Eq.refl (@_root_.Bool) true))) (@BoundCore.R_of_eq false cert43 cert60 (@BoundCore.v_B (@s)
        (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
  · intro q
    have hw := A.word_easy (E.key_easy (k := 0)) E.packet_easy q.1
    let f (p : E.Tile × Bool) :=
      (if E.position p.1 = some q.1 then vote q.2 (E.tileBit p.1) else 0)
        - if E.Anchor p.1 then vote q.2 p.2 else 0
    refine ((E.tile_easy.prod (easy_bool_iff.mpr hw)).gate_digits ?_ f).mono ?_
    · rw [len_prod, len_bool]; exact (
        let +zeta cert16 := (@Recut.Stage.Tile (@s) (@A) (@E));
        let +zeta cert37 := (@Grammar.Compression.D (@s) (@Recut.recutIndex) (nat_lit 10000) (@Recut.Index (@s))
          (@Recut.terminals (@s)) (@Recut.Stage.S (@s) (@A) (@E)) (@Recut.Stage.C (@s) (@A) (@E)));
        let +zeta cert54 := (@Codec.tiny cert16 (@_root_.Finite.instSigma (@Recut.Index (@s)) (@fun (xarg1 : (@Recut.Index
          (@s))) => let +zeta cert24 := (@Recut.terminals (@s) (@xarg1));
        let +zeta cert41 := (@Kit.toKnit cert24 cert37 (@Recut.Stage.kit (@s) (@A) (@E) (@xarg1)));
        (@Knit.R cert24 cert37 cert41)) (@_root_.Finite.of_fintype (@Recut.Index (@s)) (@_root_.Fin.fintype
          (@Recut.packetLimit (@s)))) (@fun (xarg1 : (@Recut.Index (@s))) => let +zeta cert24 := (@Recut.terminals (@s)
          (@xarg1));
        let +zeta cert41 := (@Kit.toKnit cert24 cert37 (@Recut.Stage.kit (@s) (@A) (@E) (@xarg1)));
        (@Knit.finite cert24 cert37 cert41))));
        let +zeta cert55 := (@Codec.len cert16 cert54);
        let +zeta cert65 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 21000) (nat_lit 0) (nat_lit 2));
        let +zeta cert66 := (@BoundCore.v (@s) cert65);
        let +zeta cert73 := (@Recut.Stage.w (@s));
        let +zeta cert74 := (@_root_.Max.max ℕ (@_root_.Nat.instMax) (nat_lit 4) cert73);
        let +zeta cert77 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 21000) (nat_lit 0) (nat_lit 1));
        let +zeta cert82 := (@Scale.B (@s) (nat_lit 21000));
        let +zeta cert83 := (@BoundCore.v (@s) cert77);
        let +zeta cert93 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert94 := (@BoundCore.v (@s) cert93);
        let +zeta cert102 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert108 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1));
        let +zeta cert109 := (@BoundCore.v (@s) cert108);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert55 (nat_lit 1)) cert66
          cert74 (@BoundCore.R_add (@s) true cert55 (nat_lit 1) cert77 (nat_lit 1) (nat_lit 1) (@BoundCore.R_trans true
          cert55 cert82 cert83 (@Codec.Fast.len_le cert16 cert54 cert73 cert82 (@Recut.Stage.tile_fast (@s) (@A) (@E)))
          (@BoundCore.R_of_eq true cert82 cert83 (@BoundCore.v_B (@s) (nat_lit 21000)))) (@BoundCore.R_trans true (nat_lit
          1) cert94 cert83 (@BoundCore.R_of_eq true (nat_lit 1) cert94 (@BoundCore.v_lit (@s) (nat_lit 1)))
          (@_root_.Nat.le_of_lt cert94 cert83 (@BoundCore.lt_of_dom (@s) cert93 cert77 cert102)))) (@_root_.Nat.le_trans
          cert66 cert109 cert74 (@_root_.Nat.le_of_lt cert66 cert109 (@BoundCore.lt_of_dom (@s) cert65 cert108 cert102))
          (@BoundCore.R_trans false cert74 cert73 cert109 (@_root_.Nat.le_max_right (nat_lit 4) cert73) (@BoundCore.R_of_eq
          false (@Scale.B (@s) (nat_lit 30000)) cert109 (@BoundCore.v_B (@s) (nat_lit 30000)))))))
    · rw [Nat.mul_zero]; exact (
        let +zeta cert19 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert20 := (@BoundCore.v (@s) cert19);
        let +zeta cert37 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 250)));
        let +zeta cert40 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
        let +zeta cert50 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert51 := (@BoundCore.v (@s) cert50);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) (nat_lit 1))
          cert20 cert37 (@BoundCore.R_add (@s) true (nat_lit 0) (nat_lit 1) cert40 (nat_lit 0) (nat_lit 1)
          (@BoundCore.R_of_eq true (nat_lit 0) (@BoundCore.v (@s) cert40) (@BoundCore.v_lit (@s) (nat_lit 0)))
          (@BoundCore.R_of_eq true (nat_lit 1) cert20 (@BoundCore.v_lit (@s) (nat_lit 1)))) (@_root_.Nat.le_trans cert20
          cert51 cert37 (@_root_.Nat.le_of_lt cert20 cert51 (@BoundCore.lt_of_dom (@s) cert19 cert50 (@_root_.Eq.refl
          (@_root_.Bool) true))) (@BoundCore.R_of_eq false cert37 cert51 (@BoundCore.v_B (@s) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
  · intro r q
    refine le_trans ?_ (Nat.one_le_pow _ _ (by decide))
    unfold ballot vote
    split_ifs <;> decide

private theorem token_emits :
    ((tiny (Index s)).prod (tiny (Query s))).Emits
      (w s) E.rowCodec.src (s.B (10^250)) E.token := by
  apply (E.ballot_emits.tag ((E.any_tile E.address).mono (s.B_pos _))).congr
  intro r q
  unfold token
  split <;> simp_all

private theorem check_emits :
    E.localCodec.Emits (w s) E.rowCodec.src (s.B (10^260)) E.check := by
  refine ((emits_socketCharge (sock := E.socket ∘ E.tile)
    (fun p => E.any_tile (E.socket · p)) le_rfl).sumElim E.token_emits).mono ?_
  exact (
      let +zeta cert18 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) (nat_lit 1));
      let +zeta cert19 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 4) cert18);
      let +zeta cert38 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 250)));
      let +zeta cert45 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2));
      let +zeta cert46 := (@BoundCore.v (@s) cert45);
      let +zeta cert51 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 260)));
      let +zeta cert54 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert57 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 8));
      let +zeta cert58 := (@BoundCore.v (@s) cert57);
      let +zeta cert59 := (@BoundCore.v (@s) cert54);
      let +zeta cert61 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4));
      let +zeta cert68 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert71 := (@BoundCore.R_of_eq true (nat_lit 1) (@BoundCore.v (@s) cert68) (@BoundCore.v_lit (@s) (nat_lit
        1)));
      let +zeta cert78 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert87 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert88 := (@BoundCore.v (@s) cert87);
      (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert19 cert38) cert46
        cert51 (@BoundCore.R_add (@s) true cert19 cert38 cert54 (nat_lit 1) (nat_lit 1) (@BoundCore.R_trans true cert19
        cert58 cert59 (@BoundCore.R_mul (@s) true (nat_lit 4) cert18 cert61 (@BoundCore.G.mk (nat_lit 0) (nat_lit 0)
        (nat_lit 0) (nat_lit 2)) (@BoundCore.R_of_eq true (nat_lit 4) (@BoundCore.v (@s) cert61) (@BoundCore.v_lit (@s)
        (nat_lit 4))) (@BoundCore.R_add (@s) true (nat_lit 1) (nat_lit 1) cert68 (nat_lit 1) (nat_lit 1) cert71 cert71))
        (@_root_.Nat.le_of_lt cert58 cert59 (@BoundCore.lt_of_dom (@s) cert57 cert54 cert78))) (@BoundCore.R_of_eq true
        cert38 cert59 (@BoundCore.v_B (@s) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
        (@_root_.Nat.le_trans cert46 cert88 cert51 (@_root_.Nat.le_of_lt cert46 cert88 (@BoundCore.lt_of_dom (@s) cert45
        cert87 cert78)) (@BoundCore.R_of_eq false cert51 cert88 (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

private theorem worker_emits :
    ((workerCodec A).prod E.localCodec).Emits (w s) E.rowCodec.src (s.B (10^260)) E.perWorker := by
  apply (E.check_emits.tag (u := E.tag)
    ((E.key_easy.prod (E.any_tile Sigma.fst)).mono (s.B_pos _))).congr
  intro r u
  unfold perWorker
  split <;> simp_all

private theorem charge_emits :
    E.coordCodec.Emits (w s) E.rowCodec.src (budget s) E.output.charge :=
  (E.post_emits.sumElim (E.tax_emits.sumElim (E.key_emits.sumElim E.worker_emits))).mono
    (by exact (
        let +zeta cert26 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 250)));
        let +zeta cert31 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 300)));
        let +zeta cert39 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 260)));
        let +zeta cert40 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) cert39);
        let +zeta cert41 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert31 cert40);
        let +zeta cert48 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 3));
        let +zeta cert49 := (@BoundCore.v (@s) cert48);
        let +zeta cert51 := (@Recut.Stage.budget (@s));
        let +zeta cert54 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert58 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert59 := (@BoundCore.v (@s) cert58);
        let +zeta cert60 := (@BoundCore.v (@s) cert54);
        let +zeta cert69 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert76 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 2));
        let +zeta cert77 := (@BoundCore.v (@s) cert76);
        let +zeta cert78 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert79 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert80 := (@BoundCore.v (@s) cert79);
        let +zeta cert81 := (@BoundCore.v (@s) cert78);
        let +zeta cert97 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert98 := (@BoundCore.v (@s) cert97);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert26 cert41) cert49
          cert51 (@BoundCore.R_add (@s) true cert26 cert41 cert54 (nat_lit 1) (nat_lit 2) (@BoundCore.R_trans true cert26
          cert59 cert60 (@BoundCore.R_of_eq true cert26 cert59 (@BoundCore.v_B (@s) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
          (@_root_.Nat.le_of_lt cert59 cert60 (@BoundCore.lt_of_dom (@s) cert58 cert54 cert69))) (@BoundCore.R_add (@s)
          true cert31 cert40 cert54 (nat_lit 1) (nat_lit 1) (@BoundCore.R_of_eq true cert31 cert60 (@BoundCore.v_B (@s)
          (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
          (@BoundCore.R_trans true cert40 cert77 cert60 (@BoundCore.R_add (@s) true (nat_lit 1) cert39 cert78 (nat_lit 1)
          (nat_lit 1) (@BoundCore.R_trans true (nat_lit 1) cert80 cert81 (@BoundCore.R_of_eq true (nat_lit 1) cert80
          (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert80 cert81 (@BoundCore.lt_of_dom (@s) cert79 cert78
          cert69))) (@BoundCore.R_of_eq true cert39 cert81 (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          (@_root_.Nat.le_of_lt cert77 cert60 (@BoundCore.lt_of_dom (@s) cert76 cert54 cert69))))) (@_root_.Nat.le_trans
          cert49 cert98 cert51 (@_root_.Nat.le_of_lt cert49 cert98 (@BoundCore.lt_of_dom (@s) cert48 cert97 cert69))
          (@BoundCore.R_of_eq false (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 600))) cert98 (@BoundCore.v_B (@s)
          (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

/-! ### Exterior charges -/

private theorem once_emits {X : Type} [Finite X] {c : Codec X} (f : X → ℤ)
    (hf : ∀ x, (f x).natAbs ≤ 2 ^ s.B (10^200))
    (hc : Nat.card X ≤ s.B 2) :
    c.Emits (w s) (Soup.inputCodec s).src (s.B (10^220)) (fun p => once s f p.1) := by
  let := Fintype.ofFinite X
  have h : c.Emits (w s) (Soup.inputCodec s).src (s.B (10^200)) (fun _ => f) :=
    .dense (fun _ => .const _) (fun _ => hf) (by rw [← Nat.card_eq_fintype_card]; exact (
        let +zeta cert4 := (@_root_.Nat.card (@X));
        let +zeta cert12 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 2) (nat_lit 0) (nat_lit 1));
        let +zeta cert13 := (@BoundCore.v (@s) cert12);
        let +zeta cert33 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200)));
        let +zeta cert38 := (@Scale.B (@s) (nat_lit 2));
        let +zeta cert49 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert50 := (@BoundCore.v (@s) cert49);
        (@_root_.Nat.le_trans cert4 cert13 cert33 (@BoundCore.R_trans true cert4 cert38 cert13 (@hc) (@BoundCore.R_of_eq
          true cert38 cert13 (@BoundCore.v_B (@s) (nat_lit 2)))) (@_root_.Nat.le_trans cert13 cert50 cert33
          (@_root_.Nat.le_of_lt cert13 cert50 (@BoundCore.lt_of_dom (@s) cert12 cert49 (@_root_.Eq.refl (@_root_.Bool)
          true))) (@BoundCore.R_of_eq false cert33 cert50 (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
  refine (Emits.ite ((Easy.id (k := 0) _).fst.eq_const _) h (Emits.zero (k := 0))).mono ?_
  rw [len_word, Nat.card_fin]; exact (
      let +zeta cert22 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) (nat_lit 2));
      let +zeta cert23 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (@Scale.L (@s)) cert22);
      let +zeta cert40 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200)));
      let +zeta cert41 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert23 cert40);
      let +zeta cert42 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert41 (nat_lit 0));
      let +zeta cert51 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 3));
      let +zeta cert52 := (@BoundCore.v (@s) cert51);
      let +zeta cert57 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 220)));
      let +zeta cert60 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 2));
      let +zeta cert61 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert64 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2));
      let +zeta cert65 := (@BoundCore.v (@s) cert64);
      let +zeta cert66 := (@BoundCore.v (@s) cert61);
      let +zeta cert68 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
      let +zeta cert69 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
      let +zeta cert78 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
      let +zeta cert79 := (@BoundCore.v (@s) cert78);
      let +zeta cert82 := (@BoundCore.R_of_eq true (nat_lit 0) cert79 (@BoundCore.v_lit (@s) (nat_lit 0)));
      let +zeta cert92 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert99 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 0));
      let +zeta cert105 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert106 := (@BoundCore.v (@s) cert105);
      let +zeta cert114 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert115 := (@BoundCore.v (@s) cert114);
      (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert42 (nat_lit 1)) cert52
        cert57 (@BoundCore.R_add (@s) true cert42 (nat_lit 1) cert60 (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true
        cert41 (nat_lit 0) cert60 (nat_lit 2) (nat_lit 0) (@BoundCore.R_add (@s) true cert23 cert40 cert61 (nat_lit 1)
        (nat_lit 1) (@BoundCore.R_trans true cert23 cert65 cert66 (@BoundCore.R_mul (@s) true (@Scale.L (@s)) cert22
        cert68 cert69 (@BoundCore.R_of_eq true (@Scale.B (@s) (nat_lit 1000000)) (@BoundCore.v (@s) cert68)
        (@BoundCore.v_B (@s) (nat_lit 1000000))) (@BoundCore.R_add (@s) true (nat_lit 0) (nat_lit 2) cert78 (nat_lit 0)
        (nat_lit 2) cert82 (@BoundCore.R_of_eq true (nat_lit 2) (@BoundCore.v (@s) cert69) (@BoundCore.v_lit (@s)
        (nat_lit 2))))) (@_root_.Nat.le_of_lt cert65 cert66 (@BoundCore.lt_of_dom (@s) cert64 cert61 cert92)))
        (@BoundCore.R_of_eq true cert40 cert66 (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
        (@BoundCore.R_trans true (nat_lit 0) cert79 (@BoundCore.v (@s) cert99) cert82 (@BoundCore.le_of_zeros (@s) cert78
        cert99))) (@BoundCore.R_trans true (nat_lit 1) cert106 cert66 (@BoundCore.R_of_eq true (nat_lit 1) cert106
        (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert106 cert66 (@BoundCore.lt_of_dom (@s) cert105
        cert61 cert92)))) (@_root_.Nat.le_trans cert52 cert115 cert57 (@_root_.Nat.le_of_lt cert52 cert115
        (@BoundCore.lt_of_dom (@s) cert51 cert114 cert92)) (@BoundCore.R_of_eq false cert57 cert115 (@BoundCore.v_B (@s)
        (nat_lit
        10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

private theorem ext_emits :
    E.coordCodec.Emits (w s) (Soup.inputCodec s).src (budget s)
      (fun p => E.output.extCharge p.1 p.2) := by
  have hp (x) : (A.offsets x).natAbs ≤ 2 ^ s.B (10^200) := by
    rcases x with (_ | (_ | _))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact (
          let +zeta cert8 := (@Recut.Starter.toSoup (@s) (@A));
          let +zeta cert9 := (@Soup.cap (@s) cert8);
          let +zeta cert16 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2));
          let +zeta cert17 := (@BoundCore.v (@s) cert16);
          let +zeta cert18 := (@_root_.Nat.pow (nat_lit 2) cert17);
          let +zeta cert40 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200)));
          let +zeta cert41 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
            (@_root_.Nat.instMonoid)))) (nat_lit 2) cert40);
          let +zeta cert60 := (@Scale.B (@s) (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@peak)
            (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
            (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 20))));
          let +zeta cert68 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert70 := (@BoundCore.v (@s) cert68);
          let +zeta cert71 := (@_root_.Nat.pow (nat_lit 2) cert70);
          let +zeta cert76 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
            10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000));
          let +zeta cert77 := (@BoundCore.v (@s) cert76);
          let +zeta cert78 := (@_root_.Nat.pow (nat_lit 2) cert77);
          let +zeta cert87 := (@_root_.Eq.refl (@_root_.Bool) true);
          let +zeta cert95 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert96 := (@BoundCore.v (@s) cert95);
          let +zeta cert97 := (@_root_.Nat.pow (nat_lit 2) cert96);
          (@_root_.Nat.le_trans cert9 cert18 cert41 (@BoundCore.R_trans true cert9 (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul
            ℕ (@_root_.instMulNat)) (@Scale.N (@s)) cert60) cert18 (@Soup.SmallA.cap (@s) cert8 (@Recut.Starter.small (@s)
            (@A))) (@BoundCore.L_mul (@s) true (@Scale.N (@s)) cert60 cert68 (nat_lit 1) (nat_lit 1) (@BoundCore.R_of_eq true
            (@Scale.N (@s)) cert71 (@BoundCore.L_N (@s))) (@BoundCore.R_trans true cert60 cert78 cert71 (@BoundCore.R_of_eq
            true cert60 cert78 (@BoundCore.L_B (@s) (nat_lit
            10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000)))
            (@_root_.Nat.le_of_lt cert78 cert71 (@BoundCore.two_lt cert77 cert70 (@BoundCore.lt_of_dom (@s) cert76 cert68
            cert87)))))) (@_root_.Nat.le_trans cert18 cert97 cert41 (@_root_.Nat.le_of_lt cert18 cert97 (@BoundCore.two_lt
            cert17 cert96 (@BoundCore.lt_of_dom (@s) cert16 cert95 cert87))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert40
            (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) cert95 (@BoundCore.L_lit_lo (@s) (nat_lit 2)
            (nat_lit 1) cert87) (@BoundCore.R_of_eq false cert40 cert96 (@BoundCore.v_B (@s) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact (
          let +zeta cert11 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2));
          let +zeta cert12 := (@BoundCore.v (@s) cert11);
          let +zeta cert13 := (@_root_.Nat.pow (nat_lit 2) cert12);
          let +zeta cert35 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200)));
          let +zeta cert36 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
            (@_root_.Nat.instMonoid)))) (nat_lit 2) cert35);
          let +zeta cert42 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert43 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
          let +zeta cert56 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert57 := (@BoundCore.v (@s) cert56);
          let +zeta cert58 := (@_root_.Nat.pow (nat_lit 2) cert57);
          let +zeta cert64 := (@_root_.Eq.refl (@_root_.Bool) true);
          (@_root_.Nat.le_trans (@Scale.D (@s)) cert13 cert36 (@BoundCore.L_pow (@s) true (@Scale.N (@s)) (nat_lit 2) cert42
            cert43 (@BoundCore.R_of_eq true (@Scale.N (@s)) (@_root_.Nat.pow (nat_lit 2) (@BoundCore.v (@s) cert42))
            (@BoundCore.L_N (@s))) (@BoundCore.R_of_eq true (nat_lit 2) (@BoundCore.v (@s) cert43) (@BoundCore.v_lit (@s)
            (nat_lit 2)))) (@_root_.Nat.le_trans cert13 cert58 cert36 (@_root_.Nat.le_of_lt cert13 cert58 (@BoundCore.two_lt
            cert12 cert57 (@BoundCore.lt_of_dom (@s) cert11 cert56 cert64))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert35
            (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) cert56 (@BoundCore.L_lit_lo (@s) (nat_lit 2)
            (nat_lit 1) cert64) (@BoundCore.R_of_eq false cert35 cert57 (@BoundCore.v_B (@s) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
    · exact Nat.zero_le _
  have hd (d) : (E.offset d).natAbs ≤ 2 ^ s.B (10^200) := by
    rw [offset, Int.natAbs_neg]
    cases d with
    | none =>
      rw [Option.elim_none, Int.natAbs_natCast]; exact (
          let +zeta cert12 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3));
          let +zeta cert13 := (@BoundCore.v (@s) cert12);
          let +zeta cert14 := (@_root_.Nat.pow (nat_lit 2) cert13);
          let +zeta cert36 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200)));
          let +zeta cert37 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
            (@_root_.Nat.instMonoid)))) (nat_lit 2) cert36);
          let +zeta cert55 := (@Scale.B (@s) (@_root_.HSub.hSub ℕ ℕ ℕ (@_root_.instHSub ℕ (@_root_.instSubNat)) (@peak)
            (@gap)));
          let +zeta cert58 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert60 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
          let +zeta cert61 := (@BoundCore.v (@s) cert60);
          let +zeta cert62 := (@_root_.Nat.pow (nat_lit 2) cert61);
          let +zeta cert63 := (@BoundCore.v (@s) cert58);
          let +zeta cert64 := (@_root_.Nat.pow (nat_lit 2) cert63);
          let +zeta cert68 := (@_root_.Eq.refl (@_root_.Bool) true);
          let +zeta cert82 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000));
          let +zeta cert83 := (@BoundCore.v (@s) cert82);
          let +zeta cert84 := (@_root_.Nat.pow (nat_lit 2) cert83);
          let +zeta cert95 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert96 := (@BoundCore.v (@s) cert95);
          let +zeta cert97 := (@_root_.Nat.pow (nat_lit 2) cert96);
          (@_root_.Nat.le_trans (@Recut.quota (@s)) cert14 cert37 (@BoundCore.L_mul (@s) true (nat_lit 3) (@_root_.HMul.hMul
            ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (@Scale.N (@s)) cert55) cert58 (nat_lit 1) (nat_lit 2)
            (@BoundCore.R_trans true (nat_lit 3) cert62 cert64 (@BoundCore.L_lit_hi (@s) (nat_lit 3) (nat_lit 2) cert68)
            (@_root_.Nat.le_of_lt cert62 cert64 (@BoundCore.two_lt cert61 cert63 (@BoundCore.lt_of_dom (@s) cert60 cert58
            cert68)))) (@BoundCore.L_mul (@s) true (@Scale.N (@s)) cert55 cert58 (nat_lit 1) (nat_lit 1) (@BoundCore.R_of_eq
            true (@Scale.N (@s)) cert64 (@BoundCore.L_N (@s))) (@BoundCore.R_trans true cert55 cert84 cert64
            (@BoundCore.R_of_eq true cert55 cert84 (@BoundCore.L_B (@s) (nat_lit
            9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
            (@_root_.Nat.le_of_lt cert84 cert64 (@BoundCore.two_lt cert83 cert63 (@BoundCore.lt_of_dom (@s) cert82 cert58
            cert68)))))) (@_root_.Nat.le_trans cert14 cert97 cert37 (@_root_.Nat.le_of_lt cert14 cert97 (@BoundCore.two_lt
            cert13 cert96 (@BoundCore.lt_of_dom (@s) cert12 cert95 cert68))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert36
            (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) cert95 (@BoundCore.L_lit_lo (@s) (nat_lit 2)
            (nat_lit 1) cert68) (@BoundCore.R_of_eq false cert36 cert96 (@BoundCore.v_B (@s) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
    | some d =>
      have h : (E.gate.limit d).natAbs ≤ s.D := by
        rw [← Int.ofNat_le, Int.natCast_natAbs]; exact E.C.limit d
      exact h.trans (by exact (
          let +zeta cert11 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2));
          let +zeta cert12 := (@BoundCore.v (@s) cert11);
          let +zeta cert13 := (@_root_.Nat.pow (nat_lit 2) cert12);
          let +zeta cert35 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200)));
          let +zeta cert36 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
            (@_root_.Nat.instMonoid)))) (nat_lit 2) cert35);
          let +zeta cert42 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert43 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
          let +zeta cert56 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert57 := (@BoundCore.v (@s) cert56);
          let +zeta cert58 := (@_root_.Nat.pow (nat_lit 2) cert57);
          let +zeta cert64 := (@_root_.Eq.refl (@_root_.Bool) true);
          (@_root_.Nat.le_trans (@Scale.D (@s)) cert13 cert36 (@BoundCore.L_pow (@s) true (@Scale.N (@s)) (nat_lit 2) cert42
            cert43 (@BoundCore.R_of_eq true (@Scale.N (@s)) (@_root_.Nat.pow (nat_lit 2) (@BoundCore.v (@s) cert42))
            (@BoundCore.L_N (@s))) (@BoundCore.R_of_eq true (nat_lit 2) (@BoundCore.v (@s) cert43) (@BoundCore.v_lit (@s)
            (nat_lit 2)))) (@_root_.Nat.le_trans cert13 cert58 cert36 (@_root_.Nat.le_of_lt cert13 cert58 (@BoundCore.two_lt
            cert12 cert57 (@BoundCore.lt_of_dom (@s) cert11 cert56 cert64))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert35
            (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) cert56 (@BoundCore.L_lit_lo (@s) (nat_lit 2)
            (nat_lit 1) cert64) (@BoundCore.R_of_eq false cert35 cert57 (@BoundCore.v_B (@s) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))))
  have hc : Nat.card Extra ≤ s.B 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_bool]
    exact (
        let +zeta cert21 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
        let +zeta cert22 := (@BoundCore.v (@s) cert21);
        let +zeta cert24 := (@Scale.B (@s) (nat_lit 2));
        let +zeta cert27 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
        let +zeta cert38 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 2) (nat_lit 0) (nat_lit 1));
        let +zeta cert39 := (@BoundCore.v (@s) cert38);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 2) (nat_lit 1))
          cert22 cert24 (@BoundCore.R_add (@s) true (nat_lit 2) (nat_lit 1) cert27 (nat_lit 2) (nat_lit 1)
          (@BoundCore.R_of_eq true (nat_lit 2) (@BoundCore.v (@s) cert27) (@BoundCore.v_lit (@s) (nat_lit 2)))
          (@BoundCore.R_of_eq true (nat_lit 1) (@BoundCore.v (@s) (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0)
          (nat_lit 1))) (@BoundCore.v_lit (@s) (nat_lit 1)))) (@_root_.Nat.le_trans cert22 cert39 cert24
          (@_root_.Nat.le_of_lt cert22 cert39 (@BoundCore.lt_of_dom (@s) cert21 cert38 (@_root_.Eq.refl (@_root_.Bool)
          true))) (@BoundCore.R_of_eq false cert24 cert39 (@BoundCore.v_B (@s) (nat_lit 2))))))
  exact (((A.data.ext_emits.widen widen).sumElim (once_emits _ hp hc)).sumElim
    ((once_emits _ hd E.small_card).sumElim (Emits.zero (k := 0)))).mono
    (by exact (
        let +zeta cert28 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 220)));
        let +zeta cert29 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@Recut.fuel (@s)) cert28);
        let +zeta cert33 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert28 (nat_lit 0));
        let +zeta cert39 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 3));
        let +zeta cert40 := (@BoundCore.v (@s) cert39);
        let +zeta cert42 := (@Recut.Stage.budget (@s));
        let +zeta cert48 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert51 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert52 := (@BoundCore.v (@s) cert51);
        let +zeta cert53 := (@BoundCore.v (@s) cert48);
        let +zeta cert67 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert72 := (@BoundCore.R_of_eq true cert28 cert53 (@BoundCore.v_B (@s) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)));
        let +zeta cert74 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
        let +zeta cert75 := (@BoundCore.v (@s) cert74);
        let +zeta cert76 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 0));
        let +zeta cert87 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert88 := (@BoundCore.v (@s) cert87);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert29 cert33) cert40
          cert42 (@BoundCore.R_add (@s) true cert29 cert33 (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true (@Recut.fuel (@s)) cert28 cert48
          (nat_lit 1) (nat_lit 1) (@BoundCore.R_trans true (@Recut.fuel (@s)) cert52 cert53 (@BoundCore.R_of_eq true
          (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200))) cert52 (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
          (@_root_.Nat.le_of_lt cert52 cert53 (@BoundCore.lt_of_dom (@s) cert51 cert48 cert67))) cert72) (@BoundCore.R_add
          (@s) true cert28 (nat_lit 0) cert48 (nat_lit 1) (nat_lit 0) cert72 (@BoundCore.R_trans true (nat_lit 0) cert75
          (@BoundCore.v (@s) cert76) (@BoundCore.R_of_eq true (nat_lit 0) cert75 (@BoundCore.v_lit (@s) (nat_lit 0)))
          (@BoundCore.le_of_zeros (@s) cert74 cert76)))) (@_root_.Nat.le_trans cert40 cert88 cert42 (@_root_.Nat.le_of_lt
          cert40 cert88 (@BoundCore.lt_of_dom (@s) cert39 cert87 cert67)) (@BoundCore.R_of_eq false (@Scale.B (@s)
          (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 600))) cert88 (@BoundCore.v_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

theorem fast : E.output.FastB := by
  obtain ⟨he, hs⟩ := E.mix_fast E.gate.τ (a := 1) (by decide)
  exact ⟨{
    row := E.rowCodec
    key := A.data.key
    coord := E.coordCodec
    row_fast := E.row_fast
    key_fast := (A.data.key_fast.widen widen).mono (by exact (
        let +zeta cert10 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert11 := (@BoundCore.v (@s) cert10);
        let +zeta cert31 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 600)));
        let +zeta cert43 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert44 := (@BoundCore.v (@s) cert43);
        (@_root_.Nat.le_trans (@Recut.fuel (@s)) cert11 cert31 (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ
          ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10)
          (nat_lit 200))) cert11 (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
          (@_root_.Nat.le_trans cert11 cert44 cert31 (@_root_.Nat.le_of_lt cert11 cert44 (@BoundCore.lt_of_dom (@s) cert10
          cert43 (@_root_.Eq.refl (@_root_.Bool) true))) (@BoundCore.R_of_eq false cert31 cert44 (@BoundCore.v_B (@s)
          (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
    coord_fast := E.coord_fast
    key_easy := E.key_easy
    threshold_easy := E.threshold_easy
    weight_easy := (E.any_amount E.score).mono (s.B_pos _)
    exp_small r := (hs r).trans (by exact (
        let +zeta cert25 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 270)));
        let +zeta cert33 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert34 := (@BoundCore.v (@s) cert33);
        let +zeta cert35 := (@_root_.Nat.pow (nat_lit 2) cert34);
        let +zeta cert40 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 600)));
        let +zeta cert41 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert40);
        let +zeta cert44 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert48 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert56 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert57 := (@BoundCore.v (@s) cert56);
        let +zeta cert58 := (@_root_.Nat.pow (nat_lit 2) cert57);
        (@_root_.Nat.le_trans (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert25) cert35 cert41 (@BoundCore.L_pow (@s) true (nat_lit 2) cert25
          cert44 cert33 (@BoundCore.L_lit_hi (@s) (nat_lit 2) (nat_lit 1) cert48) (@BoundCore.R_of_eq true cert25 cert34
          (@BoundCore.v_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          (@_root_.Nat.le_trans cert35 cert58 cert41 (@_root_.Nat.le_of_lt cert35 cert58 (@BoundCore.two_lt cert34 cert57
          (@BoundCore.lt_of_dom (@s) cert33 cert56 cert48))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert40 cert44 cert56
          (@BoundCore.L_lit_lo (@s) (nat_lit 2) (nat_lit 1) cert48) (@BoundCore.R_of_eq false cert40 cert57 (@BoundCore.v_B
          (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))))
    exp_easy := he.mono (by exact (
        let +zeta cert22 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 300)));
        let +zeta cert28 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert29 := (@BoundCore.v (@s) cert28);
        let +zeta cert34 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 600)));
        let +zeta cert41 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert42 := (@BoundCore.v (@s) cert41);
        (@_root_.Nat.le_trans cert22 cert29 cert34 (@BoundCore.R_of_eq true cert22 cert29 (@BoundCore.v_B (@s) (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
          (@_root_.Nat.le_trans cert29 cert42 cert34 (@_root_.Nat.le_of_lt cert29 cert42 (@BoundCore.lt_of_dom (@s) cert28
          cert41 (@_root_.Eq.refl (@_root_.Bool) true))) (@BoundCore.R_of_eq false cert34 cert42 (@BoundCore.v_B (@s)
          (nat_lit
          1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
    charge_emits := E.charge_emits
    ext_emits := E.ext_emits
  }⟩

end Stage

/-- Second cut completed. -/
theorem assemblyStep : CompressionImpliesPhaseB := by
  intro h
  obtain ⟨T, hT⟩ := Stage.obtain_stage h
  refine ⟨T, ?_⟩
  rintro s hs A small ⟨f⟩
  obtain ⟨E⟩ := hT s hs ⟨A, small, f⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
