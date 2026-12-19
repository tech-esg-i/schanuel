module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseASpeed
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseABus
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCodec
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

-- MathDB adaptation. Explicit proofs below replace the upstream tactic calls.
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
/-!
# Local descriptions after wiring the kits

Small kits give fast looms (no knowledge of the internal construction
of the kits needed). We check local operations on bits:

* Any function of O(1) tile records can be done by table lookup.
* Headers are longer; the preamble test is a conjunction over positions.
* For linkage across a cable we also check the correct neighboring pid.
  It's fine to try all *axes*, not all *slots*. The raw slot index doesn't
  actually have to be extracted.
* Arithmetic on clipping parameters only needs modest bit budgets.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Bus

variable {s : Scale}

/-- The required Kit size bounds. -/
structure Small (B : Bus s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^(s.B 200)
  charge (r : B.kit.R) (d : B.D) : |B.kit.charge r d| ≤ 2^(s.B 1)
  slope (d : B.D) : |B.gate.slope d| ≤ 1
  limit (d : B.D) : |B.gate.limit d| ≤ s.D

variable {B : Bus s}

open Codec

set_option exponentiation.threshold 6000

abbrev recordCodec (B : Bus s) : Codec B.Record :=
  s.headerCodec.prod (tiny _)

namespace Small

local notation "W" => s.mesoWidth
local notation "K" => s.loomBudget
local notation "Q" => s.B (10^9)
local notation "R" => s.B (10^10)
local notation "Z" => s.B (10^12)

theorem tile_len (h : B.Small) : (tiny B.kit.R).len ≤ s.B 200 := by
  rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
  exact h.rows

theorem narrow (h : B.Small) : (tiny B.kit.R).len ≤ max 4 W :=
  le_trans (by exact (
      let +zeta cert15 := (@Kit.toKnit (@Scale.arity (@s)) (@Bus.D (@s) (@B)) (@Bus.kit (@s) (@B)));
      let +zeta cert16 := (@Knit.R (@Scale.arity (@s)) (@Bus.D (@s) (@B)) cert15);
      let +zeta cert21 := (@Codec.len cert16 (@Codec.tiny cert16 (@Knit.finite (@Scale.arity (@s)) (@Bus.D (@s) (@B))
        cert15)));
      let +zeta cert27 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 200) (nat_lit 0) (nat_lit 1));
      let +zeta cert28 := (@BoundCore.v (@s) cert27);
      let +zeta cert30 := (@Scale.mesoWidth (@s));
      let +zeta cert39 := (@Scale.B (@s) (nat_lit 200));
      let +zeta cert51 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000) (nat_lit 0) (nat_lit 1));
      let +zeta cert52 := (@BoundCore.v (@s) cert51);
      (@_root_.Nat.le_trans cert21 cert28 cert30 (@BoundCore.R_trans true cert21 cert39 cert28 (@Bus.Small.tile_len (@s)
        (@B) (@h)) (@BoundCore.R_of_eq true cert39 cert28 (@BoundCore.v_B (@s) (nat_lit 200)))) (@_root_.Nat.le_trans
        cert28 cert52 cert30 (@_root_.Nat.le_of_lt cert28 cert52 (@BoundCore.lt_of_dom (@s) cert27 cert51
        (@_root_.Eq.refl (@_root_.Bool) true))) (@BoundCore.R_of_eq false (@Scale.B (@s) (nat_lit 1000)) cert52
        (@BoundCore.v_B (@s) (nat_lit 1000))))))) (le_max_right _ W)

variable {σ : Type} {S : Signals σ}

theorem preamble (h : B.Small) {r : σ → B.Record} (hr : B.recordCodec.Easy W S 0 r) :
    Test W S Q (fun x => B.Preamble (r x)) := by
  have first (a) : Bit W S 0 (fun x => s.headerBit (r x).1 a) := hr.fst _
  let check (a) := (hr.snd.gate_test h.narrow (fun t => B.kit.terminal t = some (s.early a))).imp
    ((hr.snd.gate h.narrow B.kit.bit).eq (first a))
  have hl : s.headerLen ≤ 3*s.L+2 := s.header_len
  exact (Test.all check).mono (by
    rw [Nat.card_fin, Nat.mul_zero]
    exact (
        let +zeta cert9 := (@Scale.headerLen (@s));
        let +zeta cert22 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) (nat_lit 1));
        let +zeta cert23 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert22 (nat_lit 0));
        let +zeta cert24 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert23 (nat_lit 1));
        let +zeta cert25 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert22 cert24);
        let +zeta cert26 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert25 (nat_lit 1));
        let +zeta cert27 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert26 (nat_lit 1));
        let +zeta cert33 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 20));
        let +zeta cert34 := (@BoundCore.v (@s) cert33);
        let +zeta cert51 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 9)));
        let +zeta cert55 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 4));
        let +zeta cert64 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 3) (@Scale.L (@s)));
        let +zeta cert76 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
        let +zeta cert77 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert86 := (@BoundCore.v (@s) cert77);
        let +zeta cert91 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
        let +zeta cert92 := (@BoundCore.v (@s) cert91);
        let +zeta cert99 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert106 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert107 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
        let +zeta cert110 := (@BoundCore.R_of_eq true (nat_lit 0) (@BoundCore.v (@s) cert107) (@BoundCore.v_lit (@s)
          (nat_lit 0)));
        let +zeta cert113 := (@BoundCore.R_of_eq true (nat_lit 1) (@BoundCore.v (@s) cert106) (@BoundCore.v_lit (@s)
          (nat_lit 1)));
        let +zeta cert114 := (@BoundCore.R_add (@s) true (nat_lit 0) (nat_lit 1) cert107 (nat_lit 0) (nat_lit 1) cert110
          cert113);
        let +zeta cert122 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert123 := (@BoundCore.v (@s) cert122);
        (@_root_.Nat.le_trans (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert9 cert27) cert34
          cert51 (@BoundCore.R_mul (@s) true cert9 cert27 cert55 (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0)
          (nat_lit 5)) (@BoundCore.R_trans true cert9 (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat))
          cert64 (nat_lit 2)) (@BoundCore.v (@s) cert55) (@hl) (@BoundCore.R_add (@s) true cert64 (nat_lit 2)
          (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (@BoundCore.R_mul
          (@s) true (nat_lit 3) (@Scale.L (@s)) cert76 cert77 (@BoundCore.R_of_eq true (nat_lit 3) (@BoundCore.v (@s)
          cert76) (@BoundCore.v_lit (@s) (nat_lit 3))) (@BoundCore.R_of_eq true (@Scale.B (@s) (nat_lit 1000000)) cert86
          (@BoundCore.v_B (@s) (nat_lit 1000000)))) (@BoundCore.R_trans true (nat_lit 2) cert92 cert86 (@BoundCore.R_of_eq
          true (nat_lit 2) cert92 (@BoundCore.v_lit (@s) (nat_lit 2))) (@_root_.Nat.le_of_lt cert92 cert86
          (@BoundCore.lt_of_dom (@s) cert91 cert77 cert99))))) (@BoundCore.R_add (@s) true cert26 (nat_lit 1)
          (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (@BoundCore.R_add (@s)
          true cert25 (nat_lit 1) cert76 (nat_lit 3) (nat_lit 1) (@BoundCore.R_add (@s) true cert22 cert24 cert106 (nat_lit
          1) (nat_lit 2) cert114 (@BoundCore.R_add (@s) true cert23 (nat_lit 1) cert106 (nat_lit 1) (nat_lit 1)
          (@BoundCore.R_add (@s) true cert22 (nat_lit 0) cert106 (nat_lit 1) (nat_lit 0) cert114 cert110) cert113))
          cert113) cert113)) (@_root_.Nat.le_trans cert34 cert123 cert51 (@_root_.Nat.le_of_lt cert34 cert123
          (@BoundCore.lt_of_dom (@s) cert33 cert122 cert99)) (@BoundCore.R_of_eq false cert51 cert123 (@BoundCore.v_B (@s)
          (nat_lit 1000000000)))))))

theorem link (h : B.Small) {d d' : σ → Dart B.Record}
    (hd : (B.recordCodec.prod port).Easy W S 0 d)
    (hd' : (B.recordCodec.prod port).Easy W S 0 d') :
    Test W S R (fun x => B.Linked (d x) (d' x)) := by
  have tiles := (hd.fst.snd.prod hd.snd).prod (hd'.fst.snd.prod hd'.snd)
  have hr := hd.fst.fst
  have hr' := hd'.fst.fst
  have gate (p : Dart B.kit.R × Dart B.kit.R → Prop) :
      Test W S 1 (fun x => p (B.forget (d x), B.forget (d' x))) :=
    (tiles.gate_test (by
      apply le_trans _ (le_max_right _ _)
      simp only [len_prod, len_port]
      change (tiny B.kit.R).len + 2 + ((tiny B.kit.R).len + 2) ≤ W
      exact (
          let +zeta cert20 := (@Kit.toKnit (@Scale.arity (@s)) (@Bus.D (@s) (@B)) (@Bus.kit (@s) (@B)));
          let +zeta cert21 := (@Knit.R (@Scale.arity (@s)) (@Bus.D (@s) (@B)) cert20);
          let +zeta cert26 := (@Codec.len cert21 (@Codec.tiny cert21 (@Knit.finite (@Scale.arity (@s)) (@Bus.D (@s) (@B))
            cert20)));
          let +zeta cert32 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert26 (nat_lit 2));
          let +zeta cert39 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 200) (nat_lit 0) (nat_lit 4));
          let +zeta cert40 := (@BoundCore.v (@s) cert39);
          let +zeta cert42 := (@Scale.mesoWidth (@s));
          let +zeta cert47 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 200) (nat_lit 0) (nat_lit 1));
          let +zeta cert52 := (@Scale.B (@s) (nat_lit 200));
          let +zeta cert53 := (@BoundCore.v (@s) cert47);
          let +zeta cert64 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
          let +zeta cert65 := (@BoundCore.v (@s) cert64);
          let +zeta cert73 := (@_root_.Eq.refl (@_root_.Bool) true);
          let +zeta cert77 := (@BoundCore.R_add (@s) true cert26 (nat_lit 2) cert47 (nat_lit 1) (nat_lit 1)
            (@BoundCore.R_trans true cert26 cert52 cert53 (@Bus.Small.tile_len (@s) (@B) (@h)) (@BoundCore.R_of_eq true
            cert52 cert53 (@BoundCore.v_B (@s) (nat_lit 200)))) (@BoundCore.R_trans true (nat_lit 2) cert65 cert53
            (@BoundCore.R_of_eq true (nat_lit 2) cert65 (@BoundCore.v_lit (@s) (nat_lit 2))) (@_root_.Nat.le_of_lt cert65
            cert53 (@BoundCore.lt_of_dom (@s) cert64 cert47 cert73))));
          let +zeta cert80 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000) (nat_lit 0) (nat_lit 1));
          let +zeta cert81 := (@BoundCore.v (@s) cert80);
          (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert32 cert32) cert40
            cert42 (@BoundCore.R_add (@s) true cert32 cert32 (@BoundCore.G.mk (nat_lit 0) (nat_lit 200) (nat_lit 0) (nat_lit
            2)) (nat_lit 2) (nat_lit 2) cert77 cert77) (@_root_.Nat.le_trans cert40 cert81 cert42 (@_root_.Nat.le_of_lt
            cert40 cert81 (@BoundCore.lt_of_dom (@s) cert39 cert80 cert73)) (@BoundCore.R_of_eq false (@Scale.B (@s) (nat_lit
            1000)) cert81 (@BoundCore.v_B (@s) (nat_lit 1000))))))) p).mono (by simp)
  have outer (i) :=
    (gate (fun a => B.Bridge a.1 a.2 i)).and
      ((hr'.fst.eq (s.easy_neighbor hr.fst i)).and (hr'.snd.snd.eq hr.snd.snd))
  have inner := (gate (fun a => B.Internal a.1 a.2)).and (hr'.eq hr)
  exact (inner.or (Test.ex outer)).mono (by
    rw [Nat.card_fin]
    exact (
        let +zeta cert22 := (@Codec.len (@Scale.Header (@s)) (@Scale.headerCodec (@s)));
        let +zeta cert26 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) (nat_lit 0));
        let +zeta cert30 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert26 (nat_lit 2));
        let +zeta cert31 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert22 cert30);
        let +zeta cert32 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) cert31);
        let +zeta cert33 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert32 (nat_lit 1));
        let +zeta cert40 := (@Codec.len (@Scale.pid (@s)) (@Scale.pidCodec (@s)));
        let +zeta cert41 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) (nat_lit 1));
        let +zeta cert42 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) cert41);
        let +zeta cert43 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert42 (nat_lit 2));
        let +zeta cert44 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert40 cert43);
        let +zeta cert49 := (@Codec.len (@Scale.Pin (@s)) (@Scale.pinCodec (@s)));
        let +zeta cert50 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert49 cert30);
        let +zeta cert51 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert44 cert50);
        let +zeta cert52 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert51 (nat_lit 1));
        let +zeta cert53 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) cert52);
        let +zeta cert54 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert53 (nat_lit 1));
        let +zeta cert55 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert54 (nat_lit 1));
        let +zeta cert56 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (@Scale.L (@s)) cert55);
        let +zeta cert57 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert33 cert56);
        let +zeta cert63 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 15));
        let +zeta cert64 := (@BoundCore.v (@s) cert63);
        let +zeta cert78 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 10)));
        let +zeta cert83 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert87 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 10));
        let +zeta cert88 := (@BoundCore.v (@s) cert87);
        let +zeta cert89 := (@BoundCore.v (@s) cert83);
        let +zeta cert91 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 9));
        let +zeta cert92 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert94 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert95 := (@BoundCore.v (@s) cert94);
        let +zeta cert96 := (@BoundCore.v (@s) cert92);
        let +zeta cert100 := (@BoundCore.R_of_eq true (nat_lit 1) cert95 (@BoundCore.v_lit (@s) (nat_lit 1)));
        let +zeta cert105 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert108 := (@BoundCore.R_trans true (nat_lit 1) cert95 cert96 cert100 (@_root_.Nat.le_of_lt cert95 cert96
          (@BoundCore.lt_of_dom (@s) cert94 cert92 cert105)));
        let +zeta cert111 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 4));
        let +zeta cert112 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
        let +zeta cert116 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 3) (@Scale.L
          (@s)));
        let +zeta cert121 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3));
        let +zeta cert122 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
        let +zeta cert131 := (@BoundCore.R_of_eq true (@Scale.B (@s) (nat_lit 1000000)) cert96 (@BoundCore.v_B (@s)
          (nat_lit 1000000)));
        let +zeta cert133 := (@BoundCore.v (@s) cert112);
        let +zeta cert135 := (@BoundCore.R_of_eq true (nat_lit 2) cert133 (@BoundCore.v_lit (@s) (nat_lit 2)));
        let +zeta cert141 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
        let +zeta cert144 := (@BoundCore.R_of_eq true (nat_lit 0) (@BoundCore.v (@s) cert141) (@BoundCore.v_lit (@s)
          (nat_lit 0)));
        let +zeta cert146 := (@BoundCore.R_add (@s) true cert26 (nat_lit 2) cert141 (nat_lit 0) (nat_lit 2)
          (@BoundCore.R_add (@s) true (nat_lit 0) (nat_lit 0) cert141 (nat_lit 0) (nat_lit 0) cert144 cert144) cert135);
        let +zeta cert169 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 2) (@Scale.L
          (@s)));
        let +zeta cert191 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert192 := (@BoundCore.v (@s) cert191);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert57 (nat_lit 1)) cert64
          cert78 (@BoundCore.R_add (@s) true cert57 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0)
          (nat_lit 14)) (nat_lit 14) (nat_lit 1) (@BoundCore.R_add (@s) true cert33 cert56 cert83 (nat_lit 1) (nat_lit 13)
          (@BoundCore.R_trans true cert33 cert88 cert89 (@BoundCore.R_add (@s) true cert32 (nat_lit 1) cert91 (nat_lit 9)
          (nat_lit 1) (@BoundCore.R_add (@s) true (nat_lit 1) cert31 cert92 (nat_lit 1) (nat_lit 8) cert108
          (@BoundCore.R_mul (@s) true cert22 cert30 cert111 cert112 (@BoundCore.R_trans true cert22 (@_root_.HAdd.hAdd ℕ ℕ
          ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert116 (nat_lit 2)) (@BoundCore.v (@s) cert111) (@Scale.header_len
          (@s)) (@BoundCore.R_add (@s) true cert116 (nat_lit 2) cert121 (nat_lit 3) (nat_lit 1) (@BoundCore.R_mul (@s) true
          (nat_lit 3) (@Scale.L (@s)) cert122 cert92 (@BoundCore.R_of_eq true (nat_lit 3) (@BoundCore.v (@s) cert122)
          (@BoundCore.v_lit (@s) (nat_lit 3))) cert131) (@BoundCore.R_trans true (nat_lit 2) cert133 cert96 cert135
          (@_root_.Nat.le_of_lt cert133 cert96 (@BoundCore.lt_of_dom (@s) cert112 cert92 cert105))))) cert146)) cert108)
          (@_root_.Nat.le_of_lt cert88 cert89 (@BoundCore.lt_of_dom (@s) cert87 cert83 cert105))) (@BoundCore.R_mul (@s)
          true (@Scale.L (@s)) cert55 cert92 (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 13))
          cert131 (@BoundCore.R_add (@s) true cert54 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0)
          (nat_lit 12)) (nat_lit 12) (nat_lit 1) (@BoundCore.R_add (@s) true cert53 (nat_lit 1) (@BoundCore.G.mk (nat_lit
          0) (nat_lit 1000000) (nat_lit 0) (nat_lit 11)) (nat_lit 11) (nat_lit 1) (@BoundCore.R_add (@s) true (nat_lit 1)
          cert52 cert92 (nat_lit 1) (nat_lit 10) cert108 (@BoundCore.R_add (@s) true cert51 (nat_lit 1) cert91 (nat_lit 9)
          (nat_lit 1) (@BoundCore.R_add (@s) true cert44 cert50 cert121 (nat_lit 3) (nat_lit 6) (@BoundCore.R_mul (@s) true
          cert40 cert43 cert92 cert122 (@BoundCore.R_trans true cert40 (@Scale.L (@s)) cert96 (@_root_.Eq.le ℕ
          (@_root_.Nat.instPreorder) cert40 (@Scale.L (@s)) (@Scale.pid_len (@s))) cert131) (@BoundCore.R_add (@s) true
          cert42 (nat_lit 2) cert94 (nat_lit 1) (nat_lit 2) (@BoundCore.R_add (@s) true (nat_lit 0) cert41 cert141 (nat_lit
          0) (nat_lit 1) cert144 (@BoundCore.R_add (@s) true (nat_lit 0) (nat_lit 1) cert141 (nat_lit 0) (nat_lit 1)
          cert144 cert100)) cert135)) (@BoundCore.R_mul (@s) true cert49 cert30 cert121 cert112 (@BoundCore.R_trans true
          cert49 (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert169 (nat_lit 1)) (@BoundCore.v (@s)
          cert121) (@Scale.pin_len (@s)) (@BoundCore.R_add (@s) true cert169 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0)
          (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_mul (@s) true (nat_lit 2)
          (@Scale.L (@s)) cert112 cert92 cert135 cert131) cert108)) cert146)) cert108)) cert108) cert108)))
          (@BoundCore.R_trans true (nat_lit 1) cert95 cert89 cert100 (@_root_.Nat.le_of_lt cert95 cert89
          (@BoundCore.lt_of_dom (@s) cert94 cert83 cert105)))) (@_root_.Nat.le_trans cert64 cert192 cert78
          (@_root_.Nat.le_of_lt cert64 cert192 (@BoundCore.lt_of_dom (@s) cert63 cert191 cert105)) (@BoundCore.R_of_eq
          false cert78 cert192 (@BoundCore.v_B (@s) (nat_lit 10000000000)))))))

theorem test (h : B.Small) :
    Test W B.recordCodec.env.src K B.loom.test := by
  have hr : B.recordCodec.env.Easy W B.recordCodec.env.src 0 id := .id _
  exact ((h.preamble hr.self).and
    (Test.all fun i => h.link (hr.self.prod (.const i)) (hr.nbr i))).mono (by
      rw [Nat.card_fin]; exact (
          let +zeta cert26 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 9)));
          let +zeta cert35 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 10)));
          let +zeta cert39 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert35 (nat_lit 1));
          let +zeta cert40 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 4) cert39);
          let +zeta cert41 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert26 cert40);
          let +zeta cert47 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000) (nat_lit 0) (nat_lit 10));
          let +zeta cert48 := (@BoundCore.v (@s) cert47);
          let +zeta cert50 := (@Scale.loomBudget (@s));
          let +zeta cert54 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert58 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert59 := (@BoundCore.v (@s) cert58);
          let +zeta cert60 := (@BoundCore.v (@s) cert54);
          let +zeta cert69 := (@_root_.Eq.refl (@_root_.Bool) true);
          let +zeta cert74 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4));
          let +zeta cert83 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
          let +zeta cert84 := (@BoundCore.v (@s) cert83);
          let +zeta cert89 := (@BoundCore.R_trans true (nat_lit 1) cert84 cert60 (@BoundCore.R_of_eq true (nat_lit 1) cert84
            (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert84 cert60 (@BoundCore.lt_of_dom (@s) cert83 cert54
            cert69)));
          let +zeta cert95 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert96 := (@BoundCore.v (@s) cert95);
          (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert41 (nat_lit 1)) cert48
            cert50 (@BoundCore.R_add (@s) true cert41 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000) (nat_lit
            0) (nat_lit 9)) (nat_lit 9) (nat_lit 1) (@BoundCore.R_add (@s) true cert26 cert40 cert54 (nat_lit 1) (nat_lit 8)
            (@BoundCore.R_trans true cert26 cert59 cert60 (@BoundCore.R_of_eq true cert26 cert59 (@BoundCore.v_B (@s)
            (nat_lit 1000000000))) (@_root_.Nat.le_of_lt cert59 cert60 (@BoundCore.lt_of_dom (@s) cert58 cert54 cert69)))
            (@BoundCore.R_mul (@s) true (nat_lit 4) cert39 cert74 (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000) (nat_lit
            0) (nat_lit 2)) (@BoundCore.R_of_eq true (nat_lit 4) (@BoundCore.v (@s) cert74) (@BoundCore.v_lit (@s) (nat_lit
            4))) (@BoundCore.R_add (@s) true cert35 (nat_lit 1) cert54 (nat_lit 1) (nat_lit 1) (@BoundCore.R_of_eq true
            cert35 cert60 (@BoundCore.v_B (@s) (nat_lit 10000000000))) cert89))) cert89) (@_root_.Nat.le_trans cert48 cert96
            cert50 (@_root_.Nat.le_of_lt cert48 cert96 (@BoundCore.lt_of_dom (@s) cert47 cert95 cert69)) (@BoundCore.R_of_eq
            false (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow
            ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 20))) cert96 (@BoundCore.v_B (@s) (nat_lit
            100000000000000000000)))))))

theorem pin_bound (i : s.Pin) : (i.val : ℤ).natAbs ≤ s.D := by
  simpa using Nat.le_of_lt_succ i.isLt

theorem step_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D := by
  rw [Int.natAbs_mul, Scale.shift, Int.natAbs_neg]
  have h₁ : (B.gate.slope d).natAbs ≤ 1 := by
    apply Int.ofNat_le.mp; simpa using h.slope d
  exact (Nat.mul_le_mul h₁ (pin_bound i)).trans_eq (Nat.one_mul _)

theorem offset_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.offset i d).natAbs ≤ s.D + s.D := by
  have h₂ : (B.gate.limit d).natAbs ≤ s.D := by
    apply Int.ofNat_le.mp; simpa using h.limit d
  exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (h.step_bound i d) h₂)

theorem charge_tile (h : B.Small) (t : B.kit.R) (d : B.D) :
    (B.kit.charge t d).natAbs ≤ 2^(s.B 1) := by
  have : ((B.kit.charge t d).natAbs : ℤ) ≤ ((2^(s.B 1) : ℕ) : ℤ) := by
    simpa using h.charge t d
  exact Int.ofNat_le.mp this

theorem exp_bound (h : B.Small) (r : B.Record) :
    (B.loom.exp r).natAbs ≤ 2^Q := by
  have hs : (B.bonus s.shift r).natAbs ≤ s.D := by
    rw [bonus]
    split
    · rw [Scale.shift, Int.natAbs_neg]
      exact pin_bound _
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add hs (h.charge_tile ..)).trans (by exact (
        let +zeta cert27 := (@Scale.B (@s) (nat_lit 1));
        let +zeta cert28 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert27);
        let +zeta cert29 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@Scale.D (@s)) cert28);
        let +zeta cert36 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3));
        let +zeta cert37 := (@BoundCore.v (@s) cert36);
        let +zeta cert38 := (@_root_.Nat.pow (nat_lit 2) cert37);
        let +zeta cert46 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 9)));
        let +zeta cert47 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert46);
        let +zeta cert51 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2));
        let +zeta cert52 := (@BoundCore.v (@s) cert51);
        let +zeta cert53 := (@_root_.Nat.add cert52 (nat_lit 1));
        let +zeta cert59 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert60 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
        let +zeta cert62 := (@BoundCore.v (@s) cert59);
        let +zeta cert72 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1));
        let +zeta cert73 := (@BoundCore.v (@s) cert72);
        let +zeta cert74 := (@_root_.Nat.pow (nat_lit 2) cert73);
        let +zeta cert75 := (@_root_.Nat.pow (nat_lit 2) cert52);
        let +zeta cert76 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert80 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert98 := (@BoundCore.v (@s) cert76);
        let +zeta cert108 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert109 := (@BoundCore.v (@s) cert108);
        let +zeta cert110 := (@_root_.Nat.pow (nat_lit 2) cert109);
        (@_root_.Nat.le_trans cert29 cert38 cert47 (@BoundCore.R_trans true cert29 (@_root_.Nat.pow (nat_lit 2) cert53)
          cert38 (@BoundCore.L_add (@Scale.D (@s)) cert28 cert52 (@BoundCore.L_pow (@s) true (@Scale.N (@s)) (nat_lit 2)
          cert59 cert60 (@BoundCore.R_of_eq true (@Scale.N (@s)) (@_root_.Nat.pow (nat_lit 2) cert62) (@BoundCore.L_N
          (@s))) (@BoundCore.R_of_eq true (nat_lit 2) (@BoundCore.v (@s) cert60) (@BoundCore.v_lit (@s) (nat_lit 2))))
          (@BoundCore.R_trans true cert28 cert74 cert75 (@BoundCore.L_pow (@s) true (nat_lit 2) cert27 cert76 cert72
          (@BoundCore.L_lit_hi (@s) (nat_lit 2) (nat_lit 1) cert80) (@BoundCore.R_of_eq true cert27 cert73 (@BoundCore.v_B
          (@s) (nat_lit 1)))) (@_root_.Nat.le_of_lt cert74 cert75 (@BoundCore.two_lt cert73 cert52 (@BoundCore.lt_of_dom
          (@s) cert72 cert51 cert80))))) (@BoundCore.R_two true cert53 cert37 (@BoundCore.R_add (@s) true cert52 (nat_lit
          1) cert51 (nat_lit 2) (nat_lit 1) (@_root_.Nat.le_refl cert52) (@BoundCore.R_trans true (nat_lit 1) cert98 cert62
          (@BoundCore.R_of_eq true (nat_lit 1) cert98 (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert98
          cert62 (@BoundCore.lt_of_dom (@s) cert76 cert59 cert80)))))) (@_root_.Nat.le_trans cert38 cert110 cert47
          (@_root_.Nat.le_of_lt cert38 cert110 (@BoundCore.two_lt cert37 cert109 (@BoundCore.lt_of_dom (@s) cert36 cert108
          cert80))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert46 cert76 cert108 (@BoundCore.L_lit_lo (@s) (nat_lit 2)
          (nat_lit 1) cert80) (@BoundCore.R_of_eq false cert46 cert109 (@BoundCore.v_B (@s) (nat_lit 1000000000)))))))))

theorem charge_bound (h : B.Small) (r : B.Record) (d : B.D) :
    (B.loom.charge r d).natAbs ≤ 2^Q := by
  have hs : (B.bonus B.offset r d).natAbs ≤ s.D+s.D := by
    rw [bonus]
    split
    · exact h.offset_bound ..
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add (h.charge_tile ..) hs).trans (by exact (
        let +zeta cert25 := (@Scale.B (@s) (nat_lit 1));
        let +zeta cert26 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert25);
        let +zeta cert29 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@Scale.D (@s)) (@Scale.D
          (@s)));
        let +zeta cert30 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert26 cert29);
        let +zeta cert37 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 4));
        let +zeta cert38 := (@BoundCore.v (@s) cert37);
        let +zeta cert39 := (@_root_.Nat.pow (nat_lit 2) cert38);
        let +zeta cert47 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 9)));
        let +zeta cert48 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert47);
        let +zeta cert53 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3));
        let +zeta cert54 := (@BoundCore.v (@s) cert53);
        let +zeta cert55 := (@_root_.Nat.add cert54 (nat_lit 1));
        let +zeta cert58 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1));
        let +zeta cert59 := (@BoundCore.v (@s) cert58);
        let +zeta cert60 := (@_root_.Nat.pow (nat_lit 2) cert59);
        let +zeta cert61 := (@_root_.Nat.pow (nat_lit 2) cert54);
        let +zeta cert63 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert67 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert81 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2));
        let +zeta cert82 := (@BoundCore.v (@s) cert81);
        let +zeta cert83 := (@_root_.Nat.add cert82 (nat_lit 1));
        let +zeta cert87 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert88 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
        let +zeta cert89 := (@BoundCore.v (@s) cert87);
        let +zeta cert98 := (@BoundCore.L_pow (@s) true (@Scale.N (@s)) (nat_lit 2) cert87 cert88 (@BoundCore.R_of_eq true
          (@Scale.N (@s)) (@_root_.Nat.pow (nat_lit 2) cert89) (@BoundCore.L_N (@s))) (@BoundCore.R_of_eq true (nat_lit 2)
          (@BoundCore.v (@s) cert88) (@BoundCore.v_lit (@s) (nat_lit 2))));
        let +zeta cert104 := (@BoundCore.v (@s) cert63);
        let +zeta cert109 := (@BoundCore.R_trans true (nat_lit 1) cert104 cert89 (@BoundCore.R_of_eq true (nat_lit 1)
          cert104 (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert104 cert89 (@BoundCore.lt_of_dom (@s)
          cert63 cert87 cert67)));
        let +zeta cert119 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert120 := (@BoundCore.v (@s) cert119);
        let +zeta cert121 := (@_root_.Nat.pow (nat_lit 2) cert120);
        (@_root_.Nat.le_trans cert30 cert39 cert48 (@BoundCore.R_trans true cert30 (@_root_.Nat.pow (nat_lit 2) cert55)
          cert39 (@BoundCore.L_add cert26 cert29 cert54 (@BoundCore.R_trans true cert26 cert60 cert61 (@BoundCore.L_pow
          (@s) true (nat_lit 2) cert25 cert63 cert58 (@BoundCore.L_lit_hi (@s) (nat_lit 2) (nat_lit 1) cert67)
          (@BoundCore.R_of_eq true cert25 cert59 (@BoundCore.v_B (@s) (nat_lit 1)))) (@_root_.Nat.le_of_lt cert60 cert61
          (@BoundCore.two_lt cert59 cert54 (@BoundCore.lt_of_dom (@s) cert58 cert53 cert67)))) (@BoundCore.R_trans true
          cert29 (@_root_.Nat.pow (nat_lit 2) cert83) cert61 (@BoundCore.L_add (@Scale.D (@s)) (@Scale.D (@s)) cert82
          cert98 cert98) (@BoundCore.R_two true cert83 cert54 (@BoundCore.R_add (@s) true cert82 (nat_lit 1) cert81
          (nat_lit 2) (nat_lit 1) (@_root_.Nat.le_refl cert82) cert109)))) (@BoundCore.R_two true cert55 cert38
          (@BoundCore.R_add (@s) true cert54 (nat_lit 1) cert53 (nat_lit 3) (nat_lit 1) (@_root_.Nat.le_refl cert54)
          cert109))) (@_root_.Nat.le_trans cert39 cert121 cert48 (@_root_.Nat.le_of_lt cert39 cert121 (@BoundCore.two_lt
          cert38 cert120 (@BoundCore.lt_of_dom (@s) cert37 cert119 cert67))) (@BoundCore.L_pow (@s) false (nat_lit 2)
          cert47 cert63 cert119 (@BoundCore.L_lit_lo (@s) (nat_lit 2) (nat_lit 1) cert67) (@BoundCore.R_of_eq false cert47
          cert120 (@BoundCore.v_B (@s) (nat_lit 1000000000)))))))))

theorem fast (h : B.Small) : B.loom.Fast B.recordCodec := by
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy W src 0 id := .id _
  have mark : Bit W src 1 (fun t => B.marked t.2) :=
    (r.snd.gate h.narrow B.marked).mono (by rw [Nat.mul_zero])
  have anchor : Test W src Q (fun t => B.marked t.2 ∧ t.1.1 = s.origin) :=
    (mark.test.and (r.fst.fst.eq_const s.origin)).mono (by
      rw [s.pid_len]
      exact (
          let +zeta cert25 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) (nat_lit 2));
          let +zeta cert26 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (@Scale.L (@s)) cert25);
          let +zeta cert27 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) cert26);
          let +zeta cert33 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 4));
          let +zeta cert34 := (@BoundCore.v (@s) cert33);
          let +zeta cert51 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 9)));
          let +zeta cert56 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert58 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
          let +zeta cert59 := (@BoundCore.v (@s) cert58);
          let +zeta cert60 := (@BoundCore.v (@s) cert56);
          let +zeta cert69 := (@_root_.Eq.refl (@_root_.Bool) true);
          let +zeta cert72 := (@BoundCore.R_trans true (nat_lit 1) cert59 cert60 (@BoundCore.R_of_eq true (nat_lit 1) cert59
            (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert59 cert60 (@BoundCore.lt_of_dom (@s) cert58 cert56
            cert69)));
          let +zeta cert74 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
          let +zeta cert81 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
          let +zeta cert93 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert94 := (@BoundCore.v (@s) cert93);
          (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert27 (nat_lit 1)) cert34
            cert51 (@BoundCore.R_add (@s) true cert27 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0)
            (nat_lit 3)) (nat_lit 3) (nat_lit 1) (@BoundCore.R_add (@s) true (nat_lit 1) cert26 cert56 (nat_lit 1) (nat_lit
            2) cert72 (@BoundCore.R_mul (@s) true (@Scale.L (@s)) cert25 cert56 cert74 (@BoundCore.R_of_eq true (@Scale.B
            (@s) (nat_lit 1000000)) cert60 (@BoundCore.v_B (@s) (nat_lit 1000000))) (@BoundCore.R_add (@s) true (nat_lit 0)
            (nat_lit 2) cert81 (nat_lit 0) (nat_lit 2) (@BoundCore.R_of_eq true (nat_lit 0) (@BoundCore.v (@s) cert81)
            (@BoundCore.v_lit (@s) (nat_lit 0))) (@BoundCore.R_of_eq true (nat_lit 2) (@BoundCore.v (@s) cert74)
            (@BoundCore.v_lit (@s) (nat_lit 2)))))) cert72) (@_root_.Nat.le_trans cert34 cert94 cert51 (@_root_.Nat.le_of_lt
            cert34 cert94 (@BoundCore.lt_of_dom (@s) cert33 cert93 cert69)) (@BoundCore.R_of_eq false cert51 cert94
            (@BoundCore.v_B (@s) (nat_lit 1000000000)))))))
  have shift : Digits W src R (fun t => s.shift t.1.2.2) :=
    (r.fst.snd.snd.fin_val.cast.neg Q
      (fun _ => (pin_bound _).trans (by exact (
          let +zeta cert11 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2));
          let +zeta cert12 := (@BoundCore.v (@s) cert11);
          let +zeta cert13 := (@_root_.Nat.pow (nat_lit 2) cert12);
          let +zeta cert35 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 9)));
          let +zeta cert36 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
            (@_root_.Nat.instMonoid)))) (nat_lit 2) cert35);
          let +zeta cert42 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert43 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
          let +zeta cert56 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert57 := (@BoundCore.v (@s) cert56);
          let +zeta cert58 := (@_root_.Nat.pow (nat_lit 2) cert57);
          let +zeta cert64 := (@_root_.Eq.refl (@_root_.Bool) true);
          (@_root_.Nat.le_trans (@Scale.D (@s)) cert13 cert36 (@BoundCore.L_pow (@s) true (@Scale.N (@s)) (nat_lit 2) cert42
            cert43 (@BoundCore.R_of_eq true (@Scale.N (@s)) (@_root_.Nat.pow (nat_lit 2) (@BoundCore.v (@s) cert42))
            (@BoundCore.L_N (@s))) (@BoundCore.R_of_eq true (nat_lit 2) (@BoundCore.v (@s) cert43) (@BoundCore.v_lit (@s)
            (nat_lit 2)))) (@_root_.Nat.le_trans cert13 cert58 cert36 (@_root_.Nat.le_of_lt cert13 cert58 (@BoundCore.two_lt
            cert12 cert57 (@BoundCore.lt_of_dom (@s) cert11 cert56 cert64))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert35
            (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) cert56 (@BoundCore.L_lit_lo (@s) (nat_lit 2)
            (nat_lit 1) cert64) (@BoundCore.R_of_eq false cert35 cert57 (@BoundCore.v_B (@s) (nat_lit 1000000000)))))))))).mono (by exact (
          let +zeta cert30 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 9)));
          let +zeta cert34 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert30 (nat_lit 2));
          let +zeta cert41 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) (nat_lit 3));
          let +zeta cert47 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 6));
          let +zeta cert48 := (@BoundCore.v (@s) cert47);
          let +zeta cert50 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 10)));
          let +zeta cert54 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
          let +zeta cert57 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert59 := (@BoundCore.v (@s) cert57);
          let +zeta cert64 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
          let +zeta cert65 := (@BoundCore.v (@s) cert64);
          let +zeta cert73 := (@_root_.Eq.refl (@_root_.Bool) true);
          let +zeta cert78 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
          let +zeta cert88 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert89 := (@BoundCore.v (@s) cert88);
          (@_root_.Nat.le_trans (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert34 cert41) cert48
            cert50 (@BoundCore.R_mul (@s) true cert34 cert41 (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0)
            (nat_lit 2)) cert54 (@BoundCore.R_add (@s) true cert30 (nat_lit 2) cert57 (nat_lit 1) (nat_lit 1)
            (@BoundCore.R_of_eq true cert30 cert59 (@BoundCore.v_B (@s) (nat_lit 1000000000))) (@BoundCore.R_trans true
            (nat_lit 2) cert65 cert59 (@BoundCore.R_of_eq true (nat_lit 2) cert65 (@BoundCore.v_lit (@s) (nat_lit 2)))
            (@_root_.Nat.le_of_lt cert65 cert59 (@BoundCore.lt_of_dom (@s) cert64 cert57 cert73)))) (@BoundCore.R_add (@s)
            true (nat_lit 0) (nat_lit 3) cert78 (nat_lit 0) (nat_lit 3) (@BoundCore.R_of_eq true (nat_lit 0) (@BoundCore.v
            (@s) cert78) (@BoundCore.v_lit (@s) (nat_lit 0))) (@BoundCore.R_of_eq true (nat_lit 3) (@BoundCore.v (@s) cert54)
            (@BoundCore.v_lit (@s) (nat_lit 3))))) (@_root_.Nat.le_trans cert48 cert89 cert50 (@_root_.Nat.le_of_lt cert48
            cert89 (@BoundCore.lt_of_dom (@s) cert47 cert88 cert73)) (@BoundCore.R_of_eq false cert50 cert89 (@BoundCore.v_B
            (@s) (nat_lit 10000000000)))))))
  have offset (d : B.D) : Digits W src Z (fun t => B.offset t.1.2.2 d) := by
    have a : Digits W src 0 (fun _ => B.gate.slope d) := .const _
    have b : Digits W src 0 (fun _ => B.gate.limit d) := .const _
    have c := a.mul shift Q (fun _ => (h.step_bound _ d).trans (by exact (
        let +zeta cert11 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2));
        let +zeta cert12 := (@BoundCore.v (@s) cert11);
        let +zeta cert13 := (@_root_.Nat.pow (nat_lit 2) cert12);
        let +zeta cert35 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 9)));
        let +zeta cert36 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert35);
        let +zeta cert42 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert43 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
        let +zeta cert56 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert57 := (@BoundCore.v (@s) cert56);
        let +zeta cert58 := (@_root_.Nat.pow (nat_lit 2) cert57);
        let +zeta cert64 := (@_root_.Eq.refl (@_root_.Bool) true);
        (@_root_.Nat.le_trans (@Scale.D (@s)) cert13 cert36 (@BoundCore.L_pow (@s) true (@Scale.N (@s)) (nat_lit 2) cert42
          cert43 (@BoundCore.R_of_eq true (@Scale.N (@s)) (@_root_.Nat.pow (nat_lit 2) (@BoundCore.v (@s) cert42))
          (@BoundCore.L_N (@s))) (@BoundCore.R_of_eq true (nat_lit 2) (@BoundCore.v (@s) cert43) (@BoundCore.v_lit (@s)
          (nat_lit 2)))) (@_root_.Nat.le_trans cert13 cert58 cert36 (@_root_.Nat.le_of_lt cert13 cert58 (@BoundCore.two_lt
          cert12 cert57 (@BoundCore.lt_of_dom (@s) cert11 cert56 cert64))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert35
          (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) cert56 (@BoundCore.L_lit_lo (@s) (nat_lit 2)
          (nat_lit 1) cert64) (@BoundCore.R_of_eq false cert35 cert57 (@BoundCore.v_B (@s) (nat_lit 1000000000)))))))))
    exact (c.sub b Q (fun _ => (h.offset_bound _ d).trans (by exact (
        let +zeta cert10 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@Scale.D (@s)) (@Scale.D
          (@s)));
        let +zeta cert18 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3));
        let +zeta cert19 := (@BoundCore.v (@s) cert18);
        let +zeta cert20 := (@_root_.Nat.pow (nat_lit 2) cert19);
        let +zeta cert41 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 9)));
        let +zeta cert42 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 2) cert41);
        let +zeta cert46 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2));
        let +zeta cert47 := (@BoundCore.v (@s) cert46);
        let +zeta cert49 := (@_root_.Nat.add cert47 (nat_lit 1));
        let +zeta cert55 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert56 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
        let +zeta cert58 := (@BoundCore.v (@s) cert55);
        let +zeta cert67 := (@BoundCore.L_pow (@s) true (@Scale.N (@s)) (nat_lit 2) cert55 cert56 (@BoundCore.R_of_eq true
          (@Scale.N (@s)) (@_root_.Nat.pow (nat_lit 2) cert58) (@BoundCore.L_N (@s))) (@BoundCore.R_of_eq true (nat_lit 2)
          (@BoundCore.v (@s) cert56) (@BoundCore.v_lit (@s) (nat_lit 2))));
        let +zeta cert73 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert74 := (@BoundCore.v (@s) cert73);
        let +zeta cert81 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert89 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert90 := (@BoundCore.v (@s) cert89);
        let +zeta cert91 := (@_root_.Nat.pow (nat_lit 2) cert90);
        (@_root_.Nat.le_trans cert10 cert20 cert42 (@BoundCore.R_trans true cert10 (@_root_.Nat.pow (nat_lit 2) cert49)
          cert20 (@BoundCore.L_add (@Scale.D (@s)) (@Scale.D (@s)) cert47 cert67 cert67) (@BoundCore.R_two true cert49
          cert19 (@BoundCore.R_add (@s) true cert47 (nat_lit 1) cert46 (nat_lit 2) (nat_lit 1) (@_root_.Nat.le_refl cert47)
          (@BoundCore.R_trans true (nat_lit 1) cert74 cert58 (@BoundCore.R_of_eq true (nat_lit 1) cert74 (@BoundCore.v_lit
          (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert74 cert58 (@BoundCore.lt_of_dom (@s) cert73 cert55 cert81))))))
          (@_root_.Nat.le_trans cert20 cert91 cert42 (@_root_.Nat.le_of_lt cert20 cert91 (@BoundCore.two_lt cert19 cert90
          (@BoundCore.lt_of_dom (@s) cert18 cert89 cert81))) (@BoundCore.L_pow (@s) false (nat_lit 2) cert41 cert73 cert89
          (@BoundCore.L_lit_lo (@s) (nat_lit 2) (nat_lit 1) cert81) (@BoundCore.R_of_eq false cert41 cert90 (@BoundCore.v_B
          (@s) (nat_lit 1000000000)))))))))).mono
      (by exact (
          let +zeta cert30 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 9)));
          let +zeta cert34 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert30 (nat_lit 2));
          let +zeta cert39 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 10)));
          let +zeta cert40 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) cert39);
          let +zeta cert44 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 3) cert34);
          let +zeta cert45 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert40 cert44);
          let +zeta cert46 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert34 cert45);
          let +zeta cert47 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert46 (nat_lit 0));
          let +zeta cert48 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert47 (nat_lit 3));
          let +zeta cert53 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 12000000000) (nat_lit 0) (nat_lit 10));
          let +zeta cert54 := (@BoundCore.v (@s) cert53);
          let +zeta cert59 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 12)));
          let +zeta cert63 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 2));
          let +zeta cert69 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert71 := (@BoundCore.v (@s) cert69);
          let +zeta cert76 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
          let +zeta cert77 := (@BoundCore.v (@s) cert76);
          let +zeta cert85 := (@_root_.Eq.refl (@_root_.Bool) true);
          let +zeta cert89 := (@BoundCore.R_add (@s) true cert30 (nat_lit 2) cert69 (nat_lit 1) (nat_lit 1)
            (@BoundCore.R_of_eq true cert30 cert71 (@BoundCore.v_B (@s) (nat_lit 1000000000))) (@BoundCore.R_trans true
            (nat_lit 2) cert77 cert71 (@BoundCore.R_of_eq true (nat_lit 2) cert77 (@BoundCore.v_lit (@s) (nat_lit 2)))
            (@_root_.Nat.le_of_lt cert77 cert71 (@BoundCore.lt_of_dom (@s) cert76 cert69 cert85))));
          let +zeta cert91 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 11000000000) (nat_lit 0) (nat_lit 4));
          let +zeta cert94 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert95 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000) (nat_lit 0) (nat_lit 0));
          let +zeta cert96 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
          let +zeta cert97 := (@BoundCore.v (@s) cert96);
          let +zeta cert100 := (@BoundCore.R_of_eq true (nat_lit 0) cert97 (@BoundCore.v_lit (@s) (nat_lit 0)));
          let +zeta cert104 := (@BoundCore.v (@s) cert94);
          let +zeta cert109 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 6));
          let +zeta cert110 := (@BoundCore.v (@s) cert109);
          let +zeta cert111 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
          let +zeta cert112 := (@BoundCore.v (@s) cert111);
          let +zeta cert114 := (@BoundCore.R_of_eq true (nat_lit 3) cert112 (@BoundCore.v_lit (@s) (nat_lit 3)));
          let +zeta cert121 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 11000000000) (nat_lit 0) (nat_lit 0));
          let +zeta cert126 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 11000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert127 := (@BoundCore.v (@s) cert126);
          let +zeta cert134 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert135 := (@BoundCore.v (@s) cert134);
          (@_root_.Nat.le_trans (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert34 cert48) cert54
            cert59 (@BoundCore.R_mul (@s) true cert34 cert48 cert63 (@BoundCore.G.mk (nat_lit 0) (nat_lit 11000000000)
            (nat_lit 0) (nat_lit 5)) cert89 (@BoundCore.R_add (@s) true cert47 (nat_lit 3) cert91 (nat_lit 4) (nat_lit 1)
            (@BoundCore.R_add (@s) true cert46 (nat_lit 0) cert91 (nat_lit 4) (nat_lit 0) (@BoundCore.R_mul (@s) true cert34
            cert45 cert63 (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000) (nat_lit 0) (nat_lit 2)) cert89
            (@BoundCore.R_add (@s) true cert40 cert44 cert94 (nat_lit 1) (nat_lit 1) (@BoundCore.R_add (@s) true (nat_lit 0)
            cert39 cert95 (nat_lit 0) (nat_lit 1) (@BoundCore.R_trans true (nat_lit 0) cert97 (@BoundCore.v (@s) cert95)
            cert100 (@BoundCore.le_of_zeros (@s) cert96 cert95)) (@BoundCore.R_of_eq true cert39 cert104 (@BoundCore.v_B (@s)
            (nat_lit 10000000000)))) (@BoundCore.R_trans true cert44 cert110 cert104 (@BoundCore.R_mul (@s) true (nat_lit 3)
            cert34 cert111 cert63 cert114 cert89) (@_root_.Nat.le_of_lt cert110 cert104 (@BoundCore.lt_of_dom (@s) cert109
            cert94 cert85))))) (@BoundCore.R_trans true (nat_lit 0) cert97 (@BoundCore.v (@s) cert121) cert100
            (@BoundCore.le_of_zeros (@s) cert96 cert121))) (@BoundCore.R_trans true (nat_lit 3) cert112 cert127 cert114
            (@_root_.Nat.le_of_lt cert112 cert127 (@BoundCore.lt_of_dom (@s) cert111 cert126 cert85)))))
            (@_root_.Nat.le_trans cert54 cert135 cert59 (@_root_.Nat.le_of_lt cert54 cert135 (@BoundCore.lt_of_dom (@s)
            cert53 cert134 cert85)) (@BoundCore.R_of_eq false cert59 cert135 (@BoundCore.v_B (@s) (nat_lit 1000000000000)))))))
  have zero : Digits W src 0 (fun _ => 0) := .const _
  have tile (d : B.D) : Digits W src 1 (fun t => B.kit.charge t.2 d) :=
    (r.snd.gate_digits h.narrow (fun v => B.kit.charge v d)).mono (by rw [Nat.mul_zero])
  have le : 2^Q ≤ 2^K := by exact (
      let +zeta cert25 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 9)));
      let +zeta cert33 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1));
      let +zeta cert34 := (@BoundCore.v (@s) cert33);
      let +zeta cert35 := (@_root_.Nat.pow (nat_lit 2) cert34);
      let +zeta cert37 := (@Scale.loomBudget (@s));
      let +zeta cert38 := (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
        (@_root_.Nat.instMonoid)))) (nat_lit 2) cert37);
      let +zeta cert41 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert45 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert53 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
      let +zeta cert54 := (@BoundCore.v (@s) cert53);
      let +zeta cert55 := (@_root_.Nat.pow (nat_lit 2) cert54);
      (@_root_.Nat.le_trans (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
        (@_root_.Nat.instMonoid)))) (nat_lit 2) cert25) cert35 cert38 (@BoundCore.L_pow (@s) true (nat_lit 2) cert25
        cert41 cert33 (@BoundCore.L_lit_hi (@s) (nat_lit 2) (nat_lit 1) cert45) (@BoundCore.R_of_eq true cert25 cert34
        (@BoundCore.v_B (@s) (nat_lit 1000000000)))) (@_root_.Nat.le_trans cert35 cert55 cert38 (@_root_.Nat.le_of_lt
        cert35 cert55 (@BoundCore.two_lt cert34 cert54 (@BoundCore.lt_of_dom (@s) cert33 cert53 cert45)))
        (@BoundCore.L_pow (@s) false (nat_lit 2) cert37 cert41 cert53 (@BoundCore.L_lit_lo (@s) (nat_lit 2) (nat_lit 1)
        cert45) (@BoundCore.R_of_eq false (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ
        (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 20))) cert54
        (@BoundCore.v_B (@s) (nat_lit 100000000000000000000)))))))
  refine {
    dim := h.dim
    row_fast := (s.fast_headerCodec.prod (fast_short h.narrow)).mono
      (by exact (
          let +zeta cert26 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 9)));
          let +zeta cert39 := (@Kit.toKnit (@Scale.arity (@s)) (@Bus.D (@s) (@B)) (@Bus.kit (@s) (@B)));
          let +zeta cert40 := (@Knit.R (@Scale.arity (@s)) (@Bus.D (@s) (@B)) cert39);
          let +zeta cert45 := (@Codec.len cert40 (@Codec.tiny cert40 (@Knit.finite (@Scale.arity (@s)) (@Bus.D (@s) (@B))
            cert39)));
          let +zeta cert49 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert45 (nat_lit 1));
          let +zeta cert50 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert26 cert49);
          let +zeta cert57 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 3));
          let +zeta cert58 := (@BoundCore.v (@s) cert57);
          let +zeta cert60 := (@Scale.loomBudget (@s));
          let +zeta cert65 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert67 := (@BoundCore.v (@s) cert65);
          let +zeta cert73 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 200) (nat_lit 0) (nat_lit 2));
          let +zeta cert74 := (@BoundCore.v (@s) cert73);
          let +zeta cert75 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 200) (nat_lit 0) (nat_lit 1));
          let +zeta cert78 := (@Scale.B (@s) (nat_lit 200));
          let +zeta cert79 := (@BoundCore.v (@s) cert75);
          let +zeta cert88 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
          let +zeta cert89 := (@BoundCore.v (@s) cert88);
          let +zeta cert92 := (@BoundCore.R_of_eq true (nat_lit 1) cert89 (@BoundCore.v_lit (@s) (nat_lit 1)));
          let +zeta cert97 := (@_root_.Eq.refl (@_root_.Bool) true);
          let +zeta cert111 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert112 := (@BoundCore.v (@s) cert111);
          (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert50 (nat_lit 1)) cert58
            cert60 (@BoundCore.R_add (@s) true cert50 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit
            0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true cert26 cert49 cert65 (nat_lit 1) (nat_lit 1)
            (@BoundCore.R_of_eq true cert26 cert67 (@BoundCore.v_B (@s) (nat_lit 1000000000))) (@BoundCore.R_trans true
            cert49 cert74 cert67 (@BoundCore.R_add (@s) true cert45 (nat_lit 1) cert75 (nat_lit 1) (nat_lit 1)
            (@BoundCore.R_trans true cert45 cert78 cert79 (@Bus.Small.tile_len (@s) (@B) (@h)) (@BoundCore.R_of_eq true
            cert78 cert79 (@BoundCore.v_B (@s) (nat_lit 200)))) (@BoundCore.R_trans true (nat_lit 1) cert89 cert79 cert92
            (@_root_.Nat.le_of_lt cert89 cert79 (@BoundCore.lt_of_dom (@s) cert88 cert75 cert97)))) (@_root_.Nat.le_of_lt
            cert74 cert67 (@BoundCore.lt_of_dom (@s) cert73 cert65 cert97)))) (@BoundCore.R_trans true (nat_lit 1) cert89
            cert67 cert92 (@_root_.Nat.le_of_lt cert89 cert67 (@BoundCore.lt_of_dom (@s) cert88 cert65 cert97))))
            (@_root_.Nat.le_trans cert58 cert112 cert60 (@_root_.Nat.le_of_lt cert58 cert112 (@BoundCore.lt_of_dom (@s)
            cert57 cert111 cert97)) (@BoundCore.R_of_eq false (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ
            (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 20))) cert112
            (@BoundCore.v_B (@s) (nat_lit 100000000000000000000)))))))
    test := h.test
    mark := mark.mono (s.B_pos _)
    label := (r.fst.fst.prod r.fst.snd.fst).mono (Nat.zero_le _)
    weight := (r.snd.gate_digits h.narrow B.kit.wt).mono (by rw [Nat.mul_zero]; exact (
        let +zeta cert19 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert20 := (@BoundCore.v (@s) cert19);
        let +zeta cert22 := (@Scale.loomBudget (@s));
        let +zeta cert25 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
        let +zeta cert35 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert36 := (@BoundCore.v (@s) cert35);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 0) (nat_lit 1))
          cert20 cert22 (@BoundCore.R_add (@s) true (nat_lit 0) (nat_lit 1) cert25 (nat_lit 0) (nat_lit 1)
          (@BoundCore.R_of_eq true (nat_lit 0) (@BoundCore.v (@s) cert25) (@BoundCore.v_lit (@s) (nat_lit 0)))
          (@BoundCore.R_of_eq true (nat_lit 1) cert20 (@BoundCore.v_lit (@s) (nat_lit 1)))) (@_root_.Nat.le_trans cert20
          cert36 cert22 (@_root_.Nat.le_of_lt cert20 cert36 (@BoundCore.lt_of_dom (@s) cert19 cert35 (@_root_.Eq.refl
          (@_root_.Bool) true))) (@BoundCore.R_of_eq false (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ
          (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 20))) cert36
          (@BoundCore.v_B (@s) (nat_lit 100000000000000000000)))))))
    exp := ((Digits.ite anchor shift zero).add (tile B.gate.τ) Q h.exp_bound).mono (by exact (
        let +zeta cert30 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 9)));
        let +zeta cert34 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert30 (nat_lit 2));
        let +zeta cert36 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 10)));
        let +zeta cert37 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert30 cert36);
        let +zeta cert41 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert37 (nat_lit 0));
        let +zeta cert45 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert41 (nat_lit 1));
        let +zeta cert46 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert45 (nat_lit 1));
        let +zeta cert47 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert46 (nat_lit 2));
        let +zeta cert52 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 11000000000) (nat_lit 0) (nat_lit 10));
        let +zeta cert53 := (@BoundCore.v (@s) cert52);
        let +zeta cert55 := (@Scale.loomBudget (@s));
        let +zeta cert64 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert66 := (@BoundCore.v (@s) cert64);
        let +zeta cert69 := (@BoundCore.R_of_eq true cert30 cert66 (@BoundCore.v_B (@s) (nat_lit 1000000000)));
        let +zeta cert71 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
        let +zeta cert72 := (@BoundCore.v (@s) cert71);
        let +zeta cert75 := (@BoundCore.R_of_eq true (nat_lit 2) cert72 (@BoundCore.v_lit (@s) (nat_lit 2)));
        let +zeta cert80 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert89 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000) (nat_lit 0) (nat_lit 2));
        let +zeta cert90 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert91 := (@BoundCore.v (@s) cert90);
        let +zeta cert98 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
        let +zeta cert99 := (@BoundCore.v (@s) cert98);
        let +zeta cert100 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000) (nat_lit 0) (nat_lit 0));
        let +zeta cert108 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert109 := (@BoundCore.v (@s) cert108);
        let +zeta cert114 := (@BoundCore.R_trans true (nat_lit 1) cert109 cert91 (@BoundCore.R_of_eq true (nat_lit 1)
          cert109 (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert109 cert91 (@BoundCore.lt_of_dom (@s)
          cert108 cert90 cert80)));
        let +zeta cert123 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert124 := (@BoundCore.v (@s) cert123);
        (@_root_.Nat.le_trans (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert34 cert47) cert53
          cert55 (@BoundCore.R_mul (@s) true cert34 cert47 (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0)
          (nat_lit 2)) (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000) (nat_lit 0) (nat_lit 5)) (@BoundCore.R_add (@s)
          true cert30 (nat_lit 2) cert64 (nat_lit 1) (nat_lit 1) cert69 (@BoundCore.R_trans true (nat_lit 2) cert72 cert66
          cert75 (@_root_.Nat.le_of_lt cert72 cert66 (@BoundCore.lt_of_dom (@s) cert71 cert64 cert80)))) (@BoundCore.R_add
          (@s) true cert46 (nat_lit 2) (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000) (nat_lit 0) (nat_lit 4)) (nat_lit
          4) (nat_lit 1) (@BoundCore.R_add (@s) true cert45 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000)
          (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (@BoundCore.R_add (@s) true cert41 (nat_lit 1) cert89 (nat_lit
          2) (nat_lit 1) (@BoundCore.R_add (@s) true cert37 (nat_lit 0) cert89 (nat_lit 2) (nat_lit 0) (@BoundCore.R_add
          (@s) true cert30 cert36 cert90 (nat_lit 1) (nat_lit 1) (@BoundCore.R_trans true cert30 cert66 cert91 cert69
          (@_root_.Nat.le_of_lt cert66 cert91 (@BoundCore.lt_of_dom (@s) cert64 cert90 cert80))) (@BoundCore.R_of_eq true
          cert36 cert91 (@BoundCore.v_B (@s) (nat_lit 10000000000)))) (@BoundCore.R_trans true (nat_lit 0) cert99
          (@BoundCore.v (@s) cert100) (@BoundCore.R_of_eq true (nat_lit 0) cert99 (@BoundCore.v_lit (@s) (nat_lit 0)))
          (@BoundCore.le_of_zeros (@s) cert98 cert100))) cert114) cert114) (@BoundCore.R_trans true (nat_lit 2) cert72
          cert91 cert75 (@_root_.Nat.le_of_lt cert72 cert91 (@BoundCore.lt_of_dom (@s) cert71 cert90 cert80)))))
          (@_root_.Nat.le_trans cert53 cert124 cert55 (@_root_.Nat.le_of_lt cert53 cert124 (@BoundCore.lt_of_dom (@s)
          cert52 cert123 cert80)) (@BoundCore.R_of_eq false (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ
          (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 20))) cert124
          (@BoundCore.v_B (@s) (nat_lit 100000000000000000000)))))))
    exp_small := fun t => (h.exp_bound t).trans le
    charge := fun d => ?_
    charge_small := fun t d => (h.charge_bound t d).trans le
  }
  have bonus : Digits W src (Q+Z+0+1) (fun t => B.bonus B.offset t d) :=
    (Digits.ite anchor (offset d) zero).congr (by intro t; rw [Bus.bonus]; split <;> rfl)
  exact ((tile d).add bonus Q (fun t => h.charge_bound t d)).mono (by exact (
      let +zeta cert30 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 9)));
      let +zeta cert34 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert30 (nat_lit 2));
      let +zeta cert42 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 12)));
      let +zeta cert43 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert30 cert42);
      let +zeta cert47 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert43 (nat_lit 0));
      let +zeta cert48 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert47 (nat_lit 1));
      let +zeta cert49 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) cert48);
      let +zeta cert50 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert49 (nat_lit 2));
      let +zeta cert55 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1001000000000) (nat_lit 0) (nat_lit 10));
      let +zeta cert56 := (@BoundCore.v (@s) cert55);
      let +zeta cert58 := (@Scale.loomBudget (@s));
      let +zeta cert67 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0) (nat_lit 1));
      let +zeta cert69 := (@BoundCore.v (@s) cert67);
      let +zeta cert72 := (@BoundCore.R_of_eq true cert30 cert69 (@BoundCore.v_B (@s) (nat_lit 1000000000)));
      let +zeta cert74 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2));
      let +zeta cert75 := (@BoundCore.v (@s) cert74);
      let +zeta cert78 := (@BoundCore.R_of_eq true (nat_lit 2) cert75 (@BoundCore.v_lit (@s) (nat_lit 2)));
      let +zeta cert83 := (@_root_.Eq.refl (@_root_.Bool) true);
      let +zeta cert90 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000) (nat_lit 0) (nat_lit 1));
      let +zeta cert92 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
      let +zeta cert93 := (@BoundCore.v (@s) cert92);
      let +zeta cert94 := (@BoundCore.v (@s) cert90);
      let +zeta cert99 := (@BoundCore.R_trans true (nat_lit 1) cert93 cert94 (@BoundCore.R_of_eq true (nat_lit 1) cert93
        (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert93 cert94 (@BoundCore.lt_of_dom (@s) cert92 cert90
        cert83)));
      let +zeta cert100 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000) (nat_lit 0) (nat_lit 2));
      let +zeta cert107 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0));
      let +zeta cert108 := (@BoundCore.v (@s) cert107);
      let +zeta cert109 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000) (nat_lit 0) (nat_lit 0));
      let +zeta cert125 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
      let +zeta cert126 := (@BoundCore.v (@s) cert125);
      (@_root_.Nat.le_trans (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert34 cert50) cert56
        cert58 (@BoundCore.R_mul (@s) true cert34 cert50 (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000) (nat_lit 0)
        (nat_lit 2)) (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000) (nat_lit 0) (nat_lit 5)) (@BoundCore.R_add (@s)
        true cert30 (nat_lit 2) cert67 (nat_lit 1) (nat_lit 1) cert72 (@BoundCore.R_trans true (nat_lit 2) cert75 cert69
        cert78 (@_root_.Nat.le_of_lt cert75 cert69 (@BoundCore.lt_of_dom (@s) cert74 cert67 cert83)))) (@BoundCore.R_add
        (@s) true cert49 (nat_lit 2) (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000) (nat_lit 0) (nat_lit 4))
        (nat_lit 4) (nat_lit 1) (@BoundCore.R_add (@s) true (nat_lit 1) cert48 cert90 (nat_lit 1) (nat_lit 3) cert99
        (@BoundCore.R_add (@s) true cert47 (nat_lit 1) cert100 (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true cert43
        (nat_lit 0) cert100 (nat_lit 2) (nat_lit 0) (@BoundCore.R_add (@s) true cert30 cert42 cert90 (nat_lit 1) (nat_lit
        1) (@BoundCore.R_trans true cert30 cert69 cert94 cert72 (@_root_.Nat.le_of_lt cert69 cert94 (@BoundCore.lt_of_dom
        (@s) cert67 cert90 cert83))) (@BoundCore.R_of_eq true cert42 cert94 (@BoundCore.v_B (@s) (nat_lit
        1000000000000)))) (@BoundCore.R_trans true (nat_lit 0) cert108 (@BoundCore.v (@s) cert109) (@BoundCore.R_of_eq
        true (nat_lit 0) cert108 (@BoundCore.v_lit (@s) (nat_lit 0))) (@BoundCore.le_of_zeros (@s) cert107 cert109)))
        cert99)) (@BoundCore.R_trans true (nat_lit 2) cert75 cert94 cert78 (@_root_.Nat.le_of_lt cert75 cert94
        (@BoundCore.lt_of_dom (@s) cert74 cert90 cert83))))) (@_root_.Nat.le_trans cert56 cert126 cert58
        (@_root_.Nat.le_of_lt cert56 cert126 (@BoundCore.lt_of_dom (@s) cert55 cert125 cert83)) (@BoundCore.R_of_eq false
        (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
        (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 20))) cert126 (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000)))))))

end Small
end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
