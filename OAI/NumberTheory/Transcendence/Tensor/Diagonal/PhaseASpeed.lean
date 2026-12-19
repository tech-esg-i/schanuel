module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoom
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLArithmetic
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

-- MathDB adaptation. Explicit proofs below replace the upstream tactic calls.
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
/-!
# Local descriptions through mesoscopic certification

A fast loom with small vertex labels and a cheap local test gives a
locally describable soup. The only changes are the separator certificate,
the peer environment, and socket charges. This is a bit-level check of
the costs.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Codec

set_option exponentiation.threshold 6000

abbrev Scale.loomBudget (s : Scale) := s.B (10^20)

namespace Loom

variable {s : Scale}

local notation "w" => s.mesoWidth
local notation "k" => s.loomBudget
local notation "cap" => s.B (10^200)

structure Fast (L : Loom s) (row : Codec L.R) : Prop where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast w k
  test : Test w row.env.src k L.test
  mark : Bit w row.src k L.mark
  label : (Soup.inputCodec s).Easy w row.src k L.label
  weight : Digits w row.src k L.weight
  exp : Digits w row.src k L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^k
  charge (d) : Digits w row.src k (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^k

variable {L : Loom s} {row : Codec L.R}

local notation "receipt" => bool.prod (Soup.inputCodec s)
local notation "names" => Codec.fin s.mesoNames

private theorem row_fast (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy w S 0 f →
      (names).Easy w S 0 (fun i => P.name (f i))) :
    (((row.prod P.sep.codec).env).subtype P.good).Fast w cap := by
  let σ := Env P.Color
  let src := (row.prod P.sep.codec).env.src
  have self : (row.prod P.sep.codec).env.Easy w src 0 id := .id _
  have first : row.env.Easy w src 0 (fun e : σ => e.map Prod.fst) :=
    easy_env_iff.mpr ⟨self.self.fst, fun i => (self.nbr i).fst.fst.prod (self.nbr i).snd⟩
  have second : ((names).prod P.sep.codec).env.Easy w src 0
      (fun e : σ => e.map fun p => (P.name p.1,p.2)) :=
    easy_env_iff.mpr ⟨(hn self.self.fst).prod self.self.snd, fun i =>
      ((hn (self.nbr i).fst.fst).prod (self.nbr i).fst.snd).prod (self.nbr i).snd⟩
  have t := (h.test.comp first).and (P.sep.test_easy.comp second)
  exact (((h.row_fast.prod P.sep.fast).env).subtype t).mono (by
    simp only [Nat.mul_zero, Nat.zero_add]; exact (
        let +zeta cert18 := (@Scale.loomBudget (@s));
        let +zeta cert20 := (@Scale.mesoBudget (@s));
        let +zeta cert21 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert18 cert20);
        let +zeta cert25 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert21 (nat_lit 1));
        let +zeta cert26 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 5) cert25);
        let +zeta cert30 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert26 (nat_lit 24));
        let +zeta cert31 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert30 cert25);
        let +zeta cert38 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 20));
        let +zeta cert39 := (@BoundCore.v (@s) cert38);
        let +zeta cert56 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200)));
        let +zeta cert67 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5));
        let +zeta cert76 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 1));
        let +zeta cert79 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert80 := (@BoundCore.v (@s) cert79);
        let +zeta cert81 := (@BoundCore.v (@s) cert76);
        let +zeta cert93 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert105 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert106 := (@BoundCore.v (@s) cert105);
        let +zeta cert111 := (@BoundCore.R_trans true (nat_lit 1) cert106 cert81 (@BoundCore.R_of_eq true (nat_lit 1)
          cert106 (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert106 cert81 (@BoundCore.lt_of_dom (@s)
          cert105 cert76 cert93)));
        let +zeta cert112 := (@BoundCore.R_add (@s) true cert21 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true cert18 cert20 cert76 (nat_lit 1) (nat_lit 1)
          (@BoundCore.R_trans true cert18 cert80 cert81 (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ
          (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10)
          (nat_lit 20))) cert80 (@BoundCore.v_B (@s) (nat_lit 100000000000000000000))) (@_root_.Nat.le_of_lt cert80 cert81
          (@BoundCore.lt_of_dom (@s) cert79 cert76 cert93))) (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ
          ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10)
          (nat_lit 100))) cert81 (@BoundCore.v_B (@s) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          cert111);
        let +zeta cert114 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 24));
        let +zeta cert115 := (@BoundCore.v (@s) cert114);
        let +zeta cert125 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert126 := (@BoundCore.v (@s) cert125);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert31 (nat_lit 1)) cert39
          cert56 (@BoundCore.R_add (@s) true cert31 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 19)) (nat_lit 19) (nat_lit 1) (@BoundCore.R_add (@s) true cert30 cert25 (@BoundCore.G.mk (nat_lit 0)
          (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 16)) (nat_lit 16) (nat_lit 3) (@BoundCore.R_add (@s) true cert26 (nat_lit 24)
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 15)) (nat_lit 15) (nat_lit 1) (@BoundCore.R_mul (@s) true (nat_lit 5) cert25 cert67 (@BoundCore.G.mk
          (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 3)) (@BoundCore.R_of_eq true (nat_lit 5) (@BoundCore.v (@s) cert67) (@BoundCore.v_lit (@s) (nat_lit
          5))) cert112) (@BoundCore.R_trans true (nat_lit 24) cert115 cert81 (@BoundCore.R_of_eq true (nat_lit 24) cert115
          (@BoundCore.v_lit (@s) (nat_lit 24))) (@_root_.Nat.le_of_lt cert115 cert81 (@BoundCore.lt_of_dom (@s) cert114
          cert76 cert93)))) cert112) cert111) (@_root_.Nat.le_trans cert39 cert126 cert56 (@_root_.Nat.le_of_lt cert39
          cert126 (@BoundCore.lt_of_dom (@s) cert38 cert125 cert93)) (@BoundCore.R_of_eq false cert56 cert126
          (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

private theorem ticket_easy {σ : Type} {S : Signals σ} {b : σ → Bool} {a : σ → s.pid × Bool}
    (hb : Bit w S k b) (ha : (Soup.inputCodec s).Easy w S k a)
    (v : Bool → ℤ) (hv : ∀ i, (v i).natAbs ≤ 1) :
    (receipt).Emits w S (k+1+(k+1)) (fun x => ticket (v (b x)) (a x)) := by
  have key (p : Bool) : (receipt).Easy w S (k+1) (fun x => (p,a x)) :=
    Easy.prod (.const _) (ha.mono (Nat.le_succ _))
  have bound (i) : (v i).natAbs ≤ 2^(k+1) := (hv i).trans (Nat.one_le_pow _ _ (by decide))
  exact Emits.add
    (.single (key true) (fun i => hb.map (fun j => (v j).testBit i))
      (fun x => bound _) (Nat.zero_lt_succ _))
    (.single (key false) (fun i => hb.map (fun j => (-v j).testBit i))
      (fun x => by simpa using bound (b x)) (Nat.zero_lt_succ _))

private theorem tiny_fast (h : L.Fast row) : (tiny L.D).Fast w k := by
  have len : (tiny L.D).len ≤ s.B 1 := by
    rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
    exact h.dim.trans Nat.lt_two_pow_self.le
  exact (fast_short (len.trans ((show s.B 1 ≤ w by exact (
      let +zeta cert10 := (@Scale.B (@s) (nat_lit 1));
      let +zeta cert14 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1));
      let +zeta cert15 := (@BoundCore.v (@s) cert14);
      let +zeta cert17 := (@Scale.mesoWidth (@s));
      let +zeta cert24 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000) (nat_lit 0) (nat_lit 1));
      let +zeta cert25 := (@BoundCore.v (@s) cert24);
      (@_root_.Nat.le_trans cert10 cert15 cert17 (@BoundCore.R_of_eq true cert10 cert15 (@BoundCore.v_B (@s) (nat_lit
        1))) (@_root_.Nat.le_trans cert15 cert25 cert17 (@_root_.Nat.le_of_lt cert15 cert25 (@BoundCore.lt_of_dom (@s)
        cert14 cert24 (@_root_.Eq.refl (@_root_.Bool) true))) (@BoundCore.R_of_eq false (@Scale.B (@s) (nat_lit 1000))
        cert25 (@BoundCore.v_B (@s) (nat_lit 1000))))))).trans
    (le_max_right ..)))).mono (by exact (
        let +zeta cert18 := (@Codec.len (@Loom.D (@s) (@L)) (@Codec.tiny (@Loom.D (@s) (@L)) (@Loom.finiteD (@s) (@L))));
        let +zeta cert29 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 2));
        let +zeta cert30 := (@BoundCore.v (@s) cert29);
        let +zeta cert32 := (@Scale.loomBudget (@s));
        let +zeta cert35 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1));
        let +zeta cert38 := (@Scale.B (@s) (nat_lit 1));
        let +zeta cert39 := (@BoundCore.v (@s) cert35);
        let +zeta cert49 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert50 := (@BoundCore.v (@s) cert49);
        let +zeta cert58 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert64 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert65 := (@BoundCore.v (@s) cert64);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert18 (nat_lit 1)) cert30
          cert32 (@BoundCore.R_add (@s) true cert18 (nat_lit 1) cert35 (nat_lit 1) (nat_lit 1) (@BoundCore.R_trans true
          cert18 cert38 cert39 (@len) (@BoundCore.R_of_eq true cert38 cert39 (@BoundCore.v_B (@s) (nat_lit 1))))
          (@BoundCore.R_trans true (nat_lit 1) cert50 cert39 (@BoundCore.R_of_eq true (nat_lit 1) cert50 (@BoundCore.v_lit
          (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert50 cert39 (@BoundCore.lt_of_dom (@s) cert49 cert35 cert58))))
          (@_root_.Nat.le_trans cert30 cert65 cert32 (@_root_.Nat.le_of_lt cert30 cert65 (@BoundCore.lt_of_dom (@s) cert29
          cert64 cert58)) (@BoundCore.R_of_eq false (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ
          (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 20))) cert65
          (@BoundCore.v_B (@s) (nat_lit 100000000000000000000)))))))

private theorem fastA (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy w S 0 f →
      (names).Easy w S 0 (fun i => P.name (f i))) :
    P.soup.FastA := by
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  let coord := (receipt).sum ((tiny L.D).sum (dart.prod dart))
  have rk : row.len * 0 + k ≤ k := by rw [Nat.mul_zero, Nat.zero_add]
  have kc : k ≤ cap := by exact (
      let +zeta cert10 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
      let +zeta cert11 := (@BoundCore.v (@s) cert10);
      let +zeta cert31 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
        (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200)));
      let +zeta cert43 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (nat_lit 0) (nat_lit 1));
      let +zeta cert44 := (@BoundCore.v (@s) cert43);
      (@_root_.Nat.le_trans (@Scale.loomBudget (@s)) cert11 cert31 (@BoundCore.R_of_eq true (@Scale.B (@s)
        (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
        (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 20))) cert11 (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000))) (@_root_.Nat.le_trans cert11 cert44 cert31 (@_root_.Nat.le_of_lt cert11 cert44
        (@BoundCore.lt_of_dom (@s) cert10 cert43 (@_root_.Eq.refl (@_root_.Bool) true))) (@BoundCore.R_of_eq false cert31
        cert44 (@BoundCore.v_B (@s) (nat_lit
        100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
  have input : rowC.Easy w rowC.src 0 id := .id _
  have self : color.env.Easy w rowC.src 0 (fun r : P.Row => r.val) := input.val
  have base : row.Easy w rowC.src 0 P.base := self.self.fst
  refine ⟨{
    row := rowC
    key := names
    coord := coord
    row_fast := row_fast h P hn
    key_fast := ?_
    coord_fast := ?_
    key_easy := (P.sep.key_easy.comp self.self.snd).mono (by
      rw [Nat.mul_zero, Nat.zero_add]; exact (
          let +zeta cert10 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
            0) (nat_lit 1));
          let +zeta cert11 := (@BoundCore.v (@s) cert10);
          let +zeta cert31 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200)));
          let +zeta cert43 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert44 := (@BoundCore.v (@s) cert43);
          (@_root_.Nat.le_trans (@Scale.mesoBudget (@s)) cert11 cert31 (@BoundCore.R_of_eq true (@Scale.B (@s)
            (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
            (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 100))) cert11 (@BoundCore.v_B (@s) (nat_lit
            10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
            (@_root_.Nat.le_trans cert11 cert44 cert31 (@_root_.Nat.le_of_lt cert11 cert44 (@BoundCore.lt_of_dom (@s) cert10
            cert43 (@_root_.Eq.refl (@_root_.Bool) true))) (@BoundCore.R_of_eq false cert31 cert44 (@BoundCore.v_B (@s)
            (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
    threshold_easy := .const false
    weight_easy := (h.weight.comp base).mono (rk.trans kc)
    exp_small := fun r => (h.exp_small _).trans (Nat.pow_le_pow_right (by decide) kc)
    exp_easy := (h.exp.comp base).mono (rk.trans kc)
    charge_emits := ?_
    ext_emits := ?_
  }⟩
  · have clog : Nat.clog 2 s.mesoNames ≤ s.loomBudget :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
    exact (fast_fin _).mono (by exact (
        let +zeta cert20 := (@_root_.Nat.clog (nat_lit 2) (@Scale.mesoNames (@s)));
        let +zeta cert24 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert20 (nat_lit 3));
        let +zeta cert31 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 6));
        let +zeta cert32 := (@BoundCore.v (@s) cert31);
        let +zeta cert49 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200)));
        let +zeta cert53 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
        let +zeta cert56 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert60 := (@BoundCore.v (@s) cert56);
        let +zeta cert75 := (@BoundCore.v (@s) cert53);
        let +zeta cert78 := (@BoundCore.R_of_eq true (nat_lit 3) cert75 (@BoundCore.v_lit (@s) (nat_lit 3)));
        let +zeta cert83 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert90 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert91 := (@BoundCore.v (@s) cert90);
        (@_root_.Nat.le_trans (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) cert24 (nat_lit 3)) cert32
          cert49 (@BoundCore.R_mul (@s) true cert24 (nat_lit 3) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000) (nat_lit 0) (nat_lit 2)) cert53 (@BoundCore.R_add (@s) true cert20 (nat_lit 3) cert56
          (nat_lit 1) (nat_lit 1) (@BoundCore.R_trans true cert20 (@Scale.loomBudget (@s)) cert60 (@clog)
          (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 20))) cert60 (@BoundCore.v_B (@s)
          (nat_lit 100000000000000000000)))) (@BoundCore.R_trans true (nat_lit 3) cert75 cert60 cert78
          (@_root_.Nat.le_of_lt cert75 cert60 (@BoundCore.lt_of_dom (@s) cert53 cert56 cert83)))) cert78)
          (@_root_.Nat.le_trans cert32 cert91 cert49 (@_root_.Nat.le_of_lt cert32 cert91 (@BoundCore.lt_of_dom (@s) cert31
          cert90 cert83)) (@BoundCore.R_of_eq false cert49 cert91 (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
  · have r : (receipt).Fast w k :=
      (fast_bool.prod ((fast_word _).prod fast_bool)).mono (by rw [Nat.card_fin]; exact (
          let +zeta cert15 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (@Scale.L (@s)) (nat_lit 1));
          let +zeta cert16 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert15 (nat_lit 1));
          let +zeta cert17 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) cert16);
          let +zeta cert24 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 5));
          let +zeta cert25 := (@BoundCore.v (@s) cert24);
          let +zeta cert27 := (@Scale.loomBudget (@s));
          let +zeta cert32 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert35 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
          let +zeta cert36 := (@BoundCore.v (@s) cert35);
          let +zeta cert37 := (@BoundCore.v (@s) cert32);
          let +zeta cert46 := (@_root_.Eq.refl (@_root_.Bool) true);
          let +zeta cert49 := (@BoundCore.R_trans true (nat_lit 1) cert36 cert37 (@BoundCore.R_of_eq true (nat_lit 1) cert36
            (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert36 cert37 (@BoundCore.lt_of_dom (@s) cert35 cert32
            cert46)));
          let +zeta cert64 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert65 := (@BoundCore.v (@s) cert64);
          (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert17 (nat_lit 1)) cert25
            cert27 (@BoundCore.R_add (@s) true cert17 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0)
            (nat_lit 4)) (nat_lit 4) (nat_lit 1) (@BoundCore.R_add (@s) true (nat_lit 1) cert16 cert32 (nat_lit 1) (nat_lit
            3) cert49 (@BoundCore.R_add (@s) true cert15 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit
            0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true (@Scale.L (@s)) (nat_lit 1) cert32 (nat_lit
            1) (nat_lit 1) (@BoundCore.R_of_eq true (@Scale.B (@s) (nat_lit 1000000)) cert37 (@BoundCore.v_B (@s) (nat_lit
            1000000))) cert49) cert49)) cert49) (@_root_.Nat.le_trans cert25 cert65 cert27 (@_root_.Nat.le_of_lt cert25
            cert65 (@BoundCore.lt_of_dom (@s) cert24 cert64 cert46)) (@BoundCore.R_of_eq false (@Scale.B (@s)
            (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
            (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 20))) cert65 (@BoundCore.v_B (@s) (nat_lit
            100000000000000000000)))))))
    have d := (h.row_fast.prod P.sep.fast).prod fast_port
    exact (r.sum ((tiny_fast h).sum (d.prod d))).mono (by exact (
        let +zeta cert18 := (@Scale.loomBudget (@s));
        let +zeta cert20 := (@Scale.mesoBudget (@s));
        let +zeta cert21 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert18 cert20);
        let +zeta cert25 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert21 (nat_lit 1));
        let +zeta cert26 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert25 (nat_lit 3));
        let +zeta cert27 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert26 (nat_lit 1));
        let +zeta cert28 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert27 cert27);
        let +zeta cert29 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert28 (nat_lit 1));
        let +zeta cert30 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert18 cert29);
        let +zeta cert31 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 3) cert30);
        let +zeta cert35 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert31 (nat_lit 5));
        let +zeta cert36 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert18 cert35);
        let +zeta cert37 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 3) cert36);
        let +zeta cert44 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 115));
        let +zeta cert45 := (@BoundCore.v (@s) cert44);
        let +zeta cert62 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200)));
        let +zeta cert68 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3));
        let +zeta cert72 := (@BoundCore.v (@s) cert68);
        let +zeta cert75 := (@BoundCore.R_of_eq true (nat_lit 3) cert72 (@BoundCore.v_lit (@s) (nat_lit 3)));
        let +zeta cert76 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 1));
        let +zeta cert80 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert81 := (@BoundCore.v (@s) cert80);
        let +zeta cert82 := (@BoundCore.v (@s) cert76);
        let +zeta cert95 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert98 := (@BoundCore.R_trans true cert18 cert81 cert82 (@BoundCore.R_of_eq true (@Scale.B (@s)
          (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ
          (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 20))) cert81 (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000))) (@_root_.Nat.le_of_lt cert81 cert82 (@BoundCore.lt_of_dom (@s) cert80 cert76 cert95)));
        let +zeta cert119 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert120 := (@BoundCore.v (@s) cert119);
        let +zeta cert125 := (@BoundCore.R_trans true (nat_lit 1) cert120 cert82 (@BoundCore.R_of_eq true (nat_lit 1)
          cert120 (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert120 cert82 (@BoundCore.lt_of_dom (@s)
          cert119 cert76 cert95)));
        let +zeta cert131 := (@BoundCore.R_add (@s) true cert26 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (@BoundCore.R_add (@s) true cert25 (nat_lit 3) (@BoundCore.G.mk (nat_lit
          0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (@BoundCore.R_add (@s) true cert21 (nat_lit 1) (@BoundCore.G.mk (nat_lit
          0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (@BoundCore.R_add (@s) true cert18 cert20 cert76 (nat_lit 1) (nat_lit 1)
          cert98 (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow
          ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 100))) cert82 (@BoundCore.v_B (@s)
          (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          cert125) (@BoundCore.R_trans true (nat_lit 3) cert72 cert82 cert75 (@_root_.Nat.le_of_lt cert72 cert82
          (@BoundCore.lt_of_dom (@s) cert68 cert76 cert95)))) cert125);
        let +zeta cert136 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5));
        let +zeta cert137 := (@BoundCore.v (@s) cert136);
        let +zeta cert142 := (@BoundCore.R_trans true (nat_lit 5) cert137 cert82 (@BoundCore.R_of_eq true (nat_lit 5)
          cert137 (@BoundCore.v_lit (@s) (nat_lit 5))) (@_root_.Nat.le_of_lt cert137 cert82 (@BoundCore.lt_of_dom (@s)
          cert136 cert76 cert95)));
        let +zeta cert148 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert149 := (@BoundCore.v (@s) cert148);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert37 (nat_lit 5)) cert45
          cert62 (@BoundCore.R_add (@s) true cert37 (nat_lit 5) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 114)) (nat_lit 114) (nat_lit 1) (@BoundCore.R_mul (@s) true (nat_lit 3) cert36 cert68
          (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 38)) cert75 (@BoundCore.R_add (@s) true cert18 cert35 cert76 (nat_lit 1) (nat_lit 37) cert98
          (@BoundCore.R_add (@s) true cert31 (nat_lit 5) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 36)) (nat_lit 36) (nat_lit 1) (@BoundCore.R_mul (@s) true (nat_lit 3) cert30 cert68 (@BoundCore.G.mk
          (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 12)) cert75 (@BoundCore.R_add (@s) true cert18 cert29 cert76 (nat_lit 1) (nat_lit 11) cert98
          (@BoundCore.R_add (@s) true cert28 (nat_lit 1) (@BoundCore.G.mk (nat_lit 0) (nat_lit
          10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit
          0) (nat_lit 10)) (nat_lit 10) (nat_lit 1) (@BoundCore.R_add (@s) true cert27 cert27 (@BoundCore.G.mk (nat_lit 0)
          (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 5)) (nat_lit 5) (nat_lit 5) cert131 cert131) cert125))) cert142))) cert142)
          (@_root_.Nat.le_trans cert45 cert149 cert62 (@_root_.Nat.le_of_lt cert45 cert149 (@BoundCore.lt_of_dom (@s)
          cert44 cert148 cert95)) (@BoundCore.R_of_eq false cert62 cert149 (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
  · let := Fintype.ofFinite L.D
    have m := ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
      (fun b => if b then 1 else 0) (by decide)
    have c : (tiny L.D).Emits w rowC.src k (fun r => L.charge (P.base r)) :=
      Emits.dense (fun d => ((h.charge d).comp base).mono rk)
        (fun r d => h.charge_small _ _) (by rw [← Nat.card_eq_fintype_card]; exact (
            let +zeta cert9 := (@_root_.Nat.card (@Loom.D (@s) (@L)));
            let +zeta cert14 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 1) (nat_lit 0) (nat_lit 1));
            let +zeta cert15 := (@BoundCore.v (@s) cert14);
            let +zeta cert17 := (@Scale.loomBudget (@s));
            let +zeta cert26 := (@Scale.B (@s) (nat_lit 1));
            let +zeta cert43 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
            let +zeta cert44 := (@BoundCore.v (@s) cert43);
            (@_root_.Nat.le_trans cert9 cert15 cert17 (@BoundCore.R_trans true cert9 cert26 cert15 (@Loom.Fast.dim (@s) (@L)
              (@row) (@h)) (@BoundCore.R_of_eq true cert26 cert15 (@BoundCore.v_B (@s) (nat_lit 1)))) (@_root_.Nat.le_trans
              cert15 cert44 cert17 (@_root_.Nat.le_of_lt cert15 cert44 (@BoundCore.lt_of_dom (@s) cert14 cert43
              (@_root_.Eq.refl (@_root_.Bool) true))) (@BoundCore.R_of_eq false (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ
              (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10)
              (nat_lit 20))) cert44 (@BoundCore.v_B (@s) (nat_lit 100000000000000000000)))))))
    have p (i) : (dart.prod dart).Easy w rowC.src 1 (fun r => P.sock r i) :=
      ((self.self.prod (.const i)).prod (self.nbr i)).mono (by decide)
    exact (m.sumElim (c.sumElim (emits_socketCharge p le_rfl))).mono (by exact (
        let +zeta cert9 := (@Scale.loomBudget (@s));
        let +zeta cert15 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert9 (nat_lit 1));
        let +zeta cert16 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert15 cert15);
        let +zeta cert24 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) (nat_lit 1) (nat_lit 1));
        let +zeta cert25 := (@_root_.HMul.hMul ℕ ℕ ℕ (@_root_.instHMul ℕ (@_root_.instMulNat)) (nat_lit 4) cert24);
        let +zeta cert26 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert9 cert25);
        let +zeta cert33 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 6));
        let +zeta cert34 := (@BoundCore.v (@s) cert33);
        let +zeta cert51 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
          (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200)));
        let +zeta cert57 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
        let +zeta cert64 := (@BoundCore.v (@s) cert57);
        let +zeta cert67 := (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ
          (@_root_.NPow.toPow ℕ (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 20))) cert64
          (@BoundCore.v_B (@s) (nat_lit 100000000000000000000)));
        let +zeta cert69 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
        let +zeta cert70 := (@BoundCore.v (@s) cert69);
        let +zeta cert73 := (@BoundCore.R_of_eq true (nat_lit 1) cert70 (@BoundCore.v_lit (@s) (nat_lit 1)));
        let +zeta cert78 := (@_root_.Eq.refl (@_root_.Bool) true);
        let +zeta cert82 := (@BoundCore.R_add (@s) true cert9 (nat_lit 1) cert57 (nat_lit 1) (nat_lit 1) cert67
          (@BoundCore.R_trans true (nat_lit 1) cert70 cert64 cert73 (@_root_.Nat.le_of_lt cert70 cert64
          (@BoundCore.lt_of_dom (@s) cert69 cert57 cert78))));
        let +zeta cert85 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 8));
        let +zeta cert86 := (@BoundCore.v (@s) cert85);
        let +zeta cert88 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4));
        let +zeta cert101 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
          (nat_lit 0) (nat_lit 1));
        let +zeta cert102 := (@BoundCore.v (@s) cert101);
        (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert16 cert26) cert34
          cert51 (@BoundCore.R_add (@s) true cert16 cert26 (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000)
          (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 2) (@BoundCore.R_add (@s) true cert15 cert15 (@BoundCore.G.mk
          (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 2) cert82 cert82)
          (@BoundCore.R_add (@s) true cert9 cert25 cert57 (nat_lit 1) (nat_lit 1) cert67 (@BoundCore.R_trans true cert25
          cert86 cert64 (@BoundCore.R_mul (@s) true (nat_lit 4) cert24 cert88 (@BoundCore.G.mk (nat_lit 0) (nat_lit 0)
          (nat_lit 0) (nat_lit 2)) (@BoundCore.R_of_eq true (nat_lit 4) (@BoundCore.v (@s) cert88) (@BoundCore.v_lit (@s)
          (nat_lit 4))) (@BoundCore.R_add (@s) true (nat_lit 1) (nat_lit 1) cert69 (nat_lit 1) (nat_lit 1) cert73 cert73))
          (@_root_.Nat.le_of_lt cert86 cert64 (@BoundCore.lt_of_dom (@s) cert85 cert57 cert78))))) (@_root_.Nat.le_trans
          cert34 cert102 cert51 (@_root_.Nat.le_of_lt cert34 cert102 (@BoundCore.lt_of_dom (@s) cert33 cert101 cert78))
          (@BoundCore.R_of_eq false cert51 cert102 (@BoundCore.v_B (@s) (nat_lit
          100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
  · exact ((ticket_easy (.const true) (.id _) (fun _ => -1) (by decide)).inl _).mono
      (by exact (
          let +zeta cert9 := (@Scale.loomBudget (@s));
          let +zeta cert15 := (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert9 (nat_lit 1));
          let +zeta cert22 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 4));
          let +zeta cert23 := (@BoundCore.v (@s) cert22);
          let +zeta cert40 := (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 200)));
          let +zeta cert45 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1));
          let +zeta cert52 := (@BoundCore.v (@s) cert45);
          let +zeta cert57 := (@BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1));
          let +zeta cert58 := (@BoundCore.v (@s) cert57);
          let +zeta cert66 := (@_root_.Eq.refl (@_root_.Bool) true);
          let +zeta cert70 := (@BoundCore.R_add (@s) true cert9 (nat_lit 1) cert45 (nat_lit 1) (nat_lit 1)
            (@BoundCore.R_of_eq true (@Scale.B (@s) (@_root_.HPow.hPow ℕ ℕ ℕ (@_root_.instHPow ℕ ℕ (@_root_.NPow.toPow ℕ
            (@_root_.Monoid.toNPow ℕ (@_root_.Nat.instMonoid)))) (nat_lit 10) (nat_lit 20))) cert52 (@BoundCore.v_B (@s)
            (nat_lit 100000000000000000000))) (@BoundCore.R_trans true (nat_lit 1) cert58 cert52 (@BoundCore.R_of_eq true
            (nat_lit 1) cert58 (@BoundCore.v_lit (@s) (nat_lit 1))) (@_root_.Nat.le_of_lt cert58 cert52 (@BoundCore.lt_of_dom
            (@s) cert57 cert45 cert66))));
          let +zeta cert73 := (@BoundCore.G.mk (nat_lit 0) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
            (nat_lit 0) (nat_lit 1));
          let +zeta cert74 := (@BoundCore.v (@s) cert73);
          (@_root_.Nat.le_trans (@_root_.HAdd.hAdd ℕ ℕ ℕ (@_root_.instHAdd ℕ (@_root_.instAddNat)) cert15 cert15) cert23
            cert40 (@BoundCore.R_add (@s) true cert15 cert15 (@BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000)
            (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 2) cert70 cert70) (@_root_.Nat.le_trans cert23 cert74 cert40
            (@_root_.Nat.le_of_lt cert23 cert74 (@BoundCore.lt_of_dom (@s) cert22 cert73 cert66)) (@BoundCore.R_of_eq false
            cert40 cert74 (@BoundCore.v_B (@s) (nat_lit
            100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

theorem exists_soup [HasMeso] (h : L.Fast row) (hr : L.Regular) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, A.val x = L.val x := by
  have hm : 2^row.len ≤ s.mesoNames :=
    Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := HasMeso.scheme s
  let P : L.CutParams := ⟨sep, row.embedFin hm⟩
  exact ⟨P.soup, P.smallA hr h.dim, fastA h P ((easy_embedFin_iff hm).mpr), P.soup_val hr⟩

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
