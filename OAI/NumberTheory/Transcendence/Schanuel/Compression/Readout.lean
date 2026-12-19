module

public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Readout
import OAI.NumberTheory.Transcendence.Schanuel.Compression.BlockCode
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Trace
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

-- MathDB adaptation. Explicit proofs below replace the upstream tactic calls.
/-!
# Readout assembly: heating coordinates of a cut

A cut is first made by packing, and then read using heat (GHZ). Exact
nested cuts give simultaneous product coordinates, so we can compute
distances without any error; and nesting up to a permutation of vanishing
support fraction suffices, since such a permutation acts trivially. For
readings of refined statistics, we use a third common cut to get nesting.
This implies uniqueness; equivariance and products follow from how the
cut codes transform.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
namespace Compression
namespace Heat

open Filter Topology Presentation Circuit
open scoped Alphabet

variable {ι : Type} {w : ThermalScale ι}

def post (w : ThermalScale ι) (Y : ι → Type) [∀ i, Alphabet (Y i)] : ThermalReg w :=
  letI : ∀ i, Fintype (Y i) := fun _ => Fintype.ofFinite _
  letI : ∀ i, DecidableEq (Y i) := fun _ => Classical.typeDecidableEq _
  ThermalReg.mkOf w Y

lemma dyadic (w : ThermalScale ι) (Y : ι → Type) [∀ i, Alphabet (Y i)] :
    (post w Y).Dyadic := by
  intro i
  rw [← Nat.card_eq_fintype_card]
  exact Alphabet.card (X := Y i)

variable (B : Pattern w)

def scale : Scale ι where
  base := w.U
  length i := 2 ^ B.bits i
  large := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp B.tendsto_bits

structure Calibration (X : ThermalReg w) (r : ℝ) : Prop where
  dyadic : X.Dyadic
  rate : X.HasRate (2 / (B.k ^ 2 * Real.log B.k) * r)

lemma cal_block (X : Type) [Alphabet X] : Calibration B (B.block X) (width X) :=
  ⟨B.dyadic_block _, B.hasRate_block _⟩

variable {B}

lemma Calibration.warm {X : ThermalReg w} {r : ℝ} (h : Calibration B X r) : X.Warm := h.rate.warm h.dyadic

lemma Calibration.tail {T K : ThermalReg w} {r k : ℝ} (t : Calibration B T r) (s : Calibration B K k)
    {Y : ι → Type} [∀ i, Alphabet (Y i)] (e : ∀ i, T i ≃ K i × Y i) :
    Calibration B (post w Y) (r - k) := by
  refine ⟨Heat.dyadic w Y, ?_⟩
  have h := t.rate.equiv (Y := K ◇ post w Y) e
  rw [mul_sub]
  refine (Tendsto.sub h s.rate).congr fun i => ?_
  rw [show (K ◇ post w Y).dim i = _ from Frame.dim_prod K.toFrame (post w Y).toFrame i,
    Real.log_mul (K.dim_pos i).ne' ((post w Y).dim_pos i).ne']
  ring

variable (E : ThermalSystem w)

def heat (B : Pattern w) (X : ThermalReg w) (b t : ℝ) : E X :=
  E.ghz X (B.k * b) (B.k * t)

variable {b l t l' t' : ℝ}

lemma heat_merge (B : Pattern w) {T X Y : ThermalReg w} (hx : X.Warm) (hy : Y.Warm)
    (e : ∀ i, X i × Y i ≃ T i) (ht : b ≤ t) :
    heat E B T b t = run (MatrixIso.perm e) (heat E B X b t ⊠ heat E B Y b t) := by
  unfold heat
  rw [E.pack_ghz hx hy (B.kmul ht), E.run_ghz _ (hx.pair hy) (B.kmul ht)]

lemma dist_heat_sq {X : ThermalReg w} {r : ℝ} (c : Calibration B X r) (ht : b ≤ t) (ht' : b ≤ t') :
    dist (heat E B X b t) (heat E B X b t') ^ 2 * Real.log B.k =
      (t - t') ^ 2 * r := by
  unfold heat
  rw [E.dist_ghz_sq c.warm (B.kmul ht) (B.kmul ht'), c.rate.rate]
  have := B.pos
  have := B.log_pos
  field_simp
  ring

/-- A relabeling that preserves the hotter key is free; here with
heterogeneous tails. -/
lemma heat_change (B : Pattern w) {K Y Z : ThermalReg w} (hk : K.Warm) (hy : Y.Warm)
    (e : ∀ i, K i × Y i ≃ K i × Z i)
    (he : ∀ i p, (e i p).1 = p.1)
    (hl : b ≤ l) (ht : l ≤ t) :
    run (MatrixIso.perm e) (heat E B K b t ⊠ heat E B Y b l) =
      heat E B K b t ⊠ heat E B Z b l := by
  choose f d split using fun i => byKey_tail (e i) (he i)
  have gate : (MatrixIso.perm e : K ◇ Y ⇝ K ◇ Z) =
      ((MatrixIso.perm (fun i => byKey (f i)) : K ◇ Y ⇝ K ◇ Y) ⨟
      (idG ⨷ MatrixIso.perm d) : K ◇ Y ⇝ K ◇ Z) := by
    refine (
        let cert8 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
        let cert10 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
        let cert13 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 (@K) (@Y));
        let cert15 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 (@K) (@Z));
        let cert49 := (@fun (xarg1 : (@ι)) => let cert25 := (@Schanuel.Presentation.Frame.idx (@ι)
          (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) (@K))) (@xarg1));
        let cert28 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) (@Y))) (@xarg1));
        let cert48 := (@Schanuel.byKey cert25 cert28 (@f (@xarg1)));
        cert48);
        let cert50 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert13 cert13 cert49);
        let cert53 := (@Schanuel.Circuit.GateSystem.idG cert8 cert10 (@K));
        let cert57 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) (@Y) (@Z) (@d));
        let cert58 := (@Schanuel.Circuit.GateSystem.par cert8 cert10 (@K) (@Y) (@K) (@Z) cert53 cert57);
        (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert13 cert15 (@Schanuel.Presentation.MatrixIso.perm
          (@ι) (@w) cert13 cert15 (@e)) (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert13 cert13 cert15 cert50 cert58)
          (@e) (@fun (xarg1 : (@ι)) => let cert63 := (@Schanuel.Presentation.Frame.idx (@ι)
          (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert13)) (@xarg1));
        let cert25 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) (@K))) (@xarg1));
        let cert28 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) (@Y))) (@xarg1));
        let cert48 := (@Schanuel.byKey cert25 cert28 (@f (@xarg1)));
        let cert69 := (@_root_.Equiv.refl cert25);
        let cert71 := (@_root_.Equiv.prodCongr cert25 cert25 cert28 (@Schanuel.Presentation.Frame.idx (@ι)
          (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) (@Z))) (@xarg1))
          cert69 (@d (@xarg1)));
        (@_root_.Equiv.trans cert63 cert63 (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert15)) (@xarg1)) cert48 cert71))
          (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert13 cert15 (@e))
          (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert13 cert13 cert15 cert50 cert58 cert49 (@fun
          (xarg1 : (@ι)) => let cert25 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) (@K))) (@xarg1));
        let cert28 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) (@Y))) (@xarg1));
        let cert69 := (@_root_.Equiv.refl cert25);
        let cert71 := (@_root_.Equiv.prodCongr cert25 cert25 cert28 (@Schanuel.Presentation.Frame.idx (@ι)
          (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) (@Z))) (@xarg1))
          cert69 (@d (@xarg1)));
        cert71) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert13 cert13 cert49)
          (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) (@K) (@K) (@Y) (@Z) cert53 cert57 (@fun (xarg1 :
          (@ι)) => let cert25 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) (@K))) (@xarg1));
        let cert69 := (@_root_.Equiv.refl cert25);
        cert69) (@d) (@Schanuel.Presentation.MatrixIso.perm_idG (@ι) (@w) (@K))
          (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) (@Y) (@Z) (@d)))) ?_))
    intro i x
    exact DFunLike.congr_fun (split i) x
  unfold heat
  rw [gate, run_seq, E.ghz_ctrl _ (fun _ _ => rfl) hk hy le_rfl (B.kmul hl) (B.kmul ht),
    run_par, run_id, E.run_ghz _ hy (B.kmul hl)]

/-! ## Reading a cut -/

variable {X Y : Type} {p q : ℝ}

def Key (P : Cuts (scale B) X) : ThermalReg w :=
  post w fun i => (P i).K

def Tail (P : Cuts (scale B) X) : ThermalReg w :=
  post w fun i => (P i).C

variable [Alphabet X] [Alphabet Y] {P Q : Cuts (scale B) X}

def out (P : Cuts (scale B) X) (i : ι) : Key P i × Tail P i ≃ B.block X i :=
  (P i).chart.symm

omit [Alphabet X] in
lemma key_cal (r : Rate P p) : Calibration B (Key P) p := by
  refine ⟨dyadic w _, ?_⟩
  refine (B.law.mul r).congr fun i => ?_
  rw [Frame.dim, ← Nat.card_eq_fintype_card]
  change _ * (width (Key P i) / (↑(2 ^ B.bits i : ℕ) : ℝ)) = _ * width (Key P i)
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_assoc, mul_div_cancel₀ _ (by positivity)]

lemma tail_cal (r : Rate P p) : Calibration B (Tail P) (width X - p) :=
  (cal_block B X).tail (key_cal r) (fun i => (P i).chart)

def sample (P : Cuts (scale B) X) (b l t : ℝ) : E (B.block X) :=
  run (MatrixIso.perm (out P)) (heat E B (Key P) b t ⊠ heat E B (Tail P) b l)

lemma sample_diag (r : Rate P p) (ht : b ≤ t) :
    sample E P b t t = B.ghz E X b t :=
  (heat_merge E B (key_cal r).warm (tail_cal r).warm (out P) ht).symm

/-- Compute through any alternate chart that preserves the key. -/
lemma sample_via (r : Rate P p) {Z : ThermalReg w} (hz : Z.Warm)
    (e : ∀ i, Key P i × Z i ≃ B.block X i) (he : ∀ i a, (P i).key (e i a) = a.1)
    (hl : b ≤ l) (ht : l ≤ t) :
    sample E P b l t = run (MatrixIso.perm e) (heat E B (Key P) b t ⊠ heat E B Z b l) := by
  let g (i) := (e i).trans (out P i).symm
  rw [sample, ← heat_change E B (key_cal r).warm hz (Z := Tail P) g he hl ht, ← run_seq]
  apply congrArg (fun gate => run gate _)
  refine (
      let cert8 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
      let cert10 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
      let cert21 := (@Schanuel.Compression.Heat.Key (@ι) (@w) (@B) (@X) (@P));
      let cert23 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert21 (@Z));
      let cert28 := (@Schanuel.Pattern.block (@ι) (@w) (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))));
      let cert32 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert21 (@Schanuel.Compression.Heat.Tail (@ι) (@w)
        (@B) (@X) (@P)));
      let cert54 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert23 cert32 (@g));
      let cert56 := (@Schanuel.Compression.Heat.out (@ι) (@w) (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))) (@P));
      let cert57 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert32 cert28 cert56);
      (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert23 cert28 (@Schanuel.Circuit.GateSystem.seq cert8
        cert10 cert23 cert32 cert28 cert54 cert57) (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert23 cert28 (@e))
        (@fun (xarg1 : (@ι)) => (@_root_.Equiv.trans (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1))
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert32)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1))
        (@g (@xarg1)) (@Schanuel.Compression.Heat.out (@ι) (@w) (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (@P) (@xarg1)))) (@e) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert23 cert32 cert28 cert54
        cert57 (@g) cert56 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert23 cert32 (@g))
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert32 cert28 cert56))
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert23 cert28 (@e)) ?_))
  intro i a
  exact (out P i).apply_symm_apply (e i a)

lemma sample_run (P : Cuts (scale B) X) (e : ∀ i, B.block X i ≃ B.block Y i)
    (b l t : ℝ) :
    run (MatrixIso.perm e) (sample E P b l t) =
      sample E (fun i => (P i).pre (e i).symm) b l t := by
  rw [sample, ← run_seq, MatrixIso.perm_seq, sample]
  rfl

lemma sample_prod {R : Cuts (scale B) Y}
    (r : Rate P p) (s : Rate R q) (hl : b ≤ l) (ht : l ≤ t) :
    sample E (P.prod R) b l t = run (B.zip X Y) (sample E P b l t ⊠ sample E R b l t) := by
  -- The label types agree definitionally (posts need not).
  let k (i) : Key P i × Key R i ≃ Key (P.prod R) i := Equiv.refl _
  let c (i) : Tail P i × Tail R i ≃ Tail (P.prod R) i := Equiv.refl _
  unfold sample
  rw [heat_merge E B (key_cal r).warm (key_cal s).warm (T := Key (P.prod R)) k (hl.trans ht),
    heat_merge E B (tail_cal r).warm (tail_cal s).warm (T := Tail (P.prod R)) c hl]
  change _ = _
  refine (
      let cert7 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
      let cert9 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
      let cert21 := (@Schanuel.Compression.Heat.Key (@ι) (@w) (@B) (@X) (@P));
      let cert25 := (@Schanuel.Compression.Heat.Key (@ι) (@w) (@B) (@Y) (@R));
      let cert26 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert21 cert25);
      let cert28 := (@Schanuel.Compression.Heat.Tail (@ι) (@w) (@B) (@X) (@P));
      let cert29 := (@Schanuel.Compression.Heat.Tail (@ι) (@w) (@B) (@Y) (@R));
      let cert30 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert28 cert29);
      let cert31 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert26 cert30);
      let cert32 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert21 cert28);
      let cert33 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert25 cert29);
      let cert34 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert32 cert33);
      let cert37 := (@_root_.Prod (@X) (@Y));
      let cert44 := (@Schanuel.Alphabet.instProd (@X) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X))) (inferInstanceAs
        (@Schanuel.Alphabet (@Y))));
      let cert45 := (@Schanuel.Pattern.block (@ι) (@w) (@B) cert37 cert44);
      let cert50 := (@Schanuel.ThermalSystem.state (@ι) (@w) (@E));
      let cert52 := (@Schanuel.ThermalSystem.wires (@ι) (@w) (@E));
      let cert55 := (@Schanuel.Compression.Cuts.prod (@X) (@Y) (@ι) (@Schanuel.Compression.Heat.scale (@ι) (@w) (@B))
        (@P) (@R));
      let cert56 := (@Schanuel.Compression.Heat.Key (@ι) (@w) (@B) cert37 cert55);
      let cert57 := (@Schanuel.Compression.Heat.Tail (@ι) (@w) (@B) cert37 cert55);
      let cert58 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert56 cert57);
      let cert80 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert26 cert56 (@k));
      let cert96 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert30 cert57 (@c));
      let cert97 := (@Schanuel.Circuit.GateSystem.par cert7 cert9 cert26 cert30 cert56 cert57 cert80 cert96);
      let cert100 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert58 cert45 (@Schanuel.Compression.Heat.out (@ι)
        (@w) (@B) cert37 cert44 cert55));
      let cert102 := (@Schanuel.Pattern.block (@ι) (@w) (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))));
      let cert103 := (@Schanuel.Pattern.block (@ι) (@w) (@B) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@Y))));
      let cert104 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert102 cert103);
      let cert106 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert32 cert102 (@Schanuel.Compression.Heat.out (@ι)
        (@w) (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))) (@P)));
      let cert108 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert33 cert103 (@Schanuel.Compression.Heat.out (@ι)
        (@w) (@B) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@Y))) (@R)));
      let cert109 := (@Schanuel.Circuit.GateSystem.par cert7 cert9 cert32 cert33 cert102 cert103 cert106 cert108);
      let cert111 := (@Schanuel.Pattern.zip (@ι) (@w) (@B) (@X) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@Y))));
      let cert113 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert28 cert33);
      let cert114 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert21 cert113);
      let cert115 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert25 cert30);
      let cert116 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert21 cert115);
      let cert118 := (@Schanuel.Circuit.GateSystem.assocG cert7 cert9 cert21 cert25 cert30);
      let cert120 := (@Schanuel.Circuit.GateSystem.idG cert7 cert9 cert21);
      let cert121 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert25 cert28);
      let cert122 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert121 cert29);
      let cert124 := (@Schanuel.Circuit.GateSystem.assocG cert7 cert9 cert25 cert28 cert29);
      let cert125 := (@Schanuel.Circuit.GateSystem.invG cert7 cert9 cert122 cert115 cert124);
      let cert126 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert28 cert25);
      let cert127 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert126 cert29);
      let cert129 := (@Schanuel.Circuit.GateSystem.swapG cert7 cert9 cert25 cert28);
      let cert130 := (@Schanuel.Circuit.GateSystem.idG cert7 cert9 cert29);
      let cert131 := (@Schanuel.Circuit.GateSystem.par cert7 cert9 cert121 cert29 cert126 cert29 cert129 cert130);
      let cert132 := (@Schanuel.Circuit.GateSystem.assocG cert7 cert9 cert28 cert25 cert29);
      let cert133 := (@Schanuel.Circuit.GateSystem.seq cert7 cert9 cert122 cert127 cert113 cert131 cert132);
      let cert134 := (@Schanuel.Circuit.GateSystem.seq cert7 cert9 cert115 cert122 cert113 cert125 cert133);
      let cert135 := (@Schanuel.Circuit.GateSystem.par cert7 cert9 cert21 cert115 cert21 cert113 cert120 cert134);
      let cert136 := (@Schanuel.Circuit.GateSystem.seq cert7 cert9 cert31 cert116 cert114 cert118 cert135);
      let cert137 := (@Schanuel.Circuit.GateSystem.assocG cert7 cert9 cert21 cert28 cert33);
      let cert138 := (@Schanuel.Circuit.GateSystem.invG cert7 cert9 cert34 cert114 cert137);
      let cert142 := (@Schanuel.Circuit.Wires.toWiring cert7 cert9 cert50 cert52);
      let cert147 := (@Schanuel.Compression.Heat.heat (@ι) (@w) (@E) (@B) cert21 (@b) (@t));
      let cert148 := (@Schanuel.Compression.Heat.heat (@ι) (@w) (@E) (@B) cert25 (@b) (@t));
      let cert149 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert21 cert25 cert147 cert148);
      let cert151 := (@Schanuel.Compression.Heat.heat (@ι) (@w) (@E) (@B) cert28 (@b) (@l));
      let cert152 := (@Schanuel.Compression.Heat.heat (@ι) (@w) (@E) (@B) cert29 (@b) (@l));
      let cert153 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert28 cert29 cert151 cert152);
      let cert154 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert26 cert30 cert149 cert153);
      let cert155 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert21 cert28 cert147 cert151);
      let cert156 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert25 cert29 cert148 cert152);
      let cert157 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert32 cert33 cert155 cert156);
      let cert159 := (@Schanuel.Circuit.Wiring.run cert7 cert9 cert50 cert142 cert26 cert56 cert80 cert149);
      let cert160 := (@Schanuel.Circuit.Wiring.run cert7 cert9 cert50 cert142 cert30 cert57 cert96 cert153);
      let cert161 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert56 cert57 cert159 cert160);
      let cert163 := (@Schanuel.Circuit.Wiring.run cert7 cert9 cert50 cert142 cert32 cert102 cert106 cert155);
      let cert164 := (@Schanuel.Circuit.Wiring.run cert7 cert9 cert50 cert142 cert33 cert103 cert108 cert156);
      let cert165 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert102 cert103 cert163 cert164);
      let cert184 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert28 cert33 cert151 cert156);
      let cert185 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert21 cert113 cert147 cert184);
      let cert186 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert25 cert30 cert148 cert153);
      let cert192 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert25 cert28 cert148 cert151);
      let cert193 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert121 cert29 cert192 cert152);
      let cert197 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert28 cert25 cert151 cert148);
      (@Schanuel.Circuit.Checks.finished_state cert7 cert9 cert31 cert34 cert45 cert50 cert52
        (@Schanuel.Circuit.GateSystem.seq cert7 cert9 cert31 cert58 cert45 cert97 cert100)
        (@Schanuel.Circuit.GateSystem.seq cert7 cert9 cert34 cert104 cert45 cert109 cert111)
        (@Schanuel.Circuit.GateSystem.seq cert7 cert9 cert31 cert114 cert34 cert136 cert138) cert154 cert157
        (@Schanuel.Circuit.Wiring.run cert7 cert9 cert50 cert142 cert58 cert45 cert100 cert161)
        (@Schanuel.Circuit.Wiring.run cert7 cert9 cert50 cert142 cert104 cert45 cert111 cert165)
        (@Schanuel.Circuit.Checks.ev_compile cert7 cert9 cert31 cert58 cert45 cert50 cert52 cert97 cert154 cert161
        cert100 (@Schanuel.Circuit.Checks.ev_par cert7 cert9 cert26 cert30 cert56 cert57 cert50 cert52 cert80 cert96
        cert149 cert153 cert159 cert160 (@_root_.Eq.refl (@Schanuel.ThermalSystem.state (@ι) (@w) (@E) cert56) cert159)
        (@_root_.Eq.refl (@Schanuel.ThermalSystem.state (@ι) (@w) (@E) cert57) cert160)))
        (@Schanuel.Circuit.Checks.ev_compile cert7 cert9 cert34 cert104 cert45 cert50 cert52 cert109 cert157 cert165
        cert111 (@Schanuel.Circuit.Checks.ev_par cert7 cert9 cert32 cert33 cert102 cert103 cert50 cert52 cert106 cert108
        cert155 cert156 cert163 cert164 (@_root_.Eq.refl (@Schanuel.ThermalSystem.state (@ι) (@w) (@E) cert102) cert163)
        (@_root_.Eq.refl (@Schanuel.ThermalSystem.state (@ι) (@w) (@E) cert103) cert164))) ?_
        (@Schanuel.Circuit.Checks.ev_seq cert7 cert9 cert31 cert114 cert34 cert50 cert52 cert136 cert138 cert154 cert185
        cert157 (@Schanuel.Circuit.Checks.ev_seq cert7 cert9 cert31 cert116 cert114 cert50 cert52 cert118 cert135 cert154
        (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert21 cert115 cert147 cert186) cert185
        (@Schanuel.Circuit.Wires.run_assoc cert7 cert9 cert50 cert52 cert21 cert25 cert30 cert147 cert148 cert153)
        (@Schanuel.Circuit.Checks.ev_par cert7 cert9 cert21 cert115 cert21 cert113 cert50 cert52 cert120 cert134 cert147
        cert186 cert147 cert184 (@Schanuel.Circuit.Wires.run_id cert7 cert9 cert50 cert52 cert21 cert147)
        (@Schanuel.Circuit.Checks.ev_seq cert7 cert9 cert115 cert122 cert113 cert50 cert52 cert125 cert133 cert186
        cert193 cert184 (@Schanuel.Circuit.Checks.ev_inv cert7 cert9 cert122 cert115 cert50 cert52 cert124 cert193
        cert186 (@Schanuel.Circuit.Wires.run_assoc cert7 cert9 cert50 cert52 cert25 cert28 cert29 cert148 cert151
        cert152)) (@Schanuel.Circuit.Checks.ev_seq cert7 cert9 cert122 cert127 cert113 cert50 cert52 cert131 cert132
        cert193 (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert50 cert142 cert126 cert29 cert197 cert152) cert184
        (@Schanuel.Circuit.Checks.ev_par cert7 cert9 cert121 cert29 cert126 cert29 cert50 cert52 cert129 cert130 cert192
        cert152 cert197 cert152 (@Schanuel.Circuit.Wires.run_swap cert7 cert9 cert50 cert52 cert25 cert28 cert148
        cert151) (@Schanuel.Circuit.Wires.run_id cert7 cert9 cert50 cert52 cert29 cert152))
        (@Schanuel.Circuit.Wires.run_assoc cert7 cert9 cert50 cert52 cert28 cert25 cert29 cert151 cert148 cert152)))))
        (@Schanuel.Circuit.Checks.ev_inv cert7 cert9 cert34 cert114 cert50 cert52 cert137 cert157 cert185
        (@Schanuel.Circuit.Wires.run_assoc cert7 cert9 cert50 cert52 cert21 cert28 cert33 cert147 cert151 cert156)))))
  refine (
      let cert8 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
      let cert10 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
      let cert21 := (@Schanuel.Compression.Heat.Key (@ι) (@w) (@B) (@X) (@P));
      let cert25 := (@Schanuel.Compression.Heat.Key (@ι) (@w) (@B) (@Y) (@R));
      let cert26 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert21 cert25);
      let cert28 := (@Schanuel.Compression.Heat.Tail (@ι) (@w) (@B) (@X) (@P));
      let cert29 := (@Schanuel.Compression.Heat.Tail (@ι) (@w) (@B) (@Y) (@R));
      let cert30 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert28 cert29);
      let cert31 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert26 cert30);
      let cert34 := (@_root_.Prod (@X) (@Y));
      let cert41 := (@Schanuel.Alphabet.instProd (@X) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X))) (inferInstanceAs
        (@Schanuel.Alphabet (@Y))));
      let cert42 := (@Schanuel.Pattern.block (@ι) (@w) (@B) cert34 cert41);
      let cert45 := (@Schanuel.Compression.Cuts.prod (@X) (@Y) (@ι) (@Schanuel.Compression.Heat.scale (@ι) (@w) (@B))
        (@P) (@R));
      let cert46 := (@Schanuel.Compression.Heat.Key (@ι) (@w) (@B) cert34 cert45);
      let cert47 := (@Schanuel.Compression.Heat.Tail (@ι) (@w) (@B) cert34 cert45);
      let cert48 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert46 cert47);
      let cert70 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert26 cert46 (@k));
      let cert86 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert30 cert47 (@c));
      let cert87 := (@Schanuel.Circuit.GateSystem.par cert8 cert10 cert26 cert30 cert46 cert47 cert70 cert86);
      let cert89 := (@Schanuel.Compression.Heat.out (@ι) (@w) (@B) cert34 cert41 cert45);
      let cert90 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert48 cert42 cert89);
      let cert92 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert21 cert28);
      let cert93 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert25 cert29);
      let cert94 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert92 cert93);
      let cert95 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert28 cert93);
      let cert96 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert21 cert95);
      let cert97 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert25 cert30);
      let cert98 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert21 cert97);
      let cert100 := (@Schanuel.Circuit.GateSystem.assocG cert8 cert10 cert21 cert25 cert30);
      let cert102 := (@Schanuel.Circuit.GateSystem.idG cert8 cert10 cert21);
      let cert103 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert25 cert28);
      let cert104 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert103 cert29);
      let cert106 := (@Schanuel.Circuit.GateSystem.assocG cert8 cert10 cert25 cert28 cert29);
      let cert107 := (@Schanuel.Circuit.GateSystem.invG cert8 cert10 cert104 cert97 cert106);
      let cert108 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert28 cert25);
      let cert109 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert108 cert29);
      let cert111 := (@Schanuel.Circuit.GateSystem.swapG cert8 cert10 cert25 cert28);
      let cert112 := (@Schanuel.Circuit.GateSystem.idG cert8 cert10 cert29);
      let cert113 := (@Schanuel.Circuit.GateSystem.par cert8 cert10 cert103 cert29 cert108 cert29 cert111 cert112);
      let cert114 := (@Schanuel.Circuit.GateSystem.assocG cert8 cert10 cert28 cert25 cert29);
      let cert115 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert104 cert109 cert95 cert113 cert114);
      let cert116 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert97 cert104 cert95 cert107 cert115);
      let cert117 := (@Schanuel.Circuit.GateSystem.par cert8 cert10 cert21 cert97 cert21 cert95 cert102 cert116);
      let cert118 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert31 cert98 cert96 cert100 cert117);
      let cert119 := (@Schanuel.Circuit.GateSystem.assocG cert8 cert10 cert21 cert28 cert93);
      let cert120 := (@Schanuel.Circuit.GateSystem.invG cert8 cert10 cert94 cert96 cert119);
      let cert121 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert31 cert96 cert94 cert118 cert120);
      let cert122 := (@Schanuel.Pattern.block (@ι) (@w) (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))));
      let cert123 := (@Schanuel.Pattern.block (@ι) (@w) (@B) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@Y))));
      let cert124 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert122 cert123);
      let cert125 := (@Schanuel.Compression.Heat.out (@ι) (@w) (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (@P));
      let cert126 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert92 cert122 cert125);
      let cert127 := (@Schanuel.Compression.Heat.out (@ι) (@w) (@B) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@Y)))
        (@R));
      let cert128 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert93 cert123 cert127);
      let cert129 := (@Schanuel.Circuit.GateSystem.par cert8 cert10 cert92 cert93 cert122 cert123 cert126 cert128);
      let cert131 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@B) (@X) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@Y))));
      let cert132 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert124 cert42 cert131);
      let cert133 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert94 cert124 cert42 cert129 cert132);
      (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert31 cert42 (@Schanuel.Circuit.GateSystem.seq cert8
        cert10 cert31 cert48 cert42 cert87 cert90) (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert31 cert94 cert42
        cert121 cert133) (@fun (xarg1 : (@ι)) => let cert138 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert31)) (@xarg1));
      let cert144 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert42)) (@xarg1));
      let cert151 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert30)) (@xarg1));
      let cert154 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert46)) (@xarg1))
        cert151 (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert47)) (@xarg1)) (@k (@xarg1)) (@c (@xarg1)));
      (@_root_.Equiv.trans cert138 (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert48)) (@xarg1)) cert144 cert154
        (@Schanuel.Compression.Heat.out (@ι) (@w) (@B) cert34 cert41 cert45 (@xarg1)))) (@fun (xarg1 : (@ι)) => let
        cert138 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert31)) (@xarg1));
      let cert160 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert94)) (@xarg1));
      let cert144 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert42)) (@xarg1));
      let cert163 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert96)) (@xarg1));
      let cert59 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert62 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert151 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert30)) (@xarg1));
      let cert168 := (@_root_.Equiv.prodAssoc cert59 cert62 cert151);
      let cert171 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert97)) (@xarg1));
      let cert174 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert95)) (@xarg1));
      let cert176 := (@_root_.Equiv.refl cert59);
      let cert179 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert104)) (@xarg1));
      let cert75 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert78 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      let cert181 := (@_root_.Equiv.prodAssoc cert62 cert75 cert78);
      let cert182 := (@_root_.Equiv.symm cert179 cert171 cert181);
      let cert193 := (@_root_.Equiv.prodComm cert62 cert75);
      let cert194 := (@_root_.Equiv.refl cert78);
      let cert195 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert103)) (@xarg1)) (@Schanuel.Presentation.Frame.idx
        (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert108))
        (@xarg1)) cert78 cert78 cert193 cert194);
      let cert196 := (@_root_.Equiv.prodAssoc cert75 cert62 cert78);
      let cert197 := (@_root_.Equiv.trans cert179 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert109)) (@xarg1))
        cert174 cert195 cert196);
      let cert198 := (@_root_.Equiv.trans cert171 cert179 cert174 cert182 cert197);
      let cert199 := (@_root_.Equiv.prodCongr cert59 cert59 cert171 cert174 cert176 cert198);
      let cert200 := (@_root_.Equiv.trans cert138 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert98)) (@xarg1))
        cert163 cert168 cert199);
      let cert203 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert93)) (@xarg1));
      let cert204 := (@_root_.Equiv.prodAssoc cert59 cert75 cert203);
      let cert205 := (@_root_.Equiv.symm cert160 cert163 cert204);
      let cert206 := (@_root_.Equiv.trans cert138 cert163 cert160 cert200 cert205);
      let cert221 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert92)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert122)) (@xarg1))
        cert203 (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert123)) (@xarg1)) (@Schanuel.Compression.Heat.out (@ι) (@w)
        (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))) (@P) (@xarg1)) (@Schanuel.Compression.Heat.out (@ι) (@w)
        (@B) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@Y))) (@R) (@xarg1)));
      let cert223 := (@_root_.Equiv.trans cert160 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert124)) (@xarg1))
        cert144 cert221 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@B) (@X) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@Y))) (@xarg1)));
      (@_root_.Equiv.trans cert138 cert160 cert144 cert206 cert223)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq
        (@ι) (@w) cert31 cert48 cert42 cert87 cert90 (@fun (xarg1 : (@ι)) => let cert151 :=
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert30)) (@xarg1));
      let cert154 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert46)) (@xarg1))
        cert151 (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert47)) (@xarg1)) (@k (@xarg1)) (@c (@xarg1)));
      cert154) cert89 (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) cert26 cert46 cert30 cert47 cert70
        cert86 (@k) (@c) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert26 cert46 (@k))
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert30 cert47 (@c)))
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert48 cert42 cert89))
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert31 cert94 cert42 cert121 cert133 (@fun (xarg1 :
        (@ι)) => let cert138 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert31)) (@xarg1));
      let cert163 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert96)) (@xarg1));
      let cert160 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert94)) (@xarg1));
      let cert59 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert62 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert151 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert30)) (@xarg1));
      let cert168 := (@_root_.Equiv.prodAssoc cert59 cert62 cert151);
      let cert171 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert97)) (@xarg1));
      let cert174 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert95)) (@xarg1));
      let cert176 := (@_root_.Equiv.refl cert59);
      let cert179 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert104)) (@xarg1));
      let cert75 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert78 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      let cert181 := (@_root_.Equiv.prodAssoc cert62 cert75 cert78);
      let cert182 := (@_root_.Equiv.symm cert179 cert171 cert181);
      let cert193 := (@_root_.Equiv.prodComm cert62 cert75);
      let cert194 := (@_root_.Equiv.refl cert78);
      let cert195 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert103)) (@xarg1)) (@Schanuel.Presentation.Frame.idx
        (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert108))
        (@xarg1)) cert78 cert78 cert193 cert194);
      let cert196 := (@_root_.Equiv.prodAssoc cert75 cert62 cert78);
      let cert197 := (@_root_.Equiv.trans cert179 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert109)) (@xarg1))
        cert174 cert195 cert196);
      let cert198 := (@_root_.Equiv.trans cert171 cert179 cert174 cert182 cert197);
      let cert199 := (@_root_.Equiv.prodCongr cert59 cert59 cert171 cert174 cert176 cert198);
      let cert200 := (@_root_.Equiv.trans cert138 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert98)) (@xarg1))
        cert163 cert168 cert199);
      let cert203 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert93)) (@xarg1));
      let cert204 := (@_root_.Equiv.prodAssoc cert59 cert75 cert203);
      let cert205 := (@_root_.Equiv.symm cert160 cert163 cert204);
      let cert206 := (@_root_.Equiv.trans cert138 cert163 cert160 cert200 cert205);
      cert206) (@fun (xarg1 : (@ι)) => let cert160 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert94)) (@xarg1));
      let cert144 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert42)) (@xarg1));
      let cert203 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert93)) (@xarg1));
      let cert221 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert92)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert122)) (@xarg1))
        cert203 (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert123)) (@xarg1)) (@Schanuel.Compression.Heat.out (@ι) (@w)
        (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))) (@P) (@xarg1)) (@Schanuel.Compression.Heat.out (@ι) (@w)
        (@B) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@Y))) (@R) (@xarg1)));
      let cert223 := (@_root_.Equiv.trans cert160 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert124)) (@xarg1))
        cert144 cert221 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@B) (@X) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@Y))) (@xarg1)));
      cert223) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert31 cert96 cert94 cert118 cert120 (@fun
        (xarg1 : (@ι)) => let cert138 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert31)) (@xarg1));
      let cert163 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert96)) (@xarg1));
      let cert59 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert62 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert151 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert30)) (@xarg1));
      let cert168 := (@_root_.Equiv.prodAssoc cert59 cert62 cert151);
      let cert171 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert97)) (@xarg1));
      let cert174 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert95)) (@xarg1));
      let cert176 := (@_root_.Equiv.refl cert59);
      let cert179 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert104)) (@xarg1));
      let cert75 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert78 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      let cert181 := (@_root_.Equiv.prodAssoc cert62 cert75 cert78);
      let cert182 := (@_root_.Equiv.symm cert179 cert171 cert181);
      let cert193 := (@_root_.Equiv.prodComm cert62 cert75);
      let cert194 := (@_root_.Equiv.refl cert78);
      let cert195 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert103)) (@xarg1)) (@Schanuel.Presentation.Frame.idx
        (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert108))
        (@xarg1)) cert78 cert78 cert193 cert194);
      let cert196 := (@_root_.Equiv.prodAssoc cert75 cert62 cert78);
      let cert197 := (@_root_.Equiv.trans cert179 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert109)) (@xarg1))
        cert174 cert195 cert196);
      let cert198 := (@_root_.Equiv.trans cert171 cert179 cert174 cert182 cert197);
      let cert199 := (@_root_.Equiv.prodCongr cert59 cert59 cert171 cert174 cert176 cert198);
      let cert200 := (@_root_.Equiv.trans cert138 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert98)) (@xarg1))
        cert163 cert168 cert199);
      cert200) (@fun (xarg1 : (@ι)) => let cert160 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert94)) (@xarg1));
      let cert163 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert96)) (@xarg1));
      let cert59 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert75 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert203 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert93)) (@xarg1));
      let cert204 := (@_root_.Equiv.prodAssoc cert59 cert75 cert203);
      let cert205 := (@_root_.Equiv.symm cert160 cert163 cert204);
      cert205) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert31 cert98 cert96 cert100 cert117 (@fun
        (xarg1 : (@ι)) => let cert59 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert62 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert151 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert30)) (@xarg1));
      let cert168 := (@_root_.Equiv.prodAssoc cert59 cert62 cert151);
      cert168) (@fun (xarg1 : (@ι)) => let cert59 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert171 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert97)) (@xarg1));
      let cert174 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert95)) (@xarg1));
      let cert176 := (@_root_.Equiv.refl cert59);
      let cert179 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert104)) (@xarg1));
      let cert62 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert75 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert78 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      let cert181 := (@_root_.Equiv.prodAssoc cert62 cert75 cert78);
      let cert182 := (@_root_.Equiv.symm cert179 cert171 cert181);
      let cert193 := (@_root_.Equiv.prodComm cert62 cert75);
      let cert194 := (@_root_.Equiv.refl cert78);
      let cert195 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert103)) (@xarg1)) (@Schanuel.Presentation.Frame.idx
        (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert108))
        (@xarg1)) cert78 cert78 cert193 cert194);
      let cert196 := (@_root_.Equiv.prodAssoc cert75 cert62 cert78);
      let cert197 := (@_root_.Equiv.trans cert179 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert109)) (@xarg1))
        cert174 cert195 cert196);
      let cert198 := (@_root_.Equiv.trans cert171 cert179 cert174 cert182 cert197);
      let cert199 := (@_root_.Equiv.prodCongr cert59 cert59 cert171 cert174 cert176 cert198);
      cert199) (@Schanuel.Presentation.MatrixIso.perm_assocG (@ι) (@w) cert21 cert25 cert30)
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) cert21 cert21 cert97 cert95 cert102 cert116 (@fun
        (xarg1 : (@ι)) => let cert59 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert176 := (@_root_.Equiv.refl cert59);
      cert176) (@fun (xarg1 : (@ι)) => let cert171 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert97)) (@xarg1));
      let cert179 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert104)) (@xarg1));
      let cert174 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert95)) (@xarg1));
      let cert62 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert75 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert78 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      let cert181 := (@_root_.Equiv.prodAssoc cert62 cert75 cert78);
      let cert182 := (@_root_.Equiv.symm cert179 cert171 cert181);
      let cert193 := (@_root_.Equiv.prodComm cert62 cert75);
      let cert194 := (@_root_.Equiv.refl cert78);
      let cert195 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert103)) (@xarg1)) (@Schanuel.Presentation.Frame.idx
        (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert108))
        (@xarg1)) cert78 cert78 cert193 cert194);
      let cert196 := (@_root_.Equiv.prodAssoc cert75 cert62 cert78);
      let cert197 := (@_root_.Equiv.trans cert179 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert109)) (@xarg1))
        cert174 cert195 cert196);
      let cert198 := (@_root_.Equiv.trans cert171 cert179 cert174 cert182 cert197);
      cert198) (@Schanuel.Presentation.MatrixIso.perm_idG (@ι) (@w) cert21)
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert97 cert104 cert95 cert107 cert115 (@fun (xarg1
        : (@ι)) => let cert179 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert104)) (@xarg1));
      let cert171 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert97)) (@xarg1));
      let cert62 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert75 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert78 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      let cert181 := (@_root_.Equiv.prodAssoc cert62 cert75 cert78);
      let cert182 := (@_root_.Equiv.symm cert179 cert171 cert181);
      cert182) (@fun (xarg1 : (@ι)) => let cert179 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert104)) (@xarg1));
      let cert174 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert95)) (@xarg1));
      let cert78 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      let cert62 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert75 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert193 := (@_root_.Equiv.prodComm cert62 cert75);
      let cert194 := (@_root_.Equiv.refl cert78);
      let cert195 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert103)) (@xarg1)) (@Schanuel.Presentation.Frame.idx
        (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert108))
        (@xarg1)) cert78 cert78 cert193 cert194);
      let cert196 := (@_root_.Equiv.prodAssoc cert75 cert62 cert78);
      let cert197 := (@_root_.Equiv.trans cert179 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert109)) (@xarg1))
        cert174 cert195 cert196);
      cert197) (@Schanuel.Presentation.MatrixIso.PermTrace.stepInv (@ι) (@w) cert104 cert97 cert106 (@fun (xarg1 : (@ι))
        => let cert62 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert75 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert78 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      let cert181 := (@_root_.Equiv.prodAssoc cert62 cert75 cert78);
      cert181) (@Schanuel.Presentation.MatrixIso.perm_assocG (@ι) (@w) cert25 cert28 cert29))
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert104 cert109 cert95 cert113 cert114 (@fun (xarg1
        : (@ι)) => let cert78 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      let cert62 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert75 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert193 := (@_root_.Equiv.prodComm cert62 cert75);
      let cert194 := (@_root_.Equiv.refl cert78);
      let cert195 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert103)) (@xarg1)) (@Schanuel.Presentation.Frame.idx
        (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert108))
        (@xarg1)) cert78 cert78 cert193 cert194);
      cert195) (@fun (xarg1 : (@ι)) => let cert75 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert62 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert78 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      let cert196 := (@_root_.Equiv.prodAssoc cert75 cert62 cert78);
      cert196) (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) cert103 cert108 cert29 cert29 cert111
        cert112 (@fun (xarg1 : (@ι)) => let cert62 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert75 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert193 := (@_root_.Equiv.prodComm cert62 cert75);
      cert193) (@fun (xarg1 : (@ι)) => let cert78 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      let cert194 := (@_root_.Equiv.refl cert78);
      cert194) (@Schanuel.Presentation.MatrixIso.perm_swapG (@ι) (@w) cert25 cert28)
        (@Schanuel.Presentation.MatrixIso.perm_idG (@ι) (@w) cert29)) (@Schanuel.Presentation.MatrixIso.perm_assocG (@ι)
        (@w) cert28 cert25 cert29))))) (@Schanuel.Presentation.MatrixIso.PermTrace.stepInv (@ι) (@w) cert94 cert96
        cert119 (@fun (xarg1 : (@ι)) => let cert59 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert75 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert203 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert93)) (@xarg1));
      let cert204 := (@_root_.Equiv.prodAssoc cert59 cert75 cert203);
      cert204) (@Schanuel.Presentation.MatrixIso.perm_assocG (@ι) (@w) cert21 cert28 cert93)))
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert94 cert124 cert42 cert129 cert132 (@fun (xarg1
        : (@ι)) => let cert203 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert93)) (@xarg1));
      let cert221 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert92)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert122)) (@xarg1))
        cert203 (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert123)) (@xarg1)) (@Schanuel.Compression.Heat.out (@ι) (@w)
        (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))) (@P) (@xarg1)) (@Schanuel.Compression.Heat.out (@ι) (@w)
        (@B) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@Y))) (@R) (@xarg1)));
      cert221) cert131 (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) cert92 cert122 cert93 cert123
        cert126 cert128 cert125 cert127 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert92 cert122
        cert125) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert93 cert123 cert127))
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert124 cert42 cert131))) ?_))
  intros
  rfl

/-! ## Nested cuts -/

lemma dist_sample_exact (r : Rate P p) (s : Rate Q q)
    (h : ∀ i, Refines (P i).key (Q i).key)
    (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (sample E P b l t) (sample E Q b l' t') ^ 2 * Real.log B.k =
      (t - t') ^ 2 * q + (t - l') ^ 2 * (p - q) + (l - l') ^ 2 * (width X - p) := by
  choose D split alpha relates using fun i => (P i).split (Q i) (h i)
  let M := post w D
  have cm : Calibration B M (p - q) := (key_cal r).tail (key_cal s) split
  -- Shared chart, three registers:
  -- Q-key / rest of P-key / rest of P.
  let e (i) : Key Q i × (M i × Tail P i) ≃ B.block X i :=
    (Equiv.prodAssoc ..).symm.trans (((split i).symm.prodCongr (Equiv.refl _)).trans (out P i))
  have he (i) (a) : (Q i).key (e i a) = a.1 := by
    rw [← relates i (e i a)]
    exact congrArg Prod.fst ((congrArg (split i)
      ((P i).key_join ((split i).symm (a.1, a.2.1)) a.2.2)).trans
        ((split i).apply_symm_apply _))

  let gate : Key Q ◇ (M ◇ Tail P) ⇝ B.block X := MatrixIso.perm e
  have fst : sample E P b l t = run gate
      (heat E B (Key Q) b t ⊠ (heat E B M b t ⊠ heat E B (Tail P) b l)) := by
    unfold gate
    rw [sample, heat_merge E B (key_cal s).warm cm.warm
      (T := Key P) (fun i => (split i).symm) (hl.trans ht)]
    refine (
        let cert7 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
        let cert9 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
        let cert21 := (@Schanuel.Compression.Heat.Key (@ι) (@w) (@B) (@X) (@Q));
        let cert24 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert21 (@M));
        let cert27 := (@Schanuel.Compression.Heat.Tail (@ι) (@w) (@B) (@X) (@P));
        let cert28 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert24 cert27);
        let cert29 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 (@M) cert27);
        let cert30 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert21 cert29);
        let cert35 := (@Schanuel.Pattern.block (@ι) (@w) (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))));
        let cert40 := (@Schanuel.ThermalSystem.state (@ι) (@w) (@E));
        let cert42 := (@Schanuel.ThermalSystem.wires (@ι) (@w) (@E));
        let cert44 := (@Schanuel.Compression.Heat.Key (@ι) (@w) (@B) (@X) (@P));
        let cert45 := (@Schanuel.Circuit.GateSystem.pair cert7 cert9 cert44 cert27);
        let cert71 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert24 cert44 (@fun (xarg1 : (@ι)) => let cert54 :=
          (@Schanuel.Compression.Word (@X) (@Schanuel.Compression.Scale.length (@ι) (@Schanuel.Compression.Heat.scale (@ι)
          (@w) (@B)) (@xarg1)));
        (@_root_.Equiv.symm (@Schanuel.Compression.Cut.K cert54 (@P (@xarg1))) (@_root_.Prod (@Schanuel.Compression.Cut.K
          cert54 (@Q (@xarg1))) (@D (@xarg1))) (@split (@xarg1)))));
        let cert73 := (@Schanuel.Circuit.GateSystem.idG cert7 cert9 cert27);
        let cert74 := (@Schanuel.Circuit.GateSystem.par cert7 cert9 cert24 cert27 cert44 cert27 cert71 cert73);
        let cert77 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert45 cert35 (@Schanuel.Compression.Heat.out (@ι)
          (@w) (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))) (@P)));
        let cert102 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert30 cert35 (@e));
        let cert107 := (@Schanuel.Circuit.Wires.toWiring cert7 cert9 cert40 cert42);
        let cert112 := (@Schanuel.Compression.Heat.heat (@ι) (@w) (@E) (@B) cert21 (@b) (@t));
        let cert113 := (@Schanuel.Compression.Heat.heat (@ι) (@w) (@E) (@B) (@M) (@b) (@t));
        let cert114 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert40 cert107 cert21 (@M) cert112 cert113);
        let cert116 := (@Schanuel.Compression.Heat.heat (@ι) (@w) (@E) (@B) cert27 (@b) (@l));
        let cert117 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert40 cert107 cert24 cert27 cert114 cert116);
        let cert119 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert40 cert107 cert21 cert29 cert112
          (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert40 cert107 (@M) cert27 cert113 cert116));
        let cert121 := (@Schanuel.Circuit.Wiring.run cert7 cert9 cert40 cert107 cert24 cert44 cert71 cert114);
        let cert122 := (@Schanuel.Circuit.Wiring.pack cert7 cert9 cert40 cert107 cert44 cert27 cert121 cert116);
        let cert124 := (@Schanuel.Circuit.Wiring.run cert7 cert9 cert40 cert107 cert30 cert35 cert102 cert119);
        (@Schanuel.Circuit.Checks.finished_state cert7 cert9 cert28 cert30 cert35 cert40 cert42
          (@Schanuel.Circuit.GateSystem.seq cert7 cert9 cert28 cert45 cert35 cert74 cert77) cert102
          (@Schanuel.Circuit.GateSystem.assocG cert7 cert9 cert21 (@M) cert27) cert117 cert119
          (@Schanuel.Circuit.Wiring.run cert7 cert9 cert40 cert107 cert45 cert35 cert77 cert122) cert124
          (@Schanuel.Circuit.Checks.ev_compile cert7 cert9 cert28 cert45 cert35 cert40 cert42 cert74 cert117 cert122 cert77
          (@Schanuel.Circuit.Checks.ev_par cert7 cert9 cert24 cert27 cert44 cert27 cert40 cert42 cert71 cert73 cert114
          cert116 cert121 cert116 (@_root_.Eq.refl (@Schanuel.ThermalSystem.state (@ι) (@w) (@E) cert44) cert121)
          (@Schanuel.Circuit.Wires.run_id cert7 cert9 cert40 cert42 cert27 cert116))) (@_root_.Eq.refl
          (@Schanuel.ThermalSystem.state (@ι) (@w) (@E) cert35) cert124) ?_ (@Schanuel.Circuit.Wires.run_assoc cert7 cert9
          cert40 cert42 cert21 (@M) cert27 cert112 cert113 cert116)))
    refine (
        let cert8 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
        let cert10 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
        let cert21 := (@Schanuel.Compression.Heat.Key (@ι) (@w) (@B) (@X) (@Q));
        let cert24 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert21 (@M));
        let cert27 := (@Schanuel.Compression.Heat.Tail (@ι) (@w) (@B) (@X) (@P));
        let cert28 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert24 cert27);
        let cert33 := (@Schanuel.Pattern.block (@ι) (@w) (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))));
        let cert35 := (@Schanuel.Compression.Heat.Key (@ι) (@w) (@B) (@X) (@P));
        let cert36 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert35 cert27);
        let cert61 := (@fun (xarg1 : (@ι)) => let cert45 := (@Schanuel.Compression.Word (@X)
          (@Schanuel.Compression.Scale.length (@ι) (@Schanuel.Compression.Heat.scale (@ι) (@w) (@B)) (@xarg1)));
        let cert60 := (@_root_.Equiv.symm (@Schanuel.Compression.Cut.K cert45 (@P (@xarg1))) (@_root_.Prod
          (@Schanuel.Compression.Cut.K cert45 (@Q (@xarg1))) (@D (@xarg1))) (@split (@xarg1)));
        cert60);
        let cert62 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert24 cert35 cert61);
        let cert64 := (@Schanuel.Circuit.GateSystem.idG cert8 cert10 cert27);
        let cert65 := (@Schanuel.Circuit.GateSystem.par cert8 cert10 cert24 cert27 cert35 cert27 cert62 cert64);
        let cert67 := (@Schanuel.Compression.Heat.out (@ι) (@w) (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))) (@P));
        let cert68 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert36 cert33 cert67);
        let cert71 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert21 (@Schanuel.Circuit.GateSystem.pair cert8
          cert10 (@M) cert27));
        let cert73 := (@Schanuel.Circuit.GateSystem.assocG cert8 cert10 cert21 (@M) cert27);
        let cert97 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert71 cert33 (@e));
        (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert28 cert33 (@Schanuel.Circuit.GateSystem.seq cert8
          cert10 cert28 cert36 cert33 cert65 cert68) (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert28 cert71 cert33
          cert73 cert97) (@fun (xarg1 : (@ι)) => let cert102 := (@Schanuel.Presentation.Frame.idx (@ι)
          (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
        let cert93 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert33)) (@xarg1));
        let cert88 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert27)) (@xarg1));
        let cert45 := (@Schanuel.Compression.Word (@X) (@Schanuel.Compression.Scale.length (@ι)
          (@Schanuel.Compression.Heat.scale (@ι) (@w) (@B)) (@xarg1)));
        let cert60 := (@_root_.Equiv.symm (@Schanuel.Compression.Cut.K cert45 (@P (@xarg1))) (@_root_.Prod
          (@Schanuel.Compression.Cut.K cert45 (@Q (@xarg1))) (@D (@xarg1))) (@split (@xarg1)));
        let cert114 := (@_root_.Equiv.refl cert88);
        let cert115 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
          (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert24)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
          (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert35)) (@xarg1))
          cert88 cert88 cert60 cert114);
        (@_root_.Equiv.trans cert102 (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert36)) (@xarg1)) cert93 cert115
          (@Schanuel.Compression.Heat.out (@ι) (@w) (@B) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))) (@P) (@xarg1))))
          (@fun (xarg1 : (@ι)) => let cert102 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
          (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
        let cert93 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert33)) (@xarg1));
        let cert88 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert27)) (@xarg1));
        let cert123 := (@_root_.Equiv.prodAssoc (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
          (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
          (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) (@M))) (@xarg1))
          cert88);
        (@_root_.Equiv.trans cert102 (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert71)) (@xarg1)) cert93 cert123 (@e (@xarg1))))
          (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert28 cert36 cert33 cert65 cert68 (@fun (xarg1 :
          (@ι)) => let cert88 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert27)) (@xarg1));
        let cert45 := (@Schanuel.Compression.Word (@X) (@Schanuel.Compression.Scale.length (@ι)
          (@Schanuel.Compression.Heat.scale (@ι) (@w) (@B)) (@xarg1)));
        let cert60 := (@_root_.Equiv.symm (@Schanuel.Compression.Cut.K cert45 (@P (@xarg1))) (@_root_.Prod
          (@Schanuel.Compression.Cut.K cert45 (@Q (@xarg1))) (@D (@xarg1))) (@split (@xarg1)));
        let cert114 := (@_root_.Equiv.refl cert88);
        let cert115 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
          (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert24)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
          (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert35)) (@xarg1))
          cert88 cert88 cert60 cert114);
        cert115) cert67 (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) cert24 cert35 cert27 cert27 cert62
          cert64 cert61 (@fun (xarg1 : (@ι)) => let cert88 := (@Schanuel.Presentation.Frame.idx (@ι)
          (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert27)) (@xarg1));
        let cert114 := (@_root_.Equiv.refl cert88);
        cert114) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert24 cert35 cert61)
          (@Schanuel.Presentation.MatrixIso.perm_idG (@ι) (@w) cert27)) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf
          (@ι) (@w) cert36 cert33 cert67)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert28 cert71
          cert33 cert73 cert97 (@fun (xarg1 : (@ι)) => let cert88 := (@Schanuel.Presentation.Frame.idx (@ι)
          (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert27)) (@xarg1));
        let cert123 := (@_root_.Equiv.prodAssoc (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
          (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
          (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) (@M))) (@xarg1))
          cert88);
        cert123) (@e) (@Schanuel.Presentation.MatrixIso.perm_assocG (@ι) (@w) cert21 (@M) cert27)
          (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert71 cert33 (@e))) ?_))
    intros
    rfl
  have snd : sample E Q b l' t' = run gate
      (heat E B (Key Q) b t' ⊠ (heat E B M b l' ⊠ heat E B (Tail P) b l')) := by
    unfold heat
    rw [E.pack_ghz cm.warm (tail_cal r).warm (B.kmul hl')]
    exact sample_via E s (cm.warm.pair (tail_cal r).warm) e he hl' ht'
  rw [fst, snd, dist_run, sq_pack, sq_pack, add_mul, add_mul,
      dist_heat_sq E (key_cal s) (hl.trans ht) (hl'.trans ht'),
      dist_heat_sq E cm (hl.trans ht) hl', dist_heat_sq E (tail_cal r) hl hl', add_assoc]

lemma dist_sample (r : Rate P p) (s : Rate Q q) (h : Nested P Q)
    (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (sample E P b l t) (sample E Q b l' t') ^ 2 * Real.log B.k =
      (t - t') ^ 2 * q + (t - l') ^ 2 * (p - q) + (l - l') ^ 2 * (width X - p) := by
  obtain ⟨σ, refines, small⟩ := h
  let e (i) : B.block X i ≃ B.block X i := σ i
  let Q' : Cuts (scale B) X := fun i => (Q i).pre (e i)
  have cheap (x : E (B.block X)) : run (MatrixIso.perm e) x = x := by
    refine E.perm_small e ?_ x
    refine small.congr fun i => ?_
    rw [prob_unif, Frame.dim, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    rfl
  have cheap' (x : E (B.block X)) : run (MatrixIso.perm (fun i => (e i).symm)) x = x := by
    calc
      _ = run (invG (MatrixIso.perm e)) (run (MatrixIso.perm e) x) := by rw [cheap, MatrixIso.perm_invG]
      _ = x := run_inv ..
  have same : sample E Q b l' t' = sample E Q' b l' t' :=
    (cheap' _).symm.trans (sample_run E Q _ ..)
  rw [same]
  exact dist_sample_exact E r s refines hl ht hl' ht'

lemma sample_eq (r : Rate P p) (s : Rate Q p) (h : Nested P Q)
    (hl : b ≤ l) (ht : l ≤ t) :
    sample E P b l t = sample E Q b l t := by
  simpa [B.log_pos.ne'] using dist_sample E r s h hl ht hl ht

variable {A C : Type} {f : X → A} {g : X → C}

lemma dist_code (u : Code P f) (v : Code Q g) (h : Refines f g)
    (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (sample E P b l t) (sample E Q b l' t') ^ 2 * Real.log B.k =
      (t - t') ^ 2 * shannon g + (t - l') ^ 2 * (shannon f - shannon g) +
      (l - l') ^ 2 * (width X - shannon f) := by
  obtain ⟨D, r, s, k⟩ := compatible u v h
  rw [← sample_eq E r u.rate s hl ht]
  exact dist_sample E r v.rate k hl ht hl' ht'

/-! ## Canonical reading -/

def book (B : Pattern w) (f : X → A) : Cuts (scale B) X :=
  (exists_code (scale B) f).choose

lemma code_book (B : Pattern w) (f : X → A) : Code (book B f) f :=
  (exists_code (scale B) f).choose_spec

lemma canonical (u : Code P f) (hl : b ≤ l) (ht : l ≤ t) :
    sample E P b l t = sample E (book B f) b l t := by
  simpa [B.log_pos.ne'] using dist_code E u (code_book B f) (.refl f) hl ht hl ht

def readout (B : Pattern w) : Readout E B where
  read f := sample E (book B f)
  dist_read_read_sq h := dist_code E (code_book B _) (code_book B _) h
  read_diag f := sample_diag E (code_book B f).rate
  read_pair f g := fun hl ht =>
    (canonical E ((code_book B f).prod (code_book B g)) hl ht).symm.trans
      (sample_prod E (code_book B f).rate (code_book B g).rate hl ht)
  run_read e f := fun hl ht =>
    (sample_run E (book B f) (B.embedEquiv e) ..).trans
      (canonical E ((code_book B f).pre e.symm) hl ht)
  invariant f e he := fun hl ht =>
    (sample_run E (book B f) e ..).trans
      (canonical E ((code_book B f).renamed e (fun i x y h =>
        funext (he i x y (congrFun h)))) hl ht)

end Heat
end Compression

public theorem ReadoutLaw.of_estimates : ReadoutLaw :=
  fun E B => ⟨Compression.Heat.readout E B⟩

end OAI.NumberTheory.Transcendence.Schanuel
