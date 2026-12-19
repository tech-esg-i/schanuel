module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Truncation
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.TangentTails
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Record
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

-- MathDB adaptation. Explicit proofs below replace the upstream tactic calls.
/-!
# Displacement bounds for the record map

For bounded positive temperature band and bounded width/log k
ratio, the move to the recorded state has uniformly vanishing
tail. This uses only the ThermalSystem buffer; cap-shear trick on recorded
products. No need to assume the recorder construction preserves
any stronger tail law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Circuit Presentation

namespace Pattern

variable {ι : Type} {w : ThermalScale ι} (P : Pattern w)
    (X : Type) [Alphabet X] [AddCommGroup X]

def sweep : P.block X ◇ P.block X ⇝ P.block X ◇ P.block X :=
  P.zip X X ⨟ P.embed (shear id) ⨟ invG (P.zip X X)

lemma sweep_three :
    P.sweep X ⨟ swapG ⨟ invG (P.sweep X) ⨟ invG swapG ⨟ P.sweep X =
      swapG ⨟ idG ⨷ P.embed (Equiv.neg X) := by
  refine (
      let cert8 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
      let cert10 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
      let cert19 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))));
      let cert20 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert19 cert19);
      let cert23 := (@_root_.Prod (@X) (@X));
      let cert25 := (@Schanuel.Alphabet.instProd (@X) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))) (inferInstanceAs
        (@Schanuel.Alphabet (@X))));
      let cert26 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert23 cert25);
      let cert29 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@X))));
      let cert30 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert20 cert26 cert29);
      let cert40 := (@Schanuel.shear (@X) (@X) (@_root_.AddCommGroup.toAddGroup (@X) (inferInstanceAs
        (@_root_.AddCommGroup (@X)))) (@_root_.id (@X)));
      let cert41 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert23 cert23 cert25 cert25 cert40);
      let cert42 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert26 cert26 cert41);
      let cert44 := (@Schanuel.Circuit.GateSystem.invG cert8 cert10 cert20 cert26 cert30);
      let cert45 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert26 cert26 cert20 cert42 cert44);
      let cert46 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert20 cert26 cert20 cert30 cert45);
      let cert48 := (@Schanuel.Circuit.GateSystem.swapG cert8 cert10 cert19 cert19);
      let cert49 := (@Schanuel.Circuit.GateSystem.invG cert8 cert10 cert20 cert20 cert46);
      let cert50 := (@Schanuel.Circuit.GateSystem.invG cert8 cert10 cert20 cert20 cert48);
      let cert51 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert20 cert20 cert20 cert50 cert46);
      let cert52 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert20 cert20 cert20 cert49 cert51);
      let cert53 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert20 cert20 cert20 cert48 cert52);
      let cert57 := (@Schanuel.Circuit.GateSystem.idG cert8 cert10 cert19);
      let cert65 := (@_root_.Equiv.neg (@X) (@_root_.SubtractionMonoid.toInvolutiveNeg (@X)
        (@_root_.SubtractionCommMonoid.toSubtractionMonoid (@X) (@_root_.AddCommGroup.toDivisionAddCommMonoid (@X)
        (inferInstanceAs (@_root_.AddCommGroup (@X)))))));
      let cert66 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@X) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@X))) cert65);
      let cert67 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert19 cert19 cert66);
      let cert68 := (@Schanuel.Circuit.GateSystem.par cert8 cert10 cert19 cert19 cert19 cert19 cert57 cert67);
      let cert107 := (@fun (xarg1 : (@ι)) => let cert77 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert20)) (@xarg1));
      let cert80 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1));
      let cert81 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@X))) (@xarg1));
      let cert84 := (@_root_.Equiv.symm cert77 cert80 cert81);
      let cert85 := (@_root_.Equiv.trans cert80 cert80 cert77 (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert23 cert23
        cert25 cert25 cert40 (@xarg1)) cert84);
      let cert86 := (@_root_.Equiv.trans cert77 cert80 cert77 cert81 cert85);
      cert86);
      let cert111 := (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert20 cert26 cert29);
      let cert117 := (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert20 cert26 cert20 cert30 cert45
        cert29 (@fun (xarg1 : (@ι)) => let cert80 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1));
      let cert77 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert20)) (@xarg1));
      let cert81 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@X))) (@xarg1));
      let cert84 := (@_root_.Equiv.symm cert77 cert80 cert81);
      let cert85 := (@_root_.Equiv.trans cert80 cert80 cert77 (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert23 cert23
        cert25 cert25 cert40 (@xarg1)) cert84);
      cert85) cert111 (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert26 cert26 cert20 cert42 cert44
        cert41 (@fun (xarg1 : (@ι)) => let cert77 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert20)) (@xarg1));
      let cert80 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1));
      let cert81 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@X))) (@xarg1));
      let cert84 := (@_root_.Equiv.symm cert77 cert80 cert81);
      cert84) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert26 cert26 cert41)
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepInv (@ι) (@w) cert20 cert26 cert30 cert29 cert111)));
      let cert118 := (@fun (xarg1 : (@ι)) => let cert90 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert91 := (@_root_.Equiv.prodComm cert90 cert90);
      cert91);
      let cert121 := (@Schanuel.Presentation.MatrixIso.perm_swapG (@ι) (@w) cert19 cert19);
      (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert20 cert20 (@Schanuel.Circuit.GateSystem.seq cert8
        cert10 cert20 cert20 cert20 cert46 cert53) (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert20 cert20 cert20
        cert48 cert68) (@fun (xarg1 : (@ι)) => let cert77 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert20)) (@xarg1));
      let cert80 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1));
      let cert81 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@X))) (@xarg1));
      let cert84 := (@_root_.Equiv.symm cert77 cert80 cert81);
      let cert85 := (@_root_.Equiv.trans cert80 cert80 cert77 (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert23 cert23
        cert25 cert25 cert40 (@xarg1)) cert84);
      let cert86 := (@_root_.Equiv.trans cert77 cert80 cert77 cert81 cert85);
      let cert90 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert91 := (@_root_.Equiv.prodComm cert90 cert90);
      let cert92 := (@_root_.Equiv.symm cert77 cert77 cert86);
      let cert93 := (@_root_.Equiv.symm cert77 cert77 cert91);
      let cert94 := (@_root_.Equiv.trans cert77 cert77 cert77 cert93 cert86);
      let cert95 := (@_root_.Equiv.trans cert77 cert77 cert77 cert92 cert94);
      let cert96 := (@_root_.Equiv.trans cert77 cert77 cert77 cert91 cert95);
      (@_root_.Equiv.trans cert77 cert77 cert77 cert86 cert96)) (@fun (xarg1 : (@ι)) => let cert77 :=
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert20)) (@xarg1));
      let cert90 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert91 := (@_root_.Equiv.prodComm cert90 cert90);
      let cert101 := (@_root_.Equiv.refl cert90);
      let cert103 := (@_root_.Equiv.prodCongr cert90 cert90 cert90 cert90 cert101 (@Schanuel.Pattern.embedEquiv (@ι) (@w)
        (@P) (@X) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))) (inferInstanceAs (@Schanuel.Alphabet (@X))) cert65
        (@xarg1)));
      (@_root_.Equiv.trans cert77 cert77 cert77 cert91 cert103)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι)
        (@w) cert20 cert20 cert20 cert46 cert53 cert107 (@fun (xarg1 : (@ι)) => let cert77 :=
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert20)) (@xarg1));
      let cert90 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert91 := (@_root_.Equiv.prodComm cert90 cert90);
      let cert80 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1));
      let cert81 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@X))) (@xarg1));
      let cert84 := (@_root_.Equiv.symm cert77 cert80 cert81);
      let cert85 := (@_root_.Equiv.trans cert80 cert80 cert77 (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert23 cert23
        cert25 cert25 cert40 (@xarg1)) cert84);
      let cert86 := (@_root_.Equiv.trans cert77 cert80 cert77 cert81 cert85);
      let cert92 := (@_root_.Equiv.symm cert77 cert77 cert86);
      let cert93 := (@_root_.Equiv.symm cert77 cert77 cert91);
      let cert94 := (@_root_.Equiv.trans cert77 cert77 cert77 cert93 cert86);
      let cert95 := (@_root_.Equiv.trans cert77 cert77 cert77 cert92 cert94);
      let cert96 := (@_root_.Equiv.trans cert77 cert77 cert77 cert91 cert95);
      cert96) cert117 (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert20 cert20 cert20 cert48 cert52
        cert118 (@fun (xarg1 : (@ι)) => let cert77 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert20)) (@xarg1));
      let cert80 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1));
      let cert81 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@X))) (@xarg1));
      let cert84 := (@_root_.Equiv.symm cert77 cert80 cert81);
      let cert85 := (@_root_.Equiv.trans cert80 cert80 cert77 (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert23 cert23
        cert25 cert25 cert40 (@xarg1)) cert84);
      let cert86 := (@_root_.Equiv.trans cert77 cert80 cert77 cert81 cert85);
      let cert92 := (@_root_.Equiv.symm cert77 cert77 cert86);
      let cert90 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert91 := (@_root_.Equiv.prodComm cert90 cert90);
      let cert93 := (@_root_.Equiv.symm cert77 cert77 cert91);
      let cert94 := (@_root_.Equiv.trans cert77 cert77 cert77 cert93 cert86);
      let cert95 := (@_root_.Equiv.trans cert77 cert77 cert77 cert92 cert94);
      cert95) cert121 (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert20 cert20 cert20 cert49 cert51
        (@fun (xarg1 : (@ι)) => let cert77 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert20)) (@xarg1));
      let cert80 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1));
      let cert81 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@X))) (@xarg1));
      let cert84 := (@_root_.Equiv.symm cert77 cert80 cert81);
      let cert85 := (@_root_.Equiv.trans cert80 cert80 cert77 (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert23 cert23
        cert25 cert25 cert40 (@xarg1)) cert84);
      let cert86 := (@_root_.Equiv.trans cert77 cert80 cert77 cert81 cert85);
      let cert92 := (@_root_.Equiv.symm cert77 cert77 cert86);
      cert92) (@fun (xarg1 : (@ι)) => let cert77 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert20)) (@xarg1));
      let cert90 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert91 := (@_root_.Equiv.prodComm cert90 cert90);
      let cert93 := (@_root_.Equiv.symm cert77 cert77 cert91);
      let cert80 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1));
      let cert81 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@X))) (@xarg1));
      let cert84 := (@_root_.Equiv.symm cert77 cert80 cert81);
      let cert85 := (@_root_.Equiv.trans cert80 cert80 cert77 (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert23 cert23
        cert25 cert25 cert40 (@xarg1)) cert84);
      let cert86 := (@_root_.Equiv.trans cert77 cert80 cert77 cert81 cert85);
      let cert94 := (@_root_.Equiv.trans cert77 cert77 cert77 cert93 cert86);
      cert94) (@Schanuel.Presentation.MatrixIso.PermTrace.stepInv (@ι) (@w) cert20 cert20 cert46 cert107 cert117)
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert20 cert20 cert20 cert50 cert46 (@fun (xarg1 :
        (@ι)) => let cert77 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert20)) (@xarg1));
      let cert90 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert91 := (@_root_.Equiv.prodComm cert90 cert90);
      let cert93 := (@_root_.Equiv.symm cert77 cert77 cert91);
      cert93) cert107 (@Schanuel.Presentation.MatrixIso.PermTrace.stepInv (@ι) (@w) cert20 cert20 cert48 cert118 cert121)
        cert117)))) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert20 cert20 cert20 cert48 cert68
        cert118 (@fun (xarg1 : (@ι)) => let cert90 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert101 := (@_root_.Equiv.refl cert90);
      let cert103 := (@_root_.Equiv.prodCongr cert90 cert90 cert90 cert90 cert101 (@Schanuel.Pattern.embedEquiv (@ι) (@w)
        (@P) (@X) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))) (inferInstanceAs (@Schanuel.Alphabet (@X))) cert65
        (@xarg1)));
      cert103) cert121 (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) cert19 cert19 cert19 cert19 cert57
        cert67 (@fun (xarg1 : (@ι)) => let cert90 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert101 := (@_root_.Equiv.refl cert90);
      cert101) cert66 (@Schanuel.Presentation.MatrixIso.perm_idG (@ι) (@w) cert19)
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert19 cert19 cert66))) ?_))
  rintro i ⟨x,y⟩
  apply Prod.ext
  · funext j
    change x j + (y j - x j) = y j
    abel
  · funext j
    change y j - x j - (x j + (y j - x j)) = -(x j)
    abel

lemma sweep_swap {S : ThermalReg w → Type*} [Wires S] (x y : S (P.block X)) :
    ∃ z, run (P.sweep X ⨟ swapG ⨟ invG (P.sweep X) ⨟ invG swapG ⨟ P.sweep X) (x ⊠ y) = y ⊠ z := by
  rw [sweep_three, run_seq, run_swap, run_par, run_id]
  exact ⟨_, rfl⟩

end Pattern

namespace Transmission

variable {ι : Type} {w : ThermalScale ι} {P : Pattern w} {E : ThermalSystem w}
    {A : StateSpace} {B : Broadcast} [StateSpace.Facts] [Recenter.Laws]
    (T : Transmission E P B A)
    {X : Type} [Alphabet X] [AddCommGroup X] {u : ℝ} {x y : A X}

/-- A forward free shear on a pair is a free block shear on its recording. -/
lemma sweep_record (hx : StateSpace.Caps 0 u x) (hy : StateSpace.Caps 0 u y)
    (h : run (shear id) (x ⊠ y) = x ⊠ y) :
    run (P.sweep X) (T.record x ⊠ T.record y) = T.record x ⊠ T.record y := by
  let e : (X × X) ≃+ (X × X) := {
    toEquiv := shear id
    map_add' := by
      intros
      apply Prod.ext
      · rfl
      · exact add_sub_add_comm ..
  }
  change run e.toEquiv (x ⊠ y) = _ at h
  rw [Pattern.sweep, run_seq, run_seq, ← T.record_pack hx hy]
  change run _ (run (P.embed e.toEquiv) _) = _
  rw [← T.record_run (hx.pack hy), h, T.record_pack hx hy, run_inv]

lemma tailNorm_record [E.Buffered] (hx : StateSpace.Caps 0 u x) (s : ℝ) :
    s * tailNorm (StateLimit.cold E _) (T.record x) s ≤
      400 * u ^ 2 * (width X / Real.log P.k) := by
  have hu := hx.ordered
  rcases le_total s 0 with hs | hs
  · have := width_nonneg X
    have := P.log_pos
    exact (mul_nonpos_of_nonpos_of_nonneg hs (tailNorm_nonneg ..)).trans (by positivity)
  have lo := T.sweep_record hx (StateSpace.caps_anchor _ le_rfl hu)
    (hx.lower (fun a => Equiv.subRight a))
  have hi := T.sweep_record (StateSpace.caps_anchor _ hu le_rfl) hx (hx.upper id)
  have bound := tailNorm_nested_lower (P.sweep X)
    (T.record (A.anchor X u)) (T.record x) (T.record (A.anchor X 0))
    (P.sweep_swap X _ _) (show 0 ≤ s/2 by positivity)
  rw [lo, hi, dist_self, dist_self, mul_zero, add_zero, add_zero,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    tailNorm_comm (T.record x), T.record_anchor X hu, T.record_anchor X le_rfl,
    StateLimit.tailNorm_pure] at bound
  have cold : StateLimit.cold E (P.block X) = StateLimit.pure E (P.ghz E X 0 0) := by
    rw [Pattern.ghz, mul_zero, E.ghz_zero]
    rfl
  have decay : s/2 * tailNorm (P.ghz E X 0 u) (P.ghz E X 0 0) (s/2) ≤
      100 * dist (P.ghz E X 0 u) (P.ghz E X 0 0) ^ 2 :=
    ThermalSystem.Buffered.tailNorm_ghz (P.warm_block _) (P.kmul hu) le_rfl _
  rw [(eq_div_iff P.log_pos.ne').mpr (P.dist_ghz_sq E X hu le_rfl)] at decay
  rw [cold]
  linear_combination s * bound + 4 * decay

end Transmission
end OAI.NumberTheory.Transcendence.Schanuel
