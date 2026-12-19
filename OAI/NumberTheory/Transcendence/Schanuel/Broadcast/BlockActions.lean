module

public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Transmission
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Readout
import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.StableCore
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

-- MathDB adaptation. Explicit proofs below replace the upstream tactic calls.
/-!
# Broadcasting to full blocks

We construct a Broadcast and Link by pulling back from the thermal engine
along the full-block model, given the readout for the displacement bound.
We then construct actions on the broadcast states by permuting blocks;
permutations can be specified on **words** (functions on the site set),
and there is no requirement that they come from an alphabet permutation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Presentation DyadicLimit

variable {ι : Type} {w : ThermalScale ι}

namespace Pattern

variable (P : Pattern w)

/-- Block unit. -/
def zipEmpty : unitR ⇝ P.block Unit :=
  MatrixIso.perm fun _ =>
    { toFun := fun _ _ => ()
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def model : Model (ThermalReg w) where
  c := √(Real.log P.k)
  pos := Real.sqrt_pos_of_pos P.log_pos
  obj := P.block
  map := P.embed
  zip := P.zip
  nil := P.zipEmpty
  map_id _ _ := by rename_i arg4 arg5; refine (
      let cert14 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg4) (@arg5));
      let cert19 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@arg4) (@arg4) (@arg5) (@arg5) (@_root_.Equiv.refl
        (@arg4)));
      (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert14 cert14 (@Schanuel.Presentation.MatrixIso.perm
        (@ι) (@w) cert14 cert14 cert19) (@Schanuel.Circuit.GateSystem.idG (@Schanuel.Presentation.ThermalReg (@ι) (@w))
        (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w)) cert14) cert19 (@fun (xarg1 : (@ι)) =>
        (@_root_.Equiv.refl (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert14)) (@xarg1))))
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert14 cert14 cert19)
        (@Schanuel.Presentation.MatrixIso.perm_idG (@ι) (@w) cert14) ?_)); intros; rfl
  map_symm _ := by rename_i arg4 arg5 _ _ arg8; refine (
      let cert14 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg5) (inferInstanceAs (@Schanuel.Alphabet (@arg5))));
      let cert18 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg4) (inferInstanceAs (@Schanuel.Alphabet (@arg4))));
      let cert26 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@arg5) (@arg4) (inferInstanceAs (@Schanuel.Alphabet
        (@arg5))) (inferInstanceAs (@Schanuel.Alphabet (@arg4))) (@_root_.Equiv.symm (@arg4) (@arg5) (@arg8)));
      let cert33 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@arg4) (@arg5) (inferInstanceAs (@Schanuel.Alphabet
        (@arg4))) (inferInstanceAs (@Schanuel.Alphabet (@arg5))) (@arg8));
      let cert34 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert18 cert14 cert33);
      (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert14 cert18 (@Schanuel.Presentation.MatrixIso.perm
        (@ι) (@w) cert14 cert18 cert26) (@Schanuel.Circuit.GateSystem.invG (@Schanuel.Presentation.ThermalReg (@ι) (@w))
        (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w)) cert18 cert14 cert34) cert26 (@fun (xarg1 :
        (@ι)) => (@_root_.Equiv.symm (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert18)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert14)) (@xarg1))
        (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@arg4) (@arg5) (inferInstanceAs (@Schanuel.Alphabet (@arg4)))
        (inferInstanceAs (@Schanuel.Alphabet (@arg5))) (@arg8) (@xarg1))))
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert14 cert18 cert26)
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepInv (@ι) (@w) cert18 cert14 cert34 cert33
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert18 cert14 cert33)) ?_)); intros; rfl
  map_trans _ _ := by rename_i arg4 arg5 arg6 _ _ _ arg10 arg11; refine (
      let cert14 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg4) (inferInstanceAs (@Schanuel.Alphabet (@arg4))));
      let cert18 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg6) (inferInstanceAs (@Schanuel.Alphabet (@arg6))));
      let cert29 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@arg4) (@arg6) (inferInstanceAs (@Schanuel.Alphabet
        (@arg4))) (inferInstanceAs (@Schanuel.Alphabet (@arg6))) (@_root_.Equiv.trans (@arg4) (@arg5) (@arg6) (@arg10)
        (@arg11)));
      let cert38 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg5) (inferInstanceAs (@Schanuel.Alphabet (@arg5))));
      let cert39 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@arg4) (@arg5) (inferInstanceAs (@Schanuel.Alphabet
        (@arg4))) (inferInstanceAs (@Schanuel.Alphabet (@arg5))) (@arg10));
      let cert40 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert14 cert38 cert39);
      let cert41 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@arg5) (@arg6) (inferInstanceAs (@Schanuel.Alphabet
        (@arg5))) (inferInstanceAs (@Schanuel.Alphabet (@arg6))) (@arg11));
      let cert42 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert38 cert18 cert41);
      (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert14 cert18 (@Schanuel.Presentation.MatrixIso.perm
        (@ι) (@w) cert14 cert18 cert29) (@Schanuel.Circuit.GateSystem.seq (@Schanuel.Presentation.ThermalReg (@ι) (@w))
        (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w)) cert14 cert38 cert18 cert40 cert42) cert29
        (@fun (xarg1 : (@ι)) => (@_root_.Equiv.trans (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert14)) (@xarg1))
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert38)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert18)) (@xarg1))
        (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@arg4) (@arg5) (inferInstanceAs (@Schanuel.Alphabet (@arg4)))
        (inferInstanceAs (@Schanuel.Alphabet (@arg5))) (@arg10) (@xarg1)) (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P)
        (@arg5) (@arg6) (inferInstanceAs (@Schanuel.Alphabet (@arg5))) (inferInstanceAs (@Schanuel.Alphabet (@arg6)))
        (@arg11) (@xarg1)))) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert14 cert18 cert29)
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert14 cert38 cert18 cert40 cert42 cert39 cert41
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert14 cert38 cert39)
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert38 cert18 cert41)) ?_)); intros; rfl
  map_par _ _ := by rename_i arg4 arg5 arg6 arg7 _ _ _ _ arg12 arg13; refine (
      let cert8 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
      let cert10 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
      let cert19 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg4) (inferInstanceAs (@Schanuel.Alphabet (@arg4))));
      let cert23 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg5) (inferInstanceAs (@Schanuel.Alphabet (@arg5))));
      let cert24 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert19 cert23);
      let cert28 := (@_root_.Prod (@arg6) (@arg7));
      let cert34 := (@Schanuel.Alphabet.instProd (@arg6) (@arg7) (inferInstanceAs (@Schanuel.Alphabet (@arg6)))
        (inferInstanceAs (@Schanuel.Alphabet (@arg7))));
      let cert35 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert28 cert34);
      let cert37 := (@_root_.Prod (@arg4) (@arg5));
      let cert38 := (@Schanuel.Alphabet.instProd (@arg4) (@arg5) (inferInstanceAs (@Schanuel.Alphabet (@arg4)))
        (inferInstanceAs (@Schanuel.Alphabet (@arg5))));
      let cert39 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert37 cert38);
      let cert42 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) (@arg5) (inferInstanceAs (@Schanuel.Alphabet
        (@arg4))) (inferInstanceAs (@Schanuel.Alphabet (@arg5))));
      let cert43 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert24 cert39 cert42);
      let cert51 := (@_root_.Equiv.prodCongr (@arg4) (@arg6) (@arg5) (@arg7) (@arg12) (@arg13));
      let cert52 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert37 cert28 cert38 cert34 cert51);
      let cert53 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert39 cert35 cert52);
      let cert55 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg6) (inferInstanceAs (@Schanuel.Alphabet (@arg6))));
      let cert56 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg7) (inferInstanceAs (@Schanuel.Alphabet (@arg7))));
      let cert57 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert55 cert56);
      let cert59 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@arg4) (@arg6) (inferInstanceAs (@Schanuel.Alphabet
        (@arg4))) (inferInstanceAs (@Schanuel.Alphabet (@arg6))) (@arg12));
      let cert60 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert19 cert55 cert59);
      let cert61 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@arg5) (@arg7) (inferInstanceAs (@Schanuel.Alphabet
        (@arg5))) (inferInstanceAs (@Schanuel.Alphabet (@arg7))) (@arg13));
      let cert62 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert23 cert56 cert61);
      let cert63 := (@Schanuel.Circuit.GateSystem.par cert8 cert10 cert19 cert23 cert55 cert56 cert60 cert62);
      let cert64 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg6) (@arg7) (inferInstanceAs (@Schanuel.Alphabet
        (@arg6))) (inferInstanceAs (@Schanuel.Alphabet (@arg7))));
      let cert65 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert57 cert35 cert64);
      (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert24 cert35 (@Schanuel.Circuit.GateSystem.seq cert8
        cert10 cert24 cert39 cert35 cert43 cert53) (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert24 cert57 cert35
        cert63 cert65) (@fun (xarg1 : (@ι)) => let cert74 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert24)) (@xarg1));
      let cert80 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert35)) (@xarg1));
      (@_root_.Equiv.trans cert74 (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert39)) (@xarg1)) cert80 (@Schanuel.Pattern.zipEquiv (@ι)
        (@w) (@P) (@arg4) (@arg5) (inferInstanceAs (@Schanuel.Alphabet (@arg4))) (inferInstanceAs (@Schanuel.Alphabet
        (@arg5))) (@xarg1)) (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert37 cert28 cert38 cert34 cert51 (@xarg1))))
        (@fun (xarg1 : (@ι)) => let cert74 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert24)) (@xarg1));
      let cert80 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert35)) (@xarg1));
      let cert102 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert55)) (@xarg1))
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert56)) (@xarg1))
        (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@arg4) (@arg6) (inferInstanceAs (@Schanuel.Alphabet (@arg4)))
        (inferInstanceAs (@Schanuel.Alphabet (@arg6))) (@arg12) (@xarg1)) (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P)
        (@arg5) (@arg7) (inferInstanceAs (@Schanuel.Alphabet (@arg5))) (inferInstanceAs (@Schanuel.Alphabet (@arg7)))
        (@arg13) (@xarg1)));
      (@_root_.Equiv.trans cert74 (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert57)) (@xarg1)) cert80 cert102 (@Schanuel.Pattern.zipEquiv
        (@ι) (@w) (@P) (@arg6) (@arg7) (inferInstanceAs (@Schanuel.Alphabet (@arg6))) (inferInstanceAs
        (@Schanuel.Alphabet (@arg7))) (@xarg1)))) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert24
        cert39 cert35 cert43 cert53 cert42 cert52 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert24
        cert39 cert42) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert39 cert35 cert52))
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert24 cert57 cert35 cert63 cert65 (@fun (xarg1 :
        (@ι)) => let cert102 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1))
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert55)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1))
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert56)) (@xarg1)) (@Schanuel.Pattern.embedEquiv (@ι) (@w)
        (@P) (@arg4) (@arg6) (inferInstanceAs (@Schanuel.Alphabet (@arg4))) (inferInstanceAs (@Schanuel.Alphabet
        (@arg6))) (@arg12) (@xarg1)) (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@arg5) (@arg7) (inferInstanceAs
        (@Schanuel.Alphabet (@arg5))) (inferInstanceAs (@Schanuel.Alphabet (@arg7))) (@arg13) (@xarg1)));
      cert102) cert64 (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) cert19 cert55 cert23 cert56 cert60
        cert62 cert59 cert61 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert19 cert55 cert59)
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert23 cert56 cert61))
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert57 cert35 cert64)) ?_)); intros; rfl
  map_swap _ _ _ _ := by rename_i arg4 arg5 arg6 arg7; refine (
      let cert8 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
      let cert10 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
      let cert19 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg4) (@arg6));
      let cert23 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg5) (@arg7));
      let cert24 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert19 cert23);
      let cert26 := (@_root_.Prod (@arg5) (@arg4));
      let cert28 := (@Schanuel.Alphabet.instProd (@arg5) (@arg4) (@arg7) (@arg6));
      let cert29 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert26 cert28);
      let cert31 := (@_root_.Prod (@arg4) (@arg5));
      let cert32 := (@Schanuel.Alphabet.instProd (@arg4) (@arg5) (@arg6) (@arg7));
      let cert33 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert31 cert32);
      let cert36 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) (@arg5) (@arg6) (@arg7));
      let cert37 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert24 cert33 cert36);
      let cert40 := (@_root_.Equiv.prodComm (@arg4) (@arg5));
      let cert41 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert31 cert26 cert32 cert28 cert40);
      let cert42 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert33 cert29 cert41);
      let cert44 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert23 cert19);
      let cert46 := (@Schanuel.Circuit.GateSystem.swapG cert8 cert10 cert19 cert23);
      let cert47 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg5) (@arg4) (@arg7) (@arg6));
      let cert48 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert44 cert29 cert47);
      (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert24 cert29 (@Schanuel.Circuit.GateSystem.seq cert8
        cert10 cert24 cert33 cert29 cert37 cert42) (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert24 cert44 cert29
        cert46 cert48) (@fun (xarg1 : (@ι)) => let cert57 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert24)) (@xarg1));
      let cert63 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      (@_root_.Equiv.trans cert57 (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert33)) (@xarg1)) cert63 (@Schanuel.Pattern.zipEquiv (@ι)
        (@w) (@P) (@arg4) (@arg5) (@arg6) (@arg7) (@xarg1)) (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert31 cert26
        cert32 cert28 cert40 (@xarg1)))) (@fun (xarg1 : (@ι)) => let cert57 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert24)) (@xarg1));
      let cert63 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      let cert77 := (@_root_.Equiv.prodComm (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1)));
      (@_root_.Equiv.trans cert57 (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert44)) (@xarg1)) cert63 cert77 (@Schanuel.Pattern.zipEquiv
        (@ι) (@w) (@P) (@arg5) (@arg4) (@arg7) (@arg6) (@xarg1)))) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq
        (@ι) (@w) cert24 cert33 cert29 cert37 cert42 cert36 cert41 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι)
        (@w) cert24 cert33 cert36) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert33 cert29 cert41))
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert24 cert44 cert29 cert46 cert48 (@fun (xarg1 :
        (@ι)) => let cert77 := (@_root_.Equiv.prodComm (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1))
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1)));
      cert77) cert47 (@Schanuel.Presentation.MatrixIso.perm_swapG (@ι) (@w) cert19 cert23)
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert44 cert29 cert47)) ?_)); intros; rfl
  map_assoc _ _ _ _ _ _ := by rename_i arg4 arg5 arg6 arg7 arg8 arg9; refine (
      let cert8 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
      let cert10 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
      let cert19 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg4) (@arg7));
      let cert23 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg5) (@arg8));
      let cert24 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert19 cert23);
      let cert28 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg6) (@arg9));
      let cert29 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert24 cert28);
      let cert31 := (@_root_.Prod (@arg5) (@arg6));
      let cert32 := (@_root_.Prod (@arg4) cert31);
      let cert34 := (@Schanuel.Alphabet.instProd (@arg5) (@arg6) (@arg8) (@arg9));
      let cert35 := (@Schanuel.Alphabet.instProd (@arg4) cert31 (@arg7) cert34);
      let cert36 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert32 cert35);
      let cert38 := (@_root_.Prod (@arg4) (@arg5));
      let cert39 := (@Schanuel.Alphabet.instProd (@arg4) (@arg5) (@arg7) (@arg8));
      let cert40 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert38 cert39);
      let cert41 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert40 cert28);
      let cert45 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) (@arg5) (@arg7) (@arg8));
      let cert46 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert24 cert40 cert45);
      let cert48 := (@Schanuel.Circuit.GateSystem.idG cert8 cert10 cert28);
      let cert49 := (@Schanuel.Circuit.GateSystem.par cert8 cert10 cert24 cert28 cert40 cert28 cert46 cert48);
      let cert50 := (@_root_.Prod cert38 (@arg6));
      let cert51 := (@Schanuel.Alphabet.instProd cert38 (@arg6) cert39 (@arg9));
      let cert52 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert50 cert51);
      let cert53 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) cert38 (@arg6) cert39 (@arg9));
      let cert54 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert41 cert52 cert53);
      let cert57 := (@_root_.Equiv.prodAssoc (@arg4) (@arg5) (@arg6));
      let cert58 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert50 cert32 cert51 cert35 cert57);
      let cert59 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert52 cert36 cert58);
      let cert60 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert41 cert52 cert36 cert54 cert59);
      let cert62 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert23 cert28);
      let cert63 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert19 cert62);
      let cert65 := (@Schanuel.Circuit.GateSystem.assocG cert8 cert10 cert19 cert23 cert28);
      let cert66 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert31 cert34);
      let cert67 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert19 cert66);
      let cert68 := (@Schanuel.Circuit.GateSystem.idG cert8 cert10 cert19);
      let cert69 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg5) (@arg6) (@arg8) (@arg9));
      let cert70 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert62 cert66 cert69);
      let cert71 := (@Schanuel.Circuit.GateSystem.par cert8 cert10 cert19 cert62 cert19 cert66 cert68 cert70);
      let cert72 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) cert31 (@arg7) cert34);
      let cert73 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert67 cert36 cert72);
      let cert74 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert63 cert67 cert36 cert71 cert73);
      (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert29 cert36 (@Schanuel.Circuit.GateSystem.seq cert8
        cert10 cert29 cert41 cert36 cert49 cert60) (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert29 cert63 cert36
        cert65 cert74) (@fun (xarg1 : (@ι)) => let cert83 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      let cert86 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert41)) (@xarg1));
      let cert89 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert36)) (@xarg1));
      let cert99 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert102 := (@_root_.Equiv.refl cert99);
      let cert103 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert24)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert40)) (@xarg1))
        cert99 cert99 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) (@arg5) (@arg7) (@arg8) (@xarg1)) cert102);
      let cert109 := (@_root_.Equiv.trans cert86 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert52)) (@xarg1))
        cert89 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) cert38 (@arg6) cert39 (@arg9) (@xarg1))
        (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert50 cert32 cert51 cert35 cert57 (@xarg1)));
      (@_root_.Equiv.trans cert83 cert86 cert89 cert103 cert109)) (@fun (xarg1 : (@ι)) => let cert83 :=
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
      let cert114 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert63)) (@xarg1));
      let cert89 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert36)) (@xarg1));
      let cert117 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert99 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert121 := (@_root_.Equiv.prodAssoc cert117 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1))
        cert99);
      let cert131 := (@_root_.Equiv.refl cert117);
      let cert133 := (@_root_.Equiv.prodCongr cert117 cert117 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert62)) (@xarg1))
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert66)) (@xarg1)) cert131 (@Schanuel.Pattern.zipEquiv (@ι)
        (@w) (@P) (@arg5) (@arg6) (@arg8) (@arg9) (@xarg1)));
      let cert135 := (@_root_.Equiv.trans cert114 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert67)) (@xarg1))
        cert89 cert133 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) cert31 (@arg7) cert34 (@xarg1)));
      (@_root_.Equiv.trans cert83 cert114 cert89 cert121 cert135)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq
        (@ι) (@w) cert29 cert41 cert36 cert49 cert60 (@fun (xarg1 : (@ι)) => let cert99 :=
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert102 := (@_root_.Equiv.refl cert99);
      let cert103 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert24)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert40)) (@xarg1))
        cert99 cert99 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) (@arg5) (@arg7) (@arg8) (@xarg1)) cert102);
      cert103) (@fun (xarg1 : (@ι)) => let cert86 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert41)) (@xarg1));
      let cert89 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert36)) (@xarg1));
      let cert109 := (@_root_.Equiv.trans cert86 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert52)) (@xarg1))
        cert89 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) cert38 (@arg6) cert39 (@arg9) (@xarg1))
        (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert50 cert32 cert51 cert35 cert57 (@xarg1)));
      cert109) (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) cert24 cert40 cert28 cert28 cert46 cert48
        cert45 (@fun (xarg1 : (@ι)) => let cert99 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert102 := (@_root_.Equiv.refl cert99);
      cert102) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert24 cert40 cert45)
        (@Schanuel.Presentation.MatrixIso.perm_idG (@ι) (@w) cert28)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq
        (@ι) (@w) cert41 cert52 cert36 cert54 cert59 cert53 cert58 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι)
        (@w) cert41 cert52 cert53) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert52 cert36 cert58)))
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert29 cert63 cert36 cert65 cert74 (@fun (xarg1 :
        (@ι)) => let cert117 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert99 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert28)) (@xarg1));
      let cert121 := (@_root_.Equiv.prodAssoc cert117 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1))
        cert99);
      cert121) (@fun (xarg1 : (@ι)) => let cert114 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert63)) (@xarg1));
      let cert89 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert36)) (@xarg1));
      let cert117 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert131 := (@_root_.Equiv.refl cert117);
      let cert133 := (@_root_.Equiv.prodCongr cert117 cert117 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert62)) (@xarg1))
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert66)) (@xarg1)) cert131 (@Schanuel.Pattern.zipEquiv (@ι)
        (@w) (@P) (@arg5) (@arg6) (@arg8) (@arg9) (@xarg1)));
      let cert135 := (@_root_.Equiv.trans cert114 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert67)) (@xarg1))
        cert89 cert133 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) cert31 (@arg7) cert34 (@xarg1)));
      cert135) (@Schanuel.Presentation.MatrixIso.perm_assocG (@ι) (@w) cert19 cert23 cert28)
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert63 cert67 cert36 cert71 cert73 (@fun (xarg1 :
        (@ι)) => let cert117 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert131 := (@_root_.Equiv.refl cert117);
      let cert133 := (@_root_.Equiv.prodCongr cert117 cert117 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert62)) (@xarg1))
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert66)) (@xarg1)) cert131 (@Schanuel.Pattern.zipEquiv (@ι)
        (@w) (@P) (@arg5) (@arg6) (@arg8) (@arg9) (@xarg1)));
      cert133) cert72 (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) cert19 cert19 cert62 cert66 cert68
        cert70 (@fun (xarg1 : (@ι)) => let cert117 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert131 := (@_root_.Equiv.refl cert117);
      cert131) cert69 (@Schanuel.Presentation.MatrixIso.perm_idG (@ι) (@w) cert19)
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert62 cert66 cert69))
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert67 cert36 cert72))) ?_)); intros; rfl
  map_left _ _ := by rename_i arg4 arg5; refine (
      let cert8 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
      let cert10 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
      let cert12 := (@Schanuel.Circuit.GateSystem.unitR cert8 cert10);
      let cert21 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg4) (@arg5));
      let cert22 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert12 cert21);
      let cert26 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@_root_.Unit) (@Schanuel.Alphabet.instUnit));
      let cert27 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert26 cert21);
      let cert53 := (@fun (xarg1 : (@ι)) => let cert37 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert12)) (@xarg1));
      let cert40 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1));
      let cert46 := (@fun (xarg2 : cert37) => (@fun (xarg3 : (@Schanuel.Pattern.Sites (@ι) (@w) (@P) (@xarg1))) =>
        (@_root_.Unit.unit)));
      let cert52 := (@_root_.Equiv.mk cert37 cert40 cert46 (@fun (xarg2 : cert40) => (@_root_.Unit.unit)) (fun _ => rfl)
        (fun _ => rfl));
      cert52);
      let cert54 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert12 cert26 cert53);
      let cert56 := (@Schanuel.Circuit.GateSystem.idG cert8 cert10 cert21);
      let cert57 := (@Schanuel.Circuit.GateSystem.par cert8 cert10 cert12 cert21 cert26 cert21 cert54 cert56);
      let cert59 := (@_root_.Prod (@_root_.Unit) (@arg4));
      let cert61 := (@Schanuel.Alphabet.instProd (@_root_.Unit) (@arg4) (@Schanuel.Alphabet.instUnit) (@arg5));
      let cert62 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert59 cert61);
      let cert64 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@_root_.Unit) (@arg4) (@Schanuel.Alphabet.instUnit)
        (@arg5));
      let cert65 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert27 cert62 cert64);
      let cert68 := (@_root_.Equiv.punitProd (@arg4));
      let cert69 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert59 (@arg4) cert61 (@arg5) cert68);
      let cert70 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert62 cert21 cert69);
      let cert71 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert27 cert62 cert21 cert65 cert70);
      (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert22 cert21 (@Schanuel.Circuit.GateSystem.seq cert8
        cert10 cert22 cert27 cert21 cert57 cert71) (@Schanuel.Circuit.GateSystem.leftG cert8 cert10 cert21) (@fun (xarg1
        : (@ι)) => let cert81 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert27)) (@xarg1));
      let cert84 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert37 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert12)) (@xarg1));
      let cert40 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1));
      let cert46 := (@fun (xarg2 : cert37) => (@fun (xarg3 : (@Schanuel.Pattern.Sites (@ι) (@w) (@P) (@xarg1))) =>
        (@_root_.Unit.unit)));
      let cert52 := (@_root_.Equiv.mk cert37 cert40 cert46 (@fun (xarg2 : cert40) => (@_root_.Unit.unit)) (fun _ => rfl)
        (fun _ => rfl));
      let cert87 := (@_root_.Equiv.refl cert84);
      let cert88 := (@_root_.Equiv.prodCongr cert37 cert40 cert84 cert84 cert52 cert87);
      let cert94 := (@_root_.Equiv.trans cert81 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert62)) (@xarg1))
        cert84 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@_root_.Unit) (@arg4) (@Schanuel.Alphabet.instUnit) (@arg5)
        (@xarg1)) (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert59 (@arg4) cert61 (@arg5) cert68 (@xarg1)));
      (@_root_.Equiv.trans (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert22)) (@xarg1)) cert81 cert84 cert88 cert94)) (@fun (xarg1
        : (@ι)) => let cert84 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      (@_root_.Equiv.punitProd cert84)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert22 cert27
        cert21 cert57 cert71 (@fun (xarg1 : (@ι)) => let cert37 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert12)) (@xarg1));
      let cert40 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1));
      let cert84 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert46 := (@fun (xarg2 : cert37) => (@fun (xarg3 : (@Schanuel.Pattern.Sites (@ι) (@w) (@P) (@xarg1))) =>
        (@_root_.Unit.unit)));
      let cert52 := (@_root_.Equiv.mk cert37 cert40 cert46 (@fun (xarg2 : cert40) => (@_root_.Unit.unit)) (fun _ => rfl)
        (fun _ => rfl));
      let cert87 := (@_root_.Equiv.refl cert84);
      let cert88 := (@_root_.Equiv.prodCongr cert37 cert40 cert84 cert84 cert52 cert87);
      cert88) (@fun (xarg1 : (@ι)) => let cert81 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert27)) (@xarg1));
      let cert84 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert94 := (@_root_.Equiv.trans cert81 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert62)) (@xarg1))
        cert84 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@_root_.Unit) (@arg4) (@Schanuel.Alphabet.instUnit) (@arg5)
        (@xarg1)) (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert59 (@arg4) cert61 (@arg5) cert68 (@xarg1)));
      cert94) (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) cert12 cert26 cert21 cert21 cert54 cert56
        cert53 (@fun (xarg1 : (@ι)) => let cert84 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert87 := (@_root_.Equiv.refl cert84);
      cert87) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert12 cert26 cert53)
        (@Schanuel.Presentation.MatrixIso.perm_idG (@ι) (@w) cert21)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq
        (@ι) (@w) cert27 cert62 cert21 cert65 cert70 cert64 cert69 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι)
        (@w) cert27 cert62 cert64) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert62 cert21 cert69)))
        (@Schanuel.Presentation.MatrixIso.perm_leftG (@ι) (@w) cert21) ?_)); intros; rfl
  map_right _ _ := by rename_i arg4 arg5; refine (
      let cert8 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
      let cert10 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
      let cert19 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg4) (@arg5));
      let cert21 := (@Schanuel.Circuit.GateSystem.unitR cert8 cert10);
      let cert22 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert19 cert21);
      let cert26 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@_root_.Unit) (@Schanuel.Alphabet.instUnit));
      let cert27 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert19 cert26);
      let cert30 := (@Schanuel.Circuit.GateSystem.idG cert8 cert10 cert19);
      let cert55 := (@fun (xarg1 : (@ι)) => let cert39 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert42 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1));
      let cert48 := (@fun (xarg2 : cert39) => (@fun (xarg3 : (@Schanuel.Pattern.Sites (@ι) (@w) (@P) (@xarg1))) =>
        (@_root_.Unit.unit)));
      let cert54 := (@_root_.Equiv.mk cert39 cert42 cert48 (@fun (xarg2 : cert42) => (@_root_.Unit.unit)) (fun _ => rfl)
        (fun _ => rfl));
      cert54);
      let cert56 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert21 cert26 cert55);
      let cert57 := (@Schanuel.Circuit.GateSystem.par cert8 cert10 cert19 cert21 cert19 cert26 cert30 cert56);
      let cert59 := (@_root_.Prod (@arg4) (@_root_.Unit));
      let cert61 := (@Schanuel.Alphabet.instProd (@arg4) (@_root_.Unit) (@arg5) (@Schanuel.Alphabet.instUnit));
      let cert62 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert59 cert61);
      let cert64 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) (@_root_.Unit) (@arg5)
        (@Schanuel.Alphabet.instUnit));
      let cert65 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert27 cert62 cert64);
      let cert68 := (@_root_.Equiv.prodPUnit (@arg4));
      let cert69 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert59 (@arg4) cert61 (@arg5) cert68);
      let cert70 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert62 cert19 cert69);
      let cert71 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert27 cert62 cert19 cert65 cert70);
      (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert22 cert19 (@Schanuel.Circuit.GateSystem.seq cert8
        cert10 cert22 cert27 cert19 cert57 cert71) (@Schanuel.Circuit.GateSystem.rightG cert8 cert10 cert19) (@fun (xarg1
        : (@ι)) => let cert81 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert27)) (@xarg1));
      let cert84 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert39 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert42 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1));
      let cert87 := (@_root_.Equiv.refl cert84);
      let cert48 := (@fun (xarg2 : cert39) => (@fun (xarg3 : (@Schanuel.Pattern.Sites (@ι) (@w) (@P) (@xarg1))) =>
        (@_root_.Unit.unit)));
      let cert54 := (@_root_.Equiv.mk cert39 cert42 cert48 (@fun (xarg2 : cert42) => (@_root_.Unit.unit)) (fun _ => rfl)
        (fun _ => rfl));
      let cert88 := (@_root_.Equiv.prodCongr cert84 cert84 cert39 cert42 cert87 cert54);
      let cert94 := (@_root_.Equiv.trans cert81 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert62)) (@xarg1))
        cert84 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) (@_root_.Unit) (@arg5) (@Schanuel.Alphabet.instUnit)
        (@xarg1)) (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert59 (@arg4) cert61 (@arg5) cert68 (@xarg1)));
      (@_root_.Equiv.trans (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert22)) (@xarg1)) cert81 cert84 cert88 cert94)) (@fun (xarg1
        : (@ι)) => let cert84 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      (@_root_.Equiv.prodPUnit cert84)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert22 cert27
        cert19 cert57 cert71 (@fun (xarg1 : (@ι)) => let cert84 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert39 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert42 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert26)) (@xarg1));
      let cert87 := (@_root_.Equiv.refl cert84);
      let cert48 := (@fun (xarg2 : cert39) => (@fun (xarg3 : (@Schanuel.Pattern.Sites (@ι) (@w) (@P) (@xarg1))) =>
        (@_root_.Unit.unit)));
      let cert54 := (@_root_.Equiv.mk cert39 cert42 cert48 (@fun (xarg2 : cert42) => (@_root_.Unit.unit)) (fun _ => rfl)
        (fun _ => rfl));
      let cert88 := (@_root_.Equiv.prodCongr cert84 cert84 cert39 cert42 cert87 cert54);
      cert88) (@fun (xarg1 : (@ι)) => let cert81 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert27)) (@xarg1));
      let cert84 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert94 := (@_root_.Equiv.trans cert81 (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert62)) (@xarg1))
        cert84 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) (@_root_.Unit) (@arg5) (@Schanuel.Alphabet.instUnit)
        (@xarg1)) (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert59 (@arg4) cert61 (@arg5) cert68 (@xarg1)));
      cert94) (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) cert19 cert19 cert21 cert26 cert30 cert56
        (@fun (xarg1 : (@ι)) => let cert84 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert87 := (@_root_.Equiv.refl cert84);
      cert87) cert55 (@Schanuel.Presentation.MatrixIso.perm_idG (@ι) (@w) cert19)
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert21 cert26 cert55))
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert27 cert62 cert19 cert65 cert70 cert64 cert69
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert27 cert62 cert64)
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert62 cert19 cert69)))
        (@Schanuel.Presentation.MatrixIso.perm_rightG (@ι) (@w) cert19) ?_)); intros; rfl
  map_shuttle _ _ _ _ := by rename_i arg4 arg5 arg6 arg7; refine (
      let cert8 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
      let cert10 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
      let cert19 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg4) (@arg6));
      let cert23 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@arg5) (@arg7));
      let cert24 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert19 cert23);
      let cert25 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert24 cert23);
      let cert27 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@arg4) (@arg5));
      let cert28 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert27 (@arg5));
      let cert30 := (@Schanuel.Alphabet.instProd (@arg4) (@arg5) (@arg6) (@arg7));
      let cert31 := (@Schanuel.Alphabet.instProd cert27 (@arg5) cert30 (@arg7));
      let cert32 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert28 cert31);
      let cert35 := (@_root_.Prod (@arg4) (@arg5));
      let cert36 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert35 cert30);
      let cert37 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert36 cert23);
      let cert41 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) (@arg5) (@arg6) (@arg7));
      let cert42 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert24 cert36 cert41);
      let cert44 := (@Schanuel.Circuit.GateSystem.idG cert8 cert10 cert23);
      let cert45 := (@Schanuel.Circuit.GateSystem.par cert8 cert10 cert24 cert23 cert36 cert23 cert42 cert44);
      let cert46 := (@_root_.Prod cert35 (@arg5));
      let cert47 := (@Schanuel.Alphabet.instProd cert35 (@arg5) cert30 (@arg7));
      let cert48 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert46 cert47);
      let cert49 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) cert35 (@arg5) cert30 (@arg7));
      let cert50 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert37 cert48 cert49);
      let cert53 := (@Schanuel.DyadicLimit.shuttle (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@arg4) (@arg5));
      let cert54 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert46 cert28 cert47 cert31 cert53);
      let cert55 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert48 cert32 cert54);
      let cert56 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert37 cert48 cert32 cert50 cert55);
      let cert58 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert23 cert23);
      let cert59 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 cert19 cert58);
      let cert61 := (@Schanuel.Circuit.GateSystem.assocG cert8 cert10 cert19 cert23 cert23);
      let cert62 := (@Schanuel.Circuit.GateSystem.idG cert8 cert10 cert19);
      let cert64 := (@Schanuel.Circuit.GateSystem.swapG cert8 cert10 cert23 cert23);
      let cert65 := (@Schanuel.Circuit.GateSystem.par cert8 cert10 cert19 cert58 cert19 cert58 cert62 cert64);
      let cert67 := (@Schanuel.Circuit.GateSystem.invG cert8 cert10 cert25 cert59 cert61);
      let cert68 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert59 cert59 cert25 cert65 cert67);
      let cert69 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert25 cert59 cert25 cert61 cert68);
      let cert70 := (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert25 cert37 cert48 cert45 cert50);
      let cert131 := (@fun (xarg1 : (@ι)) => let cert95 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1));
      let cert98 := (@_root_.Equiv.refl cert95);
      let cert99 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert24)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert36)) (@xarg1))
        cert95 cert95 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) (@arg5) (@arg6) (@arg7) (@xarg1)) cert98);
      cert99);
      let cert139 := (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) cert24 cert36 cert23 cert23 cert42
        cert44 cert41 (@fun (xarg1 : (@ι)) => let cert95 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1));
      let cert98 := (@_root_.Equiv.refl cert95);
      cert98) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert24 cert36 cert41)
        (@Schanuel.Presentation.MatrixIso.perm_idG (@ι) (@w) cert23));
      let cert140 := (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert37 cert48 cert49);
      let cert146 := (@fun (xarg1 : (@ι)) => let cert114 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert95 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1));
      let cert115 := (@_root_.Equiv.prodAssoc cert114 cert95 cert95);
      cert115);
      let cert149 := (@Schanuel.Presentation.MatrixIso.perm_assocG (@ι) (@w) cert19 cert23 cert23);
      (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert25 cert32 (@Schanuel.Circuit.GateSystem.seq cert8
        cert10 cert25 cert37 cert32 cert45 cert56) (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert25 cert25 cert48
        cert69 cert70) (@fun (xarg1 : (@ι)) => let cert79 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert82 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert37)) (@xarg1));
      let cert85 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert32)) (@xarg1));
      let cert95 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1));
      let cert98 := (@_root_.Equiv.refl cert95);
      let cert99 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert24)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert36)) (@xarg1))
        cert95 cert95 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) (@arg5) (@arg6) (@arg7) (@xarg1)) cert98);
      let cert102 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert48)) (@xarg1));
      let cert103 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) cert35 (@arg5) cert30 (@arg7) (@xarg1));
      let cert105 := (@_root_.Equiv.trans cert82 cert102 cert85 cert103 (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P)
        cert46 cert28 cert47 cert31 cert53 (@xarg1)));
      (@_root_.Equiv.trans cert79 cert82 cert85 cert99 cert105)) (@fun (xarg1 : (@ι)) => let cert79 :=
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert102 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert48)) (@xarg1));
      let cert110 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert59)) (@xarg1));
      let cert114 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert95 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1));
      let cert115 := (@_root_.Equiv.prodAssoc cert114 cert95 cert95);
      let cert118 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert58)) (@xarg1));
      let cert119 := (@_root_.Equiv.refl cert114);
      let cert121 := (@_root_.Equiv.prodComm cert95 cert95);
      let cert122 := (@_root_.Equiv.prodCongr cert114 cert114 cert118 cert118 cert119 cert121);
      let cert124 := (@_root_.Equiv.symm cert79 cert110 cert115);
      let cert125 := (@_root_.Equiv.trans cert110 cert110 cert79 cert122 cert124);
      let cert126 := (@_root_.Equiv.trans cert79 cert110 cert79 cert115 cert125);
      let cert82 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert37)) (@xarg1));
      let cert98 := (@_root_.Equiv.refl cert95);
      let cert99 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert24)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert36)) (@xarg1))
        cert95 cert95 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) (@arg5) (@arg6) (@arg7) (@xarg1)) cert98);
      let cert103 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) cert35 (@arg5) cert30 (@arg7) (@xarg1));
      let cert127 := (@_root_.Equiv.trans cert79 cert82 cert102 cert99 cert103);
      (@_root_.Equiv.trans cert79 cert79 cert102 cert126 cert127)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq
        (@ι) (@w) cert25 cert37 cert32 cert45 cert56 cert131 (@fun (xarg1 : (@ι)) => let cert82 :=
        (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert37)) (@xarg1));
      let cert102 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert48)) (@xarg1));
      let cert85 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert32)) (@xarg1));
      let cert103 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) cert35 (@arg5) cert30 (@arg7) (@xarg1));
      let cert105 := (@_root_.Equiv.trans cert82 cert102 cert85 cert103 (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P)
        cert46 cert28 cert47 cert31 cert53 (@xarg1)));
      cert105) cert139 (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert37 cert48 cert32 cert50 cert55
        cert49 cert54 cert140 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert48 cert32 cert54)))
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert25 cert25 cert48 cert69 cert70 (@fun (xarg1 :
        (@ι)) => let cert79 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert110 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert59)) (@xarg1));
      let cert114 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert95 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1));
      let cert115 := (@_root_.Equiv.prodAssoc cert114 cert95 cert95);
      let cert118 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert58)) (@xarg1));
      let cert119 := (@_root_.Equiv.refl cert114);
      let cert121 := (@_root_.Equiv.prodComm cert95 cert95);
      let cert122 := (@_root_.Equiv.prodCongr cert114 cert114 cert118 cert118 cert119 cert121);
      let cert124 := (@_root_.Equiv.symm cert79 cert110 cert115);
      let cert125 := (@_root_.Equiv.trans cert110 cert110 cert79 cert122 cert124);
      let cert126 := (@_root_.Equiv.trans cert79 cert110 cert79 cert115 cert125);
      cert126) (@fun (xarg1 : (@ι)) => let cert79 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert82 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert37)) (@xarg1));
      let cert102 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert48)) (@xarg1));
      let cert95 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1));
      let cert98 := (@_root_.Equiv.refl cert95);
      let cert99 := (@_root_.Equiv.prodCongr (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert24)) (@xarg1)) (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert36)) (@xarg1))
        cert95 cert95 (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@arg4) (@arg5) (@arg6) (@arg7) (@xarg1)) cert98);
      let cert103 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) cert35 (@arg5) cert30 (@arg7) (@xarg1));
      let cert127 := (@_root_.Equiv.trans cert79 cert82 cert102 cert99 cert103);
      cert127) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert25 cert59 cert25 cert61 cert68 cert146
        (@fun (xarg1 : (@ι)) => let cert110 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert59)) (@xarg1));
      let cert79 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert114 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert118 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert58)) (@xarg1));
      let cert119 := (@_root_.Equiv.refl cert114);
      let cert95 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1));
      let cert121 := (@_root_.Equiv.prodComm cert95 cert95);
      let cert122 := (@_root_.Equiv.prodCongr cert114 cert114 cert118 cert118 cert119 cert121);
      let cert115 := (@_root_.Equiv.prodAssoc cert114 cert95 cert95);
      let cert124 := (@_root_.Equiv.symm cert79 cert110 cert115);
      let cert125 := (@_root_.Equiv.trans cert110 cert110 cert79 cert122 cert124);
      cert125) cert149 (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert59 cert59 cert25 cert65 cert67
        (@fun (xarg1 : (@ι)) => let cert114 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert118 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert58)) (@xarg1));
      let cert119 := (@_root_.Equiv.refl cert114);
      let cert95 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1));
      let cert121 := (@_root_.Equiv.prodComm cert95 cert95);
      let cert122 := (@_root_.Equiv.prodCongr cert114 cert114 cert118 cert118 cert119 cert121);
      cert122) (@fun (xarg1 : (@ι)) => let cert79 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert25)) (@xarg1));
      let cert110 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert59)) (@xarg1));
      let cert114 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert95 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1));
      let cert115 := (@_root_.Equiv.prodAssoc cert114 cert95 cert95);
      let cert124 := (@_root_.Equiv.symm cert79 cert110 cert115);
      cert124) (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) cert19 cert19 cert58 cert58 cert62 cert64
        (@fun (xarg1 : (@ι)) => let cert114 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame
        (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert19)) (@xarg1));
      let cert119 := (@_root_.Equiv.refl cert114);
      cert119) (@fun (xarg1 : (@ι)) => let cert95 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert23)) (@xarg1));
      let cert121 := (@_root_.Equiv.prodComm cert95 cert95);
      cert121) (@Schanuel.Presentation.MatrixIso.perm_idG (@ι) (@w) cert19) (@Schanuel.Presentation.MatrixIso.perm_swapG
        (@ι) (@w) cert23 cert23)) (@Schanuel.Presentation.MatrixIso.PermTrace.stepInv (@ι) (@w) cert25 cert59 cert61
        cert146 cert149))) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert25 cert37 cert48 cert45
        cert50 cert131 cert49 cert139 cert140)) ?_)); intros; rfl

theorem control (E : ThermalSystem w) {X Y : Type} [Alphabet X] [Alphabet Y]
    (f : X → Equiv.Perm Y) {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    run (P.embed (byKey f)) (run (P.zip X Y) (P.ghz E X a b ⊠ P.ghz E Y c d)) =
      run (P.zip X Y) (P.ghz E X a b ⊠ P.ghz E Y c d) := by
  let e i := (P.zipEquiv X Y i).trans
    ((P.embedEquiv (byKey f) i).trans (P.zipEquiv X Y i).symm)
  have h : P.zip X Y ⨟ P.embed (byKey f) = MatrixIso.perm e ⨟ P.zip X Y := by
    refine (
        let cert8 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
        let cert10 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
        let cert24 := (@Schanuel.Circuit.GateSystem.pair cert8 cert10 (@Schanuel.Pattern.block (@ι) (@w) (@P) (@X)
          (inferInstanceAs (@Schanuel.Alphabet (@X)))) (@Schanuel.Pattern.block (@ι) (@w) (@P) (@Y) (inferInstanceAs
          (@Schanuel.Alphabet (@Y)))));
        let cert26 := (@_root_.Prod (@X) (@Y));
        let cert28 := (@Schanuel.Alphabet.instProd (@X) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X))) (inferInstanceAs
          (@Schanuel.Alphabet (@Y))));
        let cert29 := (@Schanuel.Pattern.block (@ι) (@w) (@P) cert26 cert28);
        let cert33 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X)))
          (inferInstanceAs (@Schanuel.Alphabet (@Y))));
        let cert34 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert24 cert29 cert33);
        let cert41 := (@Schanuel.byKey (@X) (@Y) (@f));
        let cert42 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert26 cert26 cert28 cert28 cert41);
        let cert43 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert29 cert29 cert42);
        let cert60 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert24 cert24 (@e));
        let cert78 := (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert24 cert29 cert33);
        (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert24 cert29 (@Schanuel.Circuit.GateSystem.seq cert8
          cert10 cert24 cert29 cert29 cert34 cert43) (@Schanuel.Circuit.GateSystem.seq cert8 cert10 cert24 cert24 cert29
          cert60 cert34) (@fun (xarg1 : (@ι)) => let cert65 := (@Schanuel.Presentation.Frame.idx (@ι)
          (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert24)) (@xarg1));
        let cert68 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
        let cert69 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X)))
          (inferInstanceAs (@Schanuel.Alphabet (@Y))) (@xarg1));
        (@_root_.Equiv.trans cert65 cert68 cert68 cert69 (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) cert26 cert26 cert28
          cert28 cert41 (@xarg1)))) (@fun (xarg1 : (@ι)) => let cert65 := (@Schanuel.Presentation.Frame.idx (@ι)
          (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert24)) (@xarg1));
        let cert68 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert29)) (@xarg1));
        let cert69 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X)))
          (inferInstanceAs (@Schanuel.Alphabet (@Y))) (@xarg1));
        (@_root_.Equiv.trans cert65 cert65 cert68 (@e (@xarg1)) cert69))
          (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert24 cert29 cert29 cert34 cert43 cert33 cert42
          cert78 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert29 cert29 cert42))
          (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert24 cert24 cert29 cert60 cert34 (@e) cert33
          (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert24 cert24 (@e)) cert78) ?_))
    intros
    rfl
  rw [← run_seq, h, run_seq]
  exact congrArg _ (E.ghz_ctrl e (fun _ _ => rfl) (P.warm_block X) (P.warm_block Y)
    (P.kmul hac) (P.kmul hcd) (P.kmul hdb))

theorem model_dist (E : ThermalSystem w) {X : Type} (x y : P.model.St E.state X) :
    dist x y ^ 2 = dist x.val y.val ^ 2 * Real.log P.k := by
  rw [Model.dist_st, mul_comm, mul_pow]
  exact congrArg _ (Real.sq_sqrt P.log_pos.le)

def broadcast (E : ThermalSystem w) (R : Readout E P) : Broadcast where
  S := P.model.St E.state
  alphabet x := x.ok
  ghz X _ a b := ⟨P.ghz E X a b⟩
  dist_ghz_sq X _ _ _ _ _ hab hcd :=
    (P.model_dist E ..).trans (P.dist_ghz_sq E X hab hcd)
  ghz_prod X Y _ _ _ _ h := Model.St.ext (P.ghz_prod E X Y h)
  run_ghz e _ _ h := Model.St.ext (P.run_embed_ghz E e h)
  run_byKey_ghz f _ _ _ _ hac hcd hdb := Model.St.ext (P.control E f hac hcd hdb)
  dist_run_split_sq_le e _ _ _ hab hbc :=
    (P.model_dist E ..).trans_le (R.dist_run_split_sq_le e hab hbc)

def link (E : ThermalSystem w) (R : Readout E P) : Broadcast.Link E P (P.broadcast E R) where
  early := P.model.valEquiv E.state _
  dist_early _ _ := mul_comm _ _
  wMap_early := Model.wMap_val
  early_pack _ _ := rfl
  early_run _ _ := rfl
  early_ghz _ _ _ _ _ := rfl

/-! ## Word permutations -/

abbrev Shuffles (X : Type) :=
  ∀ i, Equiv.Perm (P.Sites i → X)

variable {P} {X Y : Type}

def parShuffles (f : P.Shuffles X) (g : P.Shuffles Y) : P.Shuffles (X × Y) := fun i =>
  let z : (P.Sites i → X × Y) ≃ (P.Sites i → X) × (P.Sites i → Y) :=
    Equiv.arrowProdEquivProdArrow ..
  z.trans (((f i).prodCongr (g i)).trans z.symm)

theorem parShuffles_apply (f : P.Shuffles X) (g : P.Shuffles Y)
    (i : ι) (z : P.Sites i → X × Y) (j : P.Sites i) :
    parShuffles f g i z j = (f i (Prod.fst ∘ z) j, g i (Prod.snd ∘ z) j) := rfl

def door [Alphabet X] (f : P.Shuffles X) : P.block X ⇝ P.block X :=
  MatrixIso.perm f

theorem door_par [Alphabet X] [Alphabet Y] (f : P.Shuffles X) (g : P.Shuffles Y) :
    door (parShuffles f g) = invG (P.zip X Y) ⨟ door f ⨷ door g ⨟ P.zip X Y := by
  refine (
      let cert21 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@_root_.Prod (@X) (@Y)) (@Schanuel.Alphabet.instProd (@X)
        (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X))) (inferInstanceAs (@Schanuel.Alphabet (@Y)))));
      let cert29 := (@Schanuel.Pattern.parShuffles (@ι) (@w) (@P) (@X) (@Y) (@f) (@g));
      let cert33 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
      let cert35 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
      let cert37 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))));
      let cert38 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@Y))));
      let cert39 := (@Schanuel.Circuit.GateSystem.pair cert33 cert35 cert37 cert38);
      let cert42 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@Y))));
      let cert43 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert39 cert21 cert42);
      let cert44 := (@Schanuel.Circuit.GateSystem.invG cert33 cert35 cert39 cert21 cert43);
      let cert46 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert37 cert37 (@f));
      let cert47 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert38 cert38 (@g));
      let cert48 := (@Schanuel.Circuit.GateSystem.par cert33 cert35 cert37 cert38 cert37 cert38 cert46 cert47);
      let cert49 := (@Schanuel.Circuit.GateSystem.seq cert33 cert35 cert39 cert39 cert21 cert48 cert43);
      let cert84 := (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert39 cert21 cert42);
      (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert21 cert21 (@Schanuel.Presentation.MatrixIso.perm
        (@ι) (@w) cert21 cert21 cert29) (@Schanuel.Circuit.GateSystem.seq cert33 cert35 cert21 cert39 cert21 cert44
        cert49) cert29 (@fun (xarg1 : (@ι)) => let cert58 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert61 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert39)) (@xarg1));
      let cert63 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@Y))) (@xarg1));
      let cert64 := (@_root_.Equiv.symm cert61 cert58 cert63);
      let cert68 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert37)) (@xarg1));
      let cert71 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert38)) (@xarg1));
      let cert74 := (@_root_.Equiv.prodCongr cert68 cert68 cert71 cert71 (@f (@xarg1)) (@g (@xarg1)));
      let cert75 := (@_root_.Equiv.trans cert61 cert61 cert58 cert74 cert63);
      (@_root_.Equiv.trans cert58 cert61 cert58 cert64 cert75)) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι)
        (@w) cert21 cert21 cert29) (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert21 cert39 cert21
        cert44 cert49 (@fun (xarg1 : (@ι)) => let cert61 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert39)) (@xarg1));
      let cert58 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert63 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@Y))) (@xarg1));
      let cert64 := (@_root_.Equiv.symm cert61 cert58 cert63);
      cert64) (@fun (xarg1 : (@ι)) => let cert61 := (@Schanuel.Presentation.Frame.idx (@ι)
        (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert39)) (@xarg1));
      let cert58 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert21)) (@xarg1));
      let cert68 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert37)) (@xarg1));
      let cert71 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert38)) (@xarg1));
      let cert74 := (@_root_.Equiv.prodCongr cert68 cert68 cert71 cert71 (@f (@xarg1)) (@g (@xarg1)));
      let cert63 := (@Schanuel.Pattern.zipEquiv (@ι) (@w) (@P) (@X) (@Y) (inferInstanceAs (@Schanuel.Alphabet (@X)))
        (inferInstanceAs (@Schanuel.Alphabet (@Y))) (@xarg1));
      let cert75 := (@_root_.Equiv.trans cert61 cert61 cert58 cert74 cert63);
      cert75) (@Schanuel.Presentation.MatrixIso.PermTrace.stepInv (@ι) (@w) cert39 cert21 cert43 cert42 cert84)
        (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert39 cert39 cert21 cert48 cert43 (@fun (xarg1 :
        (@ι)) => let cert68 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert37)) (@xarg1));
      let cert71 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert38)) (@xarg1));
      let cert74 := (@_root_.Equiv.prodCongr cert68 cert68 cert71 cert71 (@f (@xarg1)) (@g (@xarg1)));
      cert74) cert42 (@Schanuel.Presentation.MatrixIso.PermTrace.stepPar (@ι) (@w) cert37 cert37 cert38 cert38 cert46
        cert47 (@f) (@g) (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert37 cert37 (@f))
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert38 cert38 (@g))) cert84)) ?_))
  intros
  rfl

theorem door_refl (P : Pattern w) (X : Type) [Alphabet X] :
    door (P := P) (X := X) (fun _ => Equiv.refl _) = idG := by
  refine (
      let cert14 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@X) (inferInstanceAs (@Schanuel.Alphabet (@X))));
      let cert22 := (@fun (xarg1 : (@ι)) => (@_root_.Equiv.refl (∀ (xarg2 : (@Schanuel.Pattern.Sites (@ι) (@w) (@P)
        (@xarg1))), (@X))));
      (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert14 cert14 (@Schanuel.Presentation.MatrixIso.perm
        (@ι) (@w) cert14 cert14 cert22) (@Schanuel.Circuit.GateSystem.idG (@Schanuel.Presentation.ThermalReg (@ι) (@w))
        (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w)) cert14) cert22 (@fun (xarg1 : (@ι)) =>
        (@_root_.Equiv.refl (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
        (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert14)) (@xarg1))))
        (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert14 cert14 cert22)
        (@Schanuel.Presentation.MatrixIso.perm_idG (@ι) (@w) cert14) ?_))
  intros
  rfl

def uniformShuffle (P : Pattern w) (e : X ≃ X) : P.Shuffles X := fun i =>
  Equiv.arrowCongr (Equiv.refl (P.Sites i)) e

theorem door_uniform [Alphabet X] (e : X ≃ X) :
    door (P.uniformShuffle e) = P.embed e := rfl

end Pattern

namespace Broadcast.Link

open Pattern Filter

variable {E : ThermalSystem w} {P : Pattern w} {B : Broadcast} (L : Link E P B)
  {X Y Z W : Type}

def button (f : P.Shuffles X) : B.IsometricAction X :=
  IsometricAction.extend fun [Alphabet X] => {
    push := L.act (door f)
    isometry := L.isometry_act _
    wet := L.wMap_act _
    fixed h := L.early.injective (by
      rw [early_act, L.early_ghz X h]
      exact P.run_perm_ghz E _ h)
  }

theorem push_def [Alphabet X] (f : P.Shuffles X) (x : B X) :
    (L.button f).push x = L.act (door f) x := rfl

theorem push_uniform (e : X ≃ X) (x : B X) :
    (L.button (P.uniformShuffle e)).push x = run e x := by
  let := B.alphabet x
  rw [push_def, door_uniform, act_embed]

theorem push_par (f : P.Shuffles X) (g : P.Shuffles Y) (x : B X) (y : B Y) :
    (L.button (parShuffles f g)).push (x ⊠ y) = (L.button f).push x ⊠ (L.button g).push y := by
  let := B.alphabet x
  let := B.alphabet y
  rw [push_def, push_def, push_def, door_par, act_par]

theorem push_run (f : P.Shuffles X) (g : P.Shuffles Y) (e : X ≃ Y)
    (h : ∀ i z, g i (e ∘ z) = e ∘ f i z) (x : B X) :
    (L.button g).push (run e x) = run e ((L.button f).push x) := by
  let := B.alphabet x
  let : Alphabet Y := Alphabet.of_equiv e
  have he : P.embed e ⨟ door g = door f ⨟ P.embed e := by
    rename_i arg14; refine (
        let cert13 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@X) (@arg14));
        let cert18 := (@Schanuel.Pattern.block (@ι) (@w) (@P) (@Y) (@this));
        let cert21 := (@Schanuel.Presentation.ThermalReg (@ι) (@w));
        let cert23 := (@Schanuel.Presentation.MatrixIso.instGateSystemThermalReg (@ι) (@w));
        let cert29 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@X) (@Y) (@arg14) (@this) (@e));
        let cert30 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert13 cert18 cert29);
        let cert34 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert18 cert18 (@g));
        let cert38 := (@Schanuel.Presentation.MatrixIso.perm (@ι) (@w) cert13 cert13 (@f));
        let cert60 := (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert13 cert18 cert29);
        (@Schanuel.Presentation.MatrixIso.PermTrace.finish (@ι) (@w) cert13 cert18 (@Schanuel.Circuit.GateSystem.seq cert21
          cert23 cert13 cert18 cert18 cert30 cert34) (@Schanuel.Circuit.GateSystem.seq cert21 cert23 cert13 cert13 cert18
          cert38 cert30) (@fun (xarg1 : (@ι)) => let cert47 := (@Schanuel.Presentation.Frame.idx (@ι)
          (@Schanuel.Presentation.Reg.toFrame (@ι) (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert13)) (@xarg1));
        let cert50 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert18)) (@xarg1));
        let cert51 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@X) (@Y) (@arg14) (@this) (@e) (@xarg1));
        (@_root_.Equiv.trans cert47 cert50 cert50 cert51 (@g (@xarg1)))) (@fun (xarg1 : (@ι)) => let cert47 :=
          (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert13)) (@xarg1));
        let cert50 := (@Schanuel.Presentation.Frame.idx (@ι) (@Schanuel.Presentation.Reg.toFrame (@ι)
          (@Schanuel.Presentation.ThermalReg.toReg (@ι) (@w) cert18)) (@xarg1));
        let cert51 := (@Schanuel.Pattern.embedEquiv (@ι) (@w) (@P) (@X) (@Y) (@arg14) (@this) (@e) (@xarg1));
        (@_root_.Equiv.trans cert47 cert47 cert50 (@f (@xarg1)) cert51))
          (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert13 cert18 cert18 cert30 cert34 cert29 (@g)
          cert60 (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert18 cert18 (@g)))
          (@Schanuel.Presentation.MatrixIso.PermTrace.stepSeq (@ι) (@w) cert13 cert13 cert18 cert38 cert30 (@f) cert29
          (@Schanuel.Presentation.MatrixIso.PermTrace.leaf (@ι) (@w) cert13 cert13 (@f)) cert60) ?_))
    exact h
  rw [push_def, push_def, ← L.act_embed, ← L.act_embed, ← act_seq, he, act_seq]

theorem push_join (f : P.Shuffles (X × Y)) (g : P.Shuffles (Z × W))
    (u : P.Shuffles ((X × Z) × (Y × W)))
    (h : ∀ i z, u i (Equiv.prodProdProdComm X Y Z W ∘ z) =
      Equiv.prodProdProdComm X Y Z W ∘ parShuffles f g i z)
    (x : B (X × Y)) (y : B (Z × W)) :
    (L.button u).push (join x y) = join ((L.button f).push x) ((L.button g).push y) := by
  rw [join, L.push_run _ _ _ h, push_par, join]

theorem push_commutation (f g u v : P.Shuffles X)
    (h : ∀ᶠ i in (w.U : Filter ι), ∀ z, f i (g i z) = u i (v i z)) (x : B X) :
    (L.button f).push ((L.button g).push x) = (L.button u).push ((L.button v).push x) := by
  let := B.alphabet x
  apply L.early.injective
  simp only [push_def, ← act_seq, early_act]
  apply E.run_congr
  unfold door
  erw [MatrixIso.perm_seq, MatrixIso.perm_seq]
  filter_upwards [h] with i hi
  exact congrArg _ (Equiv.ext hi :
    ((g i).trans (f i) : P.block X i ≃ P.block X i) = (v i).trans (u i))

theorem fixed_read (R : Readout E P) [Alphabet X] (f : P.Shuffles X) (g : X → Y)
    (h : ∀ i z z', g ∘ z = g ∘ z' → g ∘ f i z = g ∘ f i z')
    {b t : ℝ} (hb : b ≤ 0) (ht : 0 ≤ t) :
    (L.button f).push (L.early.symm (R.read g b 0 t)) = L.early.symm (R.read g b 0 t) := by
  apply L.early.injective
  rw [push_def, early_act, Equiv.apply_symm_apply]
  exact R.invariant g f (fun i z z' hz => congrFun (h i z z' (funext hz))) hb ht

end Broadcast.Link
end OAI.NumberTheory.Transcendence.Schanuel

/-!
# Replicas as site bits

This supplies the replica operations of ReplicaSwap by actual permutations of the
sites. The external copy index (Bool) and a site bit can be exchanged. This
is the fan. Turn just toggles a site bit (on one factor). The operations are
globally defined (identity for a bit out of range), satisfy the naturality
and product laws everywhere, and the switch and commutation identities
pointwise eventually for each relevant bit index.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Filter

variable {ι : Type} {w : Presentation.ThermalScale ι}

namespace DyadicLimit.SiteBits

open Pattern Broadcast

variable (P : Pattern w)

/-! ## Index permutations -/

def coord (i : ι) : P.Sites i ≃ (Fin (P.bits i) → Bool) :=
  Fintype.equivOfCardEq (by simp)

def toggled (n : ℕ) (i : ι) (j : P.Sites i) : P.Sites i :=
  if h : n < P.bits i then
    (coord P i).symm (Function.update (coord P i j) ⟨n, h⟩ (!(coord P i j ⟨n, h⟩)))
  else j

def spun (n : ℕ) (i : ι) (p : P.Sites i × Bool) : P.Sites i × Bool :=
  if h : n < P.bits i then
    ((coord P i).symm (Function.update (coord P i p.1) ⟨n, h⟩ p.2), coord P i p.1 ⟨n, h⟩)
  else p

lemma toggled_twice (n : ℕ) (i : ι) : Function.Involutive (toggled P n i) := by
  intro j
  by_cases h : n < P.bits i <;> simp [toggled, h, Function.update_idem]

lemma spun_twice (n : ℕ) (i : ι) : Function.Involutive (spun P n i) := by
  intro j
  by_cases h : n < P.bits i <;> simp [spun, h, Function.update_idem]

def step (n : ℕ) (i : ι) (p : P.Sites i × Bool) : P.Sites i × Bool :=
  (toggled P n i p.1, p.2)

lemma spun_not {n : ℕ} {i : ι} (h : n < P.bits i) (p : P.Sites i × Bool) :
    spun P n i (p.1, !p.2) = step P n i (spun P n i p) := by
  simp [step, spun, toggled, h, Function.update_idem]

lemma step_spun {m n : ℕ} {i : ι} (h : m ≠ n) (hm : m < P.bits i) (hn : n < P.bits i)
    (p : P.Sites i × Bool) :
    step P m i (spun P n i p) = spun P n i (step P m i p) := by
  have h' : (⟨m, hm⟩ : Fin (P.bits i)) ≠ ⟨n, hn⟩ := fun e => h (congrArg Fin.val e)
  simp only [step, spun, toggled, dite_eq_left hm, dite_eq_left hn, Equiv.apply_symm_apply,
    Function.update_of_ne h', Function.update_of_ne h'.symm, Function.update_comm h']

/-! ## Permutations of words -/

variable {P} {X Y : Type}

/-- View a paired word as recording the content of each cell. -/
def cell {S : Type} : (S → X × X) ≃ (S × Bool → X) :=
  (Equiv.arrowCongr (Equiv.refl S) (Equiv.boolArrowEquivProd X).symm).trans (Equiv.curry ..).symm

def fan (P : Pattern w) (n : ℕ) : P.Shuffles (X × X) := fun i =>
  cell.trans ((Equiv.arrowCongr (spun_twice P n i).toPerm (Equiv.refl X)).trans cell.symm)

def flip (P : Pattern w) (n : ℕ) : P.Shuffles X := fun i =>
  Equiv.arrowCongr (toggled_twice P n i).toPerm (Equiv.refl X)

def turn (P : Pattern w) (n : ℕ) : P.Shuffles (X × Y) :=
  parShuffles (flip P n) (fun _ => Equiv.refl _)

def double (P : Pattern w) (n : ℕ) : P.Shuffles ((X × Y) × (X × Y)) :=
  parShuffles (turn P n) (turn P n)

lemma cell_fan (n : ℕ) (i : ι) (z : P.Sites i → X × X) (p : P.Sites i × Bool) :
    cell (fan P n i z) p = cell z (spun P n i p) := by
  rw [fan, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

lemma cell_double (n : ℕ) (i : ι) (z : P.Sites i → (X × Y) × (X × Y))
    (p : P.Sites i × Bool) :
    cell (double P n i z) p = ((cell z (step P n i p)).1, (cell z p).2) := by
  rcases p with ⟨_, _|_⟩ <;> rfl

lemma cell_switch (i : ι) (z : P.Sites i → (X × Y) × (X × Y)) (p : P.Sites i × Bool) :
    cell (P.uniformShuffle (switch X Y) i z) p = ((cell z (p.1, !p.2)).1, (cell z p).2) := by
  rcases p with ⟨_, _|_⟩ <;> rfl

lemma cell_map {S : Type} (f : X → Y) (z : S → X × X) (p : S × Bool) :
    cell (Prod.map f f ∘ z) p = f (cell z p) := by
  rcases p with ⟨_, _|_⟩ <;> rfl

lemma fan_map (n : ℕ) (f : X → Y) (i : ι) (z : P.Sites i → X × X) :
    fan P n i (Prod.map f f ∘ z) = Prod.map f f ∘ fan P n i z := by
  apply cell.injective
  funext p
  rw [cell_fan, cell_map, cell_map, cell_fan]

lemma fan_weave (n : ℕ) (i : ι) (z : P.Sites i → (X × X) × (Y × Y)) :
    fan P n i (Equiv.prodProdProdComm X X Y Y ∘ z) =
      Equiv.prodProdProdComm X X Y Y ∘ parShuffles (fan P n) (fan P n) i z := by
  have h₁ := fan_map n Prod.fst i (Equiv.prodProdProdComm X X Y Y ∘ z)
  have h₂ := fan_map n Prod.snd i (Equiv.prodProdProdComm X X Y Y ∘ z)
  funext j
  exact (Equiv.prodProdProdComm X Y X Y).injective
    (Prod.ext (congrFun h₁.symm j) (congrFun h₂.symm j))

variable (P)

lemma fan_switch (n : ℕ) :
    ∀ᶠ i in (w.U : Filter ι), ∀ z : P.Sites i → (X × Y) × (X × Y),
      P.uniformShuffle (switch X Y) i (fan P n i z) = fan P n i (double P n i z) := by
  filter_upwards [P.tendsto_bits.eventually (eventually_gt_atTop n)] with i hn z
  apply cell.injective
  funext p
  rw [cell_switch, cell_fan, cell_fan, cell_fan, cell_double, spun_not P hn]

lemma fan_double {m n : ℕ} (h : m ≠ n) :
    ∀ᶠ i in (w.U : Filter ι), ∀ z : P.Sites i → (X × Y) × (X × Y),
      fan P n i (double P m i z) = double P m i (fan P n i z) := by
  filter_upwards [P.tendsto_bits.eventually (eventually_gt_atTop m),
    P.tendsto_bits.eventually (eventually_gt_atTop n)] with i hm hn z
  apply cell.injective
  funext p
  rw [cell_fan, cell_double, cell_double, cell_fan, cell_fan, step_spun P h hm hn]

/-! ## Assembly -/

variable {P} {E : ThermalSystem w} {B : Broadcast}

def fold (L : Link E P B) : B.ReplicaSwap where
  fan n := L.button (fan P n)
  turn n := L.button (turn P n)
  fan_run e x n := L.push_run _ _ _ (fan_map n e) x
  fan_join x y n := L.push_join _ _ _ (fan_weave n) x y
  turn_join x z n := L.push_join _ _ _ (fun _ _ => rfl) x z
  switch_fan x n := by
    rw [← L.push_uniform, ← L.push_par]
    exact L.push_commutation _ _ _ _ (fan_switch P n) _
  fan_turn {_ _} x {m n} h := by
    rw [← L.push_par, ← double, L.push_commutation _ _ _ _ (fan_double P h)]
    exact (L.button _).isometry.dist_eq _ _

def design (L : Link E P B) (R : Readout E P) : Design E P B where
  fold := fold L
  link := L
  readout := R
  fixed f n _ _ hb ht := L.fixed_read R _ _ (fun i z z' h => by
    rw [← fan_map n f, ← fan_map n f, h]) hb ht
  gate X _ n := by
    refine ⟨door (flip P n), fun Y _ x => ?_⟩
    change _ = (L.button (turn P n)).push x
    rw [L.push_def, turn, door_par, door_refl]

end DyadicLimit.SiteBits

public theorem TransmissionLaw.of_estimates (h : ReadoutLaw) : TransmissionLaw where
  exists_tr E P := by
    obtain ⟨R⟩ := h E P
    exact ⟨_, _, ⟨(DyadicLimit.SiteBits.design (P.link E R) R).transmission⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel
