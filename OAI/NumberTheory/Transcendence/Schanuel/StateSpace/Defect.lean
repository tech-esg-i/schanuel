module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Reading
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Trace
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Busemann

-- MathDB adaptation. Explicit proofs below replace the upstream tactic calls.
/-!
# Shear defects and entropy (§D3)
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

attribute [local instance] proveReading

section

variable {X Y Z W : Type}

variable {A : StateSpace} {x : A X} {y : A Y}

lemma lineup_map {f : X → Z} {g : Y → W} (d : Z ≃ W)
    {e : X ≃ Y} (h : run e x = y) (k : ∀ p, g (e p) = d (f p)) :
    entropy x f = entropy y g := by
  rw [← h, entropy_run]
  apply entropy_congr
  · intro p q h
    dsimp only
    rw [k, k, h]
  · intro p q h
    dsimp only at h
    rw [k, k] at h
    exact d.injective h

lemma lineup {f : X → Z} {g : Y → Z} {e : X ≃ Y}
    (h : run e x = y) (k : ∀ p, g (e p) = f p) :
    entropy x f = entropy y g :=
  lineup_map (Equiv.refl Z) h k

lemma total_left (x : A X) (y : A Y) :
    entropy (x ⊠ y) Prod.fst = - A.length x :=
  (entropy_pack_left x y id).trans (entropy_id _)

lemma total_right (x : A X) (y : A Y) :
    entropy (x ⊠ y) Prod.snd = - A.length y :=
  (entropy_pack_right x y id).trans (entropy_id _)

lemma defect_run_expr [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    defect f x y = entropy (run (shear f) (x ⊠ y)) Prod.snd + A.length y := by
  rw [entropy_run]
  rfl

end

lemma ok_D_sub {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
    D x y - D y x = A.length x - A.length y := by
  have h : entropy (y ⊠ x) (fun p => p.2 - p.1) = entropy (x ⊠ y) (fun p => p.2 - p.1) := by
    apply lineup_map (Equiv.neg X)
    · exact (
        let cert5 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@X));
        let cert9 := (@Schanuel.StateSpace.S (@A));
        let cert11 := (@Schanuel.StateSpace.wires (@A));
        let cert14 := (@Schanuel.Circuit.GateSystem.swapG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@X));
        let cert17 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
        let cert18 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@X) (@X) (@X)
          cert17 cert17);
        let cert19 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert5 cert5 cert5
          cert14 cert18);
        let cert22 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 cert11);
        let cert26 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 cert22 (@X) (@X)
          (@y) (@x));
        let cert27 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 cert22 (@X) (@X)
          (@x) (@y));
        let cert29 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 cert22 cert5
          cert5 cert19 cert26);
        (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert5 cert5 cert5 cert9
          cert11 cert19 cert18 cert14 cert26 cert27 cert29 cert27 (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) cert5)
          cert29) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@X) (@X) (@X)
          cert9 cert11 cert17 cert17 (@x) (@y) (@x) (@y) (@Schanuel.Circuit.Wires.run_id (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert9 cert11 (@X) (@x)) (@Schanuel.Circuit.Wires.run_id (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert9 cert11 (@X) (@y))) (@_root_.Eq.refl (@_root_.Equiv cert5 cert5)
          cert19) (@Schanuel.Circuit.Wires.run_swap (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 cert11 (@X) (@X)
          (@y) (@x))))
    · simp
  simp [D, defect, h]

lemma ok_defect_nonneg {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    0 ≤ defect f x y := by
  have h := entropy_axes (x ⊠ y) (shear f)
  simp only [shear_apply, length_pack, total_left] at h
  unfold defect
  linarith

lemma ok_defect_zero {A : StateSpace} {X Y : Type} [AddCommGroup Y] (x : A X) (y : A Y) :
    defect (fun _ => 0) x y = 0 := by
  simp [defect, total_right]

lemma ok_defect_eq_zero {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y)
    (h : run (shear f) (x ⊠ y) = x ⊠ y) :
    defect f x y = 0 := by
  rw [defect_run_expr, h, total_right, neg_add_cancel]

lemma ok_defect_shift {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) (s : ℝ) :
    defect f (A.shift x s) (A.shift y s) = defect f x y := by
  have := A.alphabet x
  have := A.alphabet y
  rw [defect_run_expr, defect_run_expr, ← shift_pack, run_shift, entropy_shift,
    length_shift, shannon_snd]
  ring

lemma ok_continuous_defect {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) :
    Continuous (fun p : A X × A Y => defect f p.1 p.2) :=
  ((continuous_entropy _).comp continuous_pack).add (A.continuous_length.comp continuous_snd)

lemma ok_defect_chord {A : StateSpace} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) (x x' : A X) (y y' : A Y) (t : I) :
    defect f (chord x x' t) (chord y y' t) ≤
    (1 - t : ℝ) * defect f x y + t * defect f x' y' := by
  rw [defect, ← chord_pack, length_chord]
  unfold defect
  linear_combination entropy_chord (x ⊠ y) (x' ⊠ y') t (fun p => p.2 - f p.1)

open MeasureTheory in
lemma ok_defect_wCenter {A : StateSpace} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) (x : C(Circle,A X)) (y : C(Circle,A Y)) :
    defect f (wCenter x) (wCenter y) ≤ ∫ z, defect f (x z) (y z) ∂circleMeasure := by
  have := A.alphabet (wCenter y)
  let z : C(Circle,A (X × Y)) :=
    ⟨fun p => x p ⊠ y p, continuous_pack.comp (x.continuous.prodMk y.continuous)⟩
  have hp := PreservesInterpolation.wMap_pack.map x y z (fun _ => rfl)
  unfold defect
  rw [hp, integral_add]
  · apply add_le_add (entropy_wCenter z _)
    simp_rw [length_neg]
    exact (A.anchorLine Y).neg.bus_wCenter y
  · exact loop_integrable ((continuous_entropy _).comp z.continuous)
  · exact loop_integrable (A.continuous_length.comp y.continuous)

lemma ok_defect_run {A : StateSpace} {X Y Z : Type} [AddCommGroup Y]
    (e : X ≃ Z) (x : A X) (y : A Y) (f : Z → Y) :
    defect f (run e x) y = defect (fun p => f (e p)) x y := by
  unfold defect
  apply congrArg (· + _)
  symm
  apply lineup
  · exact (
      let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
      let cert8 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@Y));
      let cert12 := (@Schanuel.StateSpace.S (@A));
      let cert14 := (@Schanuel.StateSpace.wires (@A));
      let cert17 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6);
      let cert22 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
      let cert23 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@Z) (@Y)
        (@e) cert22);
      let cert24 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert6 cert8
        cert17 cert23);
      let cert27 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert14);
      let cert32 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert27 (@X)
        (@Y) (@x) (@y));
      let cert34 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert27 cert6
        cert8 cert24 cert32);
      let cert35 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert27 (@X) (@Z)
        (@e) (@x));
      (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert6 cert8 cert12
        cert14 cert24 cert23 cert17 cert32 cert32 cert34 (@Schanuel.Circuit.Wiring.pack (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert12 cert27 (@Z) (@Y) cert35 (@y)) (@_root_.Eq.refl
        (@Schanuel.StateSpace.S (@A) cert8) cert34) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@Z) (@Y) cert12 cert14 (@e) cert22 (@x) (@y) cert35 (@y)
        (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) (@Z)) cert35) (@Schanuel.Circuit.Wires.run_id (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert12 cert14 (@Y) (@y))) (@_root_.Eq.refl (@_root_.Equiv cert6 cert8)
        cert24) (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert14 cert6
        cert32)))
  · intro; rfl

lemma ok_defect_run_target {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (e : Y ≃+ Z) (x : A X) (y : A Y) (f : X → Z) :
    defect f x (run e.toEquiv y) = defect (fun p => e.symm (f p)) x y := by
  rw [defect, defect, length_run]
  apply congrArg (· + _)
  symm
  apply lineup_map e.toEquiv
  · exact (
      let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
      let cert8 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z));
      let cert12 := (@Schanuel.StateSpace.S (@A));
      let cert14 := (@Schanuel.StateSpace.wires (@A));
      let cert17 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6);
      let cert19 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
      let cert41 := (@_root_.AddEquiv.toEquiv (@Y) (@Z) (@_root_.AddCommMagma.toAdd (@Y)
        (@_root_.AddCommSemigroup.toAddCommMagma (@Y) (@_root_.AddCommMonoid.toAddCommSemigroup (@Y)
        (@_root_.AddCommGroup.toAddCommMonoid (@Y) (inferInstanceAs (@_root_.AddCommGroup (@Y)))))))
        (@_root_.AddCommMagma.toAdd (@Z) (@_root_.AddCommSemigroup.toAddCommMagma (@Z)
        (@_root_.AddCommMonoid.toAddCommSemigroup (@Z) (@_root_.AddCommGroup.toAddCommMonoid (@Z) (inferInstanceAs
        (@_root_.AddCommGroup (@Z))))))) (@e));
      let cert42 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Z)
        cert19 cert41);
      let cert43 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert6 cert8
        cert17 cert42);
      let cert46 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert14);
      let cert51 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert46 (@X)
        (@Y) (@x) (@y));
      let cert53 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert46 cert6
        cert8 cert43 cert51);
      let cert54 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert46 (@Y) (@Z)
        cert41 (@y));
      (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert6 cert8 cert12
        cert14 cert43 cert42 cert17 cert51 cert51 cert53 (@Schanuel.Circuit.Wiring.pack (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert12 cert46 (@X) (@Z) (@x) cert54) (@_root_.Eq.refl
        (@Schanuel.StateSpace.S (@A) cert8) cert53) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Z) cert12 cert14 cert19 cert41 (@x) (@y) (@x) cert54
        (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert14 (@X) (@x))
        (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) (@Z)) cert54)) (@_root_.Eq.refl (@_root_.Equiv cert6 cert8) cert43)
        (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert14 cert6 cert51)))
  · simp

lemma ok_defect_pack {A : StateSpace} {X Y Z W : Type} [AddCommGroup Z] [AddCommGroup W]
    (f : X → Z) (g : Y → W) (x : A X) (y : A Y) (z : A Z) (w : A W) :
    defect (Prod.map f g) (x ⊠ y) (z ⊠ w) = defect f x z + defect g y w := by
  rw [defect, defect, defect, length_pack, add_add_add_comm _ (A.length z),
    ← entropy_pack]
  apply congrArg (· + _)
  apply lineup
  · exact (
      let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
      let cert9 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@W));
      let cert10 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert9);
      let cert11 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z));
      let cert12 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@W));
      let cert13 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert12);
      let cert17 := (@Schanuel.StateSpace.S (@A));
      let cert19 := (@Schanuel.StateSpace.wires (@A));
      let cert23 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
      let cert24 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
      let cert25 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y)
        cert23 cert24);
      let cert26 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z));
      let cert27 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@W));
      let cert28 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@W) (@Z) (@W)
        cert26 cert27);
      let cert29 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert9 cert6
        cert9 cert25 cert28);
      let cert32 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) cert12);
      let cert33 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert32);
      let cert34 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) cert9);
      let cert35 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert34);
      let cert37 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) cert9);
      let cert38 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
      let cert39 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert38 (@W));
      let cert40 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z) (@W));
      let cert41 := (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert39 cert34
        cert40);
      let cert42 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@Y));
      let cert43 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert42 (@W));
      let cert45 := (@Schanuel.Circuit.GateSystem.swapG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
      let cert46 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert38 (@W) cert42
        (@W) cert45 cert27);
      let cert47 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@Y) (@W));
      let cert48 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert39 cert43
        cert32 cert46 cert47);
      let cert49 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert34 cert39
        cert32 cert41 cert48);
      let cert50 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert34 (@X)
        cert32 cert23 cert49);
      let cert51 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert35
        cert33 cert37 cert50);
      let cert52 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z)
        cert12);
      let cert53 := (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13 cert33
        cert52);
      let cert54 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert33
        cert13 cert51 cert53);
      let cert55 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@X) (@Z)
        cert23 cert26);
      let cert56 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@W) (@Y) (@W)
        cert24 cert27);
      let cert57 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert12
        cert11 cert12 cert55 cert56);
      let cert58 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert13
        cert13 cert54 cert57);
      let cert59 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert10
        cert13 (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert10 cert29)
        cert58);
      let cert63 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert19);
      let cert68 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert63 (@X)
        (@Y) (@x) (@y));
      let cert73 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert63 (@Z)
        (@W) (@z) (@w));
      let cert74 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert63 cert6
        cert9 cert68 cert73);
      let cert75 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert63 (@X)
        (@Z) (@x) (@z));
      let cert76 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert63 (@Y)
        (@W) (@y) (@w));
      let cert77 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert63 cert11
        cert12 cert75 cert76);
      let cert80 := (@_root_.Prod (@X) (@Y));
      let cert81 := (@_root_.Prod (@Z) (@W));
      let cert82 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert80 cert81);
      let cert83 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert63 cert80
        cert81 cert68 cert73);
      let cert88 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert19 (@X)
        (@x));
      let cert89 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert19 (@Y)
        (@y));
      let cert91 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert19 (@Z)
        (@z));
      let cert92 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert19 (@W)
        (@w));
      let cert103 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert63 (@Z)
        cert12 (@z) cert76);
      let cert104 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert63 (@X)
        cert32 (@x) cert103);
      let cert105 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert63 (@Y)
        cert9 (@y) cert73);
      let cert109 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert63 (@Y)
        (@Z) (@y) (@z));
      let cert110 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert63 cert38
        (@W) cert109 (@w));
      let cert114 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert63 (@Z)
        (@Y) (@z) (@y));
      (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert13 cert13
        cert17 cert19 (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert10
        cert13 cert29 cert59) cert57 cert54 cert74 cert77 (@Schanuel.Circuit.Wiring.run (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert17 cert63 cert82 cert13 cert59 cert83) cert77
        (@Schanuel.Circuit.Checks.ev_compile (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert82 cert13 cert17
        cert19 cert29 cert74 cert83 cert59 (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert6 cert9 cert80 cert81 cert17 cert19 cert25 cert28 cert68 cert73 cert68
        cert73 (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y)
        cert17 cert19 cert23 cert24 (@x) (@y) (@x) (@y) cert88 cert89) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) (@Z) (@W) (@Z) (@W) cert17 cert19 cert26 cert27 (@z) (@w) (@z) (@w) cert91
        cert92))) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert12 cert11
        cert12 cert17 cert19 cert55 cert56 cert75 cert76 cert75 cert76 (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@X) (@Z) cert17 cert19 cert23 cert26 (@x) (@z) (@x) (@z) cert88
        cert91) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@W) (@Y) (@W)
        cert17 cert19 cert24 cert27 (@y) (@w) (@y) (@w) cert89 cert92)) (@Schanuel.Circuit.self_seq_inv_cancel (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert10 cert10 cert13 (@Schanuel.Circuit.instCoherentType) cert29 cert58)
        (@Schanuel.Circuit.Checks.ev_seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert33 cert13 cert17
        cert19 cert51 cert53 cert74 cert104 cert77 (@Schanuel.Circuit.Checks.ev_seq (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert10 cert35 cert33 cert17 cert19 cert37 cert50 cert74
        (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert63 (@X) cert34 (@x)
        cert105) cert104 (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert19
        (@X) (@Y) cert9 (@x) (@y) cert73) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) (@X) cert34 (@X) cert32 cert17 cert19 cert23 cert49 (@x) cert105 (@x)
        cert103 cert88 (@Schanuel.Circuit.Checks.ev_seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert34 cert39
        cert32 cert17 cert19 cert41 cert48 cert105 cert110 cert103 (@Schanuel.Circuit.Checks.ev_inv (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert39 cert34 cert17 cert19 cert40 cert110 cert105
        (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert19 (@Y) (@Z) (@W)
        (@y) (@z) (@w))) (@Schanuel.Circuit.Checks.ev_seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert39 cert43
        cert32 cert17 cert19 cert46 cert47 cert110 (@Schanuel.Circuit.Wiring.pack (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert17 cert63 cert42 (@W) cert114 (@w)) cert103
        (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert38 (@W) cert42 (@W) cert17
        cert19 cert45 cert27 cert109 (@w) cert114 (@w) (@Schanuel.Circuit.Wires.run_swap (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert17 cert19 (@Y) (@Z) (@y) (@z)) cert92)
        (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert17 cert19 (@Z) (@Y) (@W)
        (@z) (@y) (@w)))))) (@Schanuel.Circuit.Checks.ev_inv (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13
        cert33 cert17 cert19 cert52 cert77 cert104 (@Schanuel.Circuit.Wires.run_assoc (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert17 cert19 (@X) (@Z) cert12 (@x) (@z) cert76)))))
  · intro; rfl

lemma ok_defect_pack_src {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (f : X → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => f p.1) (x ⊠ y) z = defect f x z := by
  unfold defect
  apply congrArg (· + _)
  rw [← entropy_pack_left (x ⊠ z) y]
  apply lineup
  · exact (
      let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
      let cert8 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 (@Z));
      let cert9 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z));
      let cert10 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Y));
      let cert14 := (@Schanuel.StateSpace.S (@A));
      let cert16 := (@Schanuel.StateSpace.wires (@A));
      let cert18 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@Y));
      let cert19 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert18);
      let cert20 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
      let cert21 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert20);
      let cert23 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@Z));
      let cert26 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
      let cert28 := (@Schanuel.Circuit.GateSystem.swapG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
      let cert29 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert20 (@X)
        cert18 cert26 cert28);
      let cert30 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert21 cert19
        cert23 cert29);
      let cert32 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@Y));
      let cert33 := (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert19
        cert32);
      let cert34 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert19 cert10
        cert30 cert33);
      let cert35 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z));
      let cert36 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@X) (@Z)
        cert26 cert35);
      let cert37 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
      let cert38 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Y) cert9
        (@Y) cert36 cert37);
      let cert39 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10
        cert34 cert38);
      let cert42 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16);
      let cert50 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 cert6
        (@Z) (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 (@X) (@Y) (@x)
        (@y)) (@z));
      let cert51 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 (@X)
        (@Z) (@x) (@z));
      let cert52 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 cert9
        (@Y) cert51 (@y));
      let cert54 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 cert8
        cert10 cert39 cert50);
      let cert60 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X)
        (@x));
      let cert70 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 (@Z)
        (@Y) (@z) (@y));
      let cert71 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 (@X)
        cert18 (@x) cert70);
      let cert72 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 (@Y)
        (@Z) (@y) (@z));
      (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10 cert14
        cert16 cert39 cert38 cert34 cert50 cert52 cert54 cert52 (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) cert10)
        cert54) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Y) cert9 (@Y)
        cert14 cert16 cert36 cert37 cert51 (@y) cert51 (@y) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@X) (@Z) cert14 cert16 cert26 cert35 (@x) (@z) (@x) (@z) cert60
        (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Z) (@z)))
        (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Y) (@y)))
        (@_root_.Eq.refl (@_root_.Equiv cert8 cert10) cert39) (@Schanuel.Circuit.Checks.ev_seq (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert8 cert19 cert10 cert14 cert16 cert30 cert33 cert50 cert71 cert52
        (@Schanuel.Circuit.Checks.ev_seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert21 cert19 cert14
        cert16 cert23 cert29 cert50 (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14
        cert42 (@X) cert20 (@x) cert72) cert71 (@Schanuel.Circuit.Wires.run_assoc (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X) (@Y) (@Z) (@x) (@y) (@z))
        (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert20 (@X) cert18 cert14
        cert16 cert26 cert28 (@x) cert72 (@x) cert70 cert60 (@Schanuel.Circuit.Wires.run_swap (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Y) (@Z) (@y) (@z)))) (@Schanuel.Circuit.Checks.ev_inv
        (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert19 cert14 cert16 cert32 cert52 cert71
        (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X) (@Z) (@Y)
        (@x) (@z) (@y))))))
  · intro; rfl

lemma defect_pack_src_right {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (f : Y → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => f p.2) (x ⊠ y) z = defect f y z := by
  unfold defect
  apply congrArg (· + _)
  rw [← entropy_pack_right x (y ⊠ z)]
  apply lineup
  · exact (
      let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
      let cert8 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 (@Z));
      let cert9 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
      let cert10 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert9);
      let cert14 := (@Schanuel.StateSpace.S (@A));
      let cert16 := (@Schanuel.StateSpace.wires (@A));
      let cert19 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@Z));
      let cert22 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
      let cert23 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
      let cert24 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z));
      let cert25 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z) (@Y) (@Z)
        cert23 cert24);
      let cert26 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert9 (@X)
        cert9 cert22 cert25);
      let cert27 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10
        cert19 cert26);
      let cert30 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16);
      let cert38 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert30 cert6
        (@Z) (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert30 (@X) (@Y) (@x)
        (@y)) (@z));
      let cert39 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert30 (@Y)
        (@Z) (@y) (@z));
      let cert40 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert30 (@X)
        cert9 (@x) cert39);
      let cert42 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert30 cert8
        cert10 cert27 cert38);
      (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10 cert14
        cert16 cert27 cert26 cert19 cert38 cert40 cert42 cert40 (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) cert10)
        cert42) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert9 (@X) cert9
        cert14 cert16 cert22 cert25 (@x) cert39 (@x) cert39 (@Schanuel.Circuit.Wires.run_id (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X) (@x)) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z) (@Y) (@Z) cert14 cert16 cert23 cert24 (@y) (@z) (@y) (@z)
        (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Y) (@y))
        (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Z) (@z))))
        (@_root_.Eq.refl (@_root_.Equiv cert8 cert10) cert27) (@Schanuel.Circuit.Wires.run_assoc (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X) (@Y) (@Z) (@x) (@y) (@z))))
  · intro; rfl

lemma ok_defect_pack_tgt {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => (f p, 0)) x (y ⊠ z) = defect f x y := by
  have h : entropy (x ⊠ y ⊠ z) (fun p => p.2 - (f p.1, 0)) =
      entropy (x ⊠ y) (fun p => p.2 - f p.1) + entropy z id := by
    rw [← entropy_pack]
    apply lineup
    · exact (
        let cert7 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
        let cert8 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert7);
        let cert9 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
        let cert10 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z));
        let cert14 := (@Schanuel.StateSpace.S (@A));
        let cert16 := (@Schanuel.StateSpace.wires (@A));
        let cert20 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@Z));
        let cert21 := (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert8
          cert20);
        let cert24 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
        let cert25 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
        let cert26 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y)
          cert24 cert25);
        let cert27 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z));
        let cert28 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z) cert9
          (@Z) cert26 cert27);
        let cert29 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10
          cert21 cert28);
        let cert32 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16);
        let cert40 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 (@X)
          cert7 (@x) (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 (@Y) (@Z)
          (@y) (@z)));
        let cert41 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 (@X)
          (@Y) (@x) (@y));
        let cert42 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 cert9
          (@Z) cert41 (@z));
        let cert44 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 cert8
          cert10 cert29 cert40);
        (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10 cert14
          cert16 cert29 cert28 cert21 cert40 cert42 cert44 cert42 (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) cert10)
          cert44) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z) cert9 (@Z)
          cert14 cert16 cert26 cert27 cert41 (@z) cert41 (@z) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y) cert14 cert16 cert24 cert25 (@x) (@y) (@x) (@y)
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X) (@x))
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Y) (@y)))
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Z) (@z)))
          (@_root_.Eq.refl (@_root_.Equiv cert8 cert10) cert29) (@Schanuel.Circuit.Checks.ev_inv (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert10 cert8 cert14 cert16 cert20 cert42 cert40
          (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X) (@Y) (@Z)
          (@x) (@y) (@z)))))
    · intro p
      exact Prod.ext rfl (sub_zero _).symm
  rw [defect, h, entropy_id, length_pack, defect]
  ring

open Equiv
local infixr:70 " ≫ₑ " => Equiv.trans

lemma ok_entropy_key {A : StateSpace} {X Q K Y : Type} [AddCommGroup Y]
    (x : A X) (y : A Y) (e : X ≃ Q × K) (f : X → Y) (g : Y → Equiv.Perm Q) :
    entropy x (fun p => (e p).1) ≤
    entropy (x ⊠ y) (fun p => g (p.2 - f p.1) (e p.1).1) + defect f x y := by
  let q (a : X) := (e a).1
  let d := e.trans (Equiv.prodComm ..)
  let v (p : X × Y) := p.2 - f p.1
  let u p := g (v p) (q p.1)
  have h₁ :
      entropy (x ⊠ y) (fun p => q p.1) - A.length (x ⊠ y) ≤
        entropy (x ⊠ y) (fun p => (v p, q p.1)) +
        entropy (x ⊠ y) (fun p => d p.1) :=
    entropy_total_le (x ⊠ y)
      (shear f ≫ₑ prodComm .. ≫ₑ prodCongr (Equiv.refl _) d ≫ₑ (prodAssoc ..).symm)
  have h₂ :
      entropy (x ⊠ y) (fun p => (v p, u p)) ≤
      entropy (x ⊠ y) v + entropy (x ⊠ y) u :=
    entropy_pair_le (x ⊠ y)
      (shear f ≫ₑ prodComm .. ≫ₑ prodCongr (Equiv.refl _) e ≫ₑ (prodAssoc ..).symm ≫ₑ
        prodCongr (byKey g) (Equiv.refl _))
  have eq :
      entropy (x ⊠ y) (fun p => (v p, q p.1)) =
        entropy (x ⊠ y) (fun p => (v p, u p)) :=
    lineup_map (byKey g) (run_id _) (fun _ => rfl)
  rw [entropy_pack_left, entropy_pack_left, length_pack, eq, total_entropy] at h₁
  change entropy x q ≤ entropy (x ⊠ y) u + (entropy (x ⊠ y) v + A.length y)
  linarith

lemma ok_defect_triangle {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (g : Y → Z) (h : X → Z)
    (x : A X) (y : A Y) (z : A Z) :
    defect h x z ≤ defect f x y +
    defect (fun p => h p.1 + g (p.2 - f p.1)) (x ⊠ y) z := by
  have ht :
      entropy (x ⊠ z) (fun p => p.2 - h p.1) ≤
        entropy ((x ⊠ z) ⊠ y) (fun p => p.1.2 - h p.1.1 - g (p.2 - f p.1.1)) +
        defect (fun p => f p.1) (x ⊠ z) y :=
    ok_entropy_key (x ⊠ z) y (shear h ≫ₑ prodComm ..) (fun p => f p.1)
      (fun v => Equiv.subRight (g v))
  have hr : entropy ((x ⊠ z) ⊠ y) (fun p => p.1.2 - h p.1.1 - g (p.2 - f p.1.1)) =
      entropy ((x ⊠ y) ⊠ z) (fun p => p.2 - (h p.1.1 + g (p.1.2 - f p.1.1))) := by
    apply lineup
    · exact (
        let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z));
        let cert8 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 (@Y));
        let cert9 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
        let cert10 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z));
        let cert14 := (@Schanuel.StateSpace.S (@A));
        let cert16 := (@Schanuel.StateSpace.wires (@A));
        let cert18 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
        let cert19 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert18);
        let cert20 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@Y));
        let cert21 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert20);
        let cert23 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@Y));
        let cert26 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
        let cert28 := (@Schanuel.Circuit.GateSystem.swapG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@Y));
        let cert29 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert20 (@X)
          cert18 cert26 cert28);
        let cert30 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert21 cert19
          cert23 cert29);
        let cert32 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@Z));
        let cert33 := (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert19
          cert32);
        let cert34 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert19 cert10
          cert30 cert33);
        let cert35 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
        let cert36 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y)
          cert26 cert35);
        let cert37 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z));
        let cert38 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z) cert9
          (@Z) cert36 cert37);
        let cert39 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10
          cert34 cert38);
        let cert42 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16);
        let cert50 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 cert6
          (@Y) (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 (@X) (@Z) (@x)
          (@z)) (@y));
        let cert51 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 (@X)
          (@Y) (@x) (@y));
        let cert52 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 cert9
          (@Z) cert51 (@z));
        let cert54 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 cert8
          cert10 cert39 cert50);
        let cert60 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X)
          (@x));
        let cert70 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 (@Y)
          (@Z) (@y) (@z));
        let cert71 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 (@X)
          cert18 (@x) cert70);
        let cert72 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert42 (@Z)
          (@Y) (@z) (@y));
        (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10 cert14
          cert16 cert39 cert38 cert34 cert50 cert52 cert54 cert52 (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) cert10)
          cert54) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z) cert9 (@Z)
          cert14 cert16 cert36 cert37 cert51 (@z) cert51 (@z) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y) cert14 cert16 cert26 cert35 (@x) (@y) (@x) (@y) cert60
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Y) (@y)))
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Z) (@z)))
          (@_root_.Eq.refl (@_root_.Equiv cert8 cert10) cert39) (@Schanuel.Circuit.Checks.ev_seq (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert8 cert19 cert10 cert14 cert16 cert30 cert33 cert50 cert71 cert52
          (@Schanuel.Circuit.Checks.ev_seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert21 cert19 cert14
          cert16 cert23 cert29 cert50 (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14
          cert42 (@X) cert20 (@x) cert72) cert71 (@Schanuel.Circuit.Wires.run_assoc (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X) (@Z) (@Y) (@x) (@z) (@y))
          (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert20 (@X) cert18 cert14
          cert16 cert26 cert28 (@x) cert72 (@x) cert70 cert60 (@Schanuel.Circuit.Wires.run_swap (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Z) (@Y) (@z) (@y)))) (@Schanuel.Circuit.Checks.ev_inv
          (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert19 cert14 cert16 cert32 cert52 cert71
          (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X) (@Y) (@Z)
          (@x) (@y) (@z))))))
    · intro p
      exact (sub_sub p.1.2 _ _).symm
  rw [hr, ok_defect_pack_src] at ht
  unfold defect at ht ⊢
  linarith

lemma ok_defect_comp {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (g : Y →+ Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => g (f p)) x z ≤ defect f x y + defect g y z := by
  have h := ok_defect_triangle f g (fun p => g (f p)) x y z
  simpa [defect_pack_src_right] using h

lemma ok_defect_col {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (g : X → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => (f p,g p)) x (y ⊠ z) ≤ defect f x y + defect g x z := by
  have h :
      entropy (x ⊠ y ⊠ z) (fun p => p.2 - (f p.1,g p.1)) ≤
      entropy (x ⊠ y ⊠ z) (fun p => p.2.1 - f p.1) +
        entropy (x ⊠ y ⊠ z) (fun p => p.2.2 - g p.1) :=
    entropy_pair_le (x ⊠ y ⊠ z) (shear (fun p => (f p,g p)) ≫ₑ prodComm ..)
  have hl : entropy (x ⊠ y ⊠ z) (fun p => p.2.1 - f p.1) =
      entropy (x ⊠ y) (fun p => p.2 - f p.1) := by
    rw [← entropy_pack_left (x ⊠ y) z]
    apply lineup
    · exact (
        let cert7 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
        let cert8 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert7);
        let cert9 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
        let cert10 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z));
        let cert14 := (@Schanuel.StateSpace.S (@A));
        let cert16 := (@Schanuel.StateSpace.wires (@A));
        let cert20 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@Z));
        let cert21 := (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert8
          cert20);
        let cert24 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
        let cert25 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
        let cert26 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y)
          cert24 cert25);
        let cert27 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z));
        let cert28 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z) cert9
          (@Z) cert26 cert27);
        let cert29 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10
          cert21 cert28);
        let cert32 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16);
        let cert40 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 (@X)
          cert7 (@x) (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 (@Y) (@Z)
          (@y) (@z)));
        let cert41 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 (@X)
          (@Y) (@x) (@y));
        let cert42 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 cert9
          (@Z) cert41 (@z));
        let cert44 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 cert8
          cert10 cert29 cert40);
        (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10 cert14
          cert16 cert29 cert28 cert21 cert40 cert42 cert44 cert42 (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) cert10)
          cert44) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z) cert9 (@Z)
          cert14 cert16 cert26 cert27 cert41 (@z) cert41 (@z) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y) cert14 cert16 cert24 cert25 (@x) (@y) (@x) (@y)
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X) (@x))
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Y) (@y)))
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Z) (@z)))
          (@_root_.Eq.refl (@_root_.Equiv cert8 cert10) cert29) (@Schanuel.Circuit.Checks.ev_inv (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert10 cert8 cert14 cert16 cert20 cert42 cert40
          (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X) (@Y) (@Z)
          (@x) (@y) (@z)))))
    · intro; rfl
  have hr : entropy (x ⊠ y ⊠ z) (fun p => p.2.2 - g p.1) =
      entropy (x ⊠ z) (fun p => p.2 - g p.1) := by
    rw [← entropy_pack_left (x ⊠ z) y]
    apply lineup
    · exact (
        let cert7 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
        let cert8 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert7);
        let cert9 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z));
        let cert10 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Y));
        let cert14 := (@Schanuel.StateSpace.S (@A));
        let cert16 := (@Schanuel.StateSpace.wires (@A));
        let cert18 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@Y));
        let cert19 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert18);
        let cert22 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
        let cert24 := (@Schanuel.Circuit.GateSystem.swapG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
        let cert25 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert7 (@X)
          cert18 cert22 cert24);
        let cert28 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@Y));
        let cert29 := (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert19
          cert28);
        let cert30 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert19 cert10
          cert25 cert29);
        let cert31 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z));
        let cert32 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@X) (@Z)
          cert22 cert31);
        let cert33 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
        let cert34 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Y) cert9
          (@Y) cert32 cert33);
        let cert35 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10
          cert30 cert34);
        let cert38 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16);
        let cert45 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert38 (@Y)
          (@Z) (@y) (@z));
        let cert46 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert38 (@X)
          cert7 (@x) cert45);
        let cert47 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert38 (@X)
          (@Z) (@x) (@z));
        let cert48 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert38 cert9
          (@Y) cert47 (@y));
        let cert50 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert38 cert8
          cert10 cert35 cert46);
        let cert56 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X)
          (@x));
        let cert66 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert38 (@Z)
          (@Y) (@z) (@y));
        let cert67 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert38 (@X)
          cert18 (@x) cert66);
        (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10 cert14
          cert16 cert35 cert34 cert30 cert46 cert48 cert50 cert48 (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) cert10)
          cert50) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Y) cert9 (@Y)
          cert14 cert16 cert32 cert33 cert47 (@y) cert47 (@y) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@X) (@Z) cert14 cert16 cert22 cert31 (@x) (@z) (@x) (@z) cert56
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Z) (@z)))
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Y) (@y)))
          (@_root_.Eq.refl (@_root_.Equiv cert8 cert10) cert35) (@Schanuel.Circuit.Checks.ev_seq (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert8 cert19 cert10 cert14 cert16 cert25 cert29 cert46 cert67 cert48
          (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert7 (@X) cert18 cert14
          cert16 cert22 cert24 (@x) cert45 (@x) cert66 cert56 (@Schanuel.Circuit.Wires.run_swap (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Y) (@Z) (@y) (@z))) (@Schanuel.Circuit.Checks.ev_inv (Sort
          1) (@Schanuel.Circuit.instGateSystemType) cert10 cert19 cert14 cert16 cert28 cert48 cert67
          (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X) (@Z) (@Y)
          (@x) (@z) (@y))))))
    · intro; rfl
  rw [hl, hr] at h
  unfold defect
  rw [length_pack]
  linarith

lemma ok_defect_row {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (f : X → Z) (g : Y → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => f p.1 + g p.2) (x ⊠ y) z ≤ defect f x z + defect g y z := by
  let s := (x ⊠ y) ⊠ z
  let u (p : (X × Y) × Z) := p.2 - (f p.1.1 + g p.1.2)
  have h : entropy s u - A.length s ≤
      entropy s (fun p => (p.1.1, u p)) + entropy s (fun p => (p.1.2, u p)) :=
    entropy_total_le s (shear (fun p => f p.1 + g p.2))
  have hl : entropy s (fun p => (p.1.1, u p)) =
      entropy x id + entropy (y ⊠ z) (fun p => p.2 - g p.1) := by
    rw [← entropy_pack]
    symm
    unfold s
    apply lineup_map (shear f)
    · exact (
        let cert7 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
        let cert8 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert7);
        let cert9 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
        let cert10 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z));
        let cert14 := (@Schanuel.StateSpace.S (@A));
        let cert16 := (@Schanuel.StateSpace.wires (@A));
        let cert20 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@Z));
        let cert21 := (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert8
          cert20);
        let cert24 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
        let cert25 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
        let cert26 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y)
          cert24 cert25);
        let cert27 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z));
        let cert28 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z) cert9
          (@Z) cert26 cert27);
        let cert29 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10
          cert21 cert28);
        let cert32 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16);
        let cert40 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 (@X)
          cert7 (@x) (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 (@Y) (@Z)
          (@y) (@z)));
        let cert41 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 (@X)
          (@Y) (@x) (@y));
        let cert42 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 cert9
          (@Z) cert41 (@z));
        let cert44 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert32 cert8
          cert10 cert29 cert40);
        (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10 cert14
          cert16 cert29 cert28 cert21 cert40 cert42 cert44 cert42 (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) cert10)
          cert44) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z) cert9 (@Z)
          cert14 cert16 cert26 cert27 cert41 (@z) cert41 (@z) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y) cert14 cert16 cert24 cert25 (@x) (@y) (@x) (@y)
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X) (@x))
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Y) (@y)))
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Z) (@z)))
          (@_root_.Eq.refl (@_root_.Equiv cert8 cert10) cert29) (@Schanuel.Circuit.Checks.ev_inv (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert10 cert8 cert14 cert16 cert20 cert42 cert40
          (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X) (@Y) (@Z)
          (@x) (@y) (@z)))))
    · intro p
      simp [u, sub_sub, add_comm]
  have hr : entropy s (fun p => (p.1.2, u p)) =
      entropy y id + entropy (x ⊠ z) (fun p => p.2 - f p.1) := by
    rw [← entropy_pack]
    symm
    unfold s
    apply lineup_map (shear g)
    · exact (
        let cert7 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z));
        let cert8 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) cert7);
        let cert9 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
        let cert10 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z));
        let cert14 := (@Schanuel.StateSpace.S (@A));
        let cert16 := (@Schanuel.StateSpace.wires (@A));
        let cert18 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@X));
        let cert19 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert18 (@Z));
        let cert22 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@X) (@Z));
        let cert23 := (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert19 cert8
          cert22);
        let cert26 := (@Schanuel.Circuit.GateSystem.swapG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@X));
        let cert28 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z));
        let cert29 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert18 (@Z) cert9
          (@Z) cert26 cert28);
        let cert30 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert19 cert10
          cert23 cert29);
        let cert31 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
        let cert32 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
        let cert33 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y)
          cert31 cert32);
        let cert34 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z) cert9
          (@Z) cert33 cert28);
        let cert35 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10
          cert30 cert34);
        let cert38 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16);
        let cert46 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert38 (@Y)
          cert7 (@y) (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert38 (@X) (@Z)
          (@x) (@z)));
        let cert47 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert38 (@X)
          (@Y) (@x) (@y));
        let cert48 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert38 cert9
          (@Z) cert47 (@z));
        let cert50 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert38 cert8
          cert10 cert35 cert46);
        let cert59 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Z)
          (@z));
        let cert66 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert38 (@Y)
          (@X) (@y) (@x));
        let cert67 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert38 cert18
          (@Z) cert66 (@z));
        (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10 cert14
          cert16 cert35 cert34 cert30 cert46 cert48 cert50 cert48 (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) cert10)
          cert50) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z) cert9 (@Z)
          cert14 cert16 cert33 cert28 cert47 (@z) cert47 (@z) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y) cert14 cert16 cert31 cert32 (@x) (@y) (@x) (@y)
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X) (@x))
          (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Y) (@y))) cert59)
          (@_root_.Eq.refl (@_root_.Equiv cert8 cert10) cert35) (@Schanuel.Circuit.Checks.ev_seq (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert8 cert19 cert10 cert14 cert16 cert23 cert29 cert46 cert67 cert48
          (@Schanuel.Circuit.Checks.ev_inv (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert19 cert8 cert14 cert16
          cert22 cert67 cert46 (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14
          cert16 (@Y) (@X) (@Z) (@y) (@x) (@z))) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert18 (@Z) cert9 (@Z) cert14 cert16 cert26 cert28 cert66 (@z) cert47 (@z)
          (@Schanuel.Circuit.Wires.run_swap (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Y) (@X) (@y)
          (@x)) cert59))))
    · intro p
      simp [u, sub_sub]
  rw [hl, hr, entropy_id, entropy_id] at h
  unfold s u at h
  rw [length_pack, length_pack] at h
  unfold defect
  linarith

lemma ok_defect_add {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f g : X → Y) (x : A X) (y z : A Y) :
    defect (fun p => f p + g p) x y ≤ defect f x y + defect g x z + D y z := by
  have h := ok_defect_triangle g id (fun p => f p + g p) x z y
  simp only [id, add_assoc, add_sub_cancel] at h
  have k := ok_defect_row f id x z y
  simpa only [D, add_assoc, add_left_comm] using h.trans (add_le_add_right k _)

theorem proveDefectLaw : DefectLaw where
  defect_nonneg := @ok_defect_nonneg
  defect_zero := @ok_defect_zero
  defect_eq_zero := @ok_defect_eq_zero
  defect_shift := @ok_defect_shift
  D_sub := @ok_D_sub
  continuous_defect := @ok_continuous_defect
  defect_chord := @ok_defect_chord
  defect_wCenter := @ok_defect_wCenter
  defect_run := @ok_defect_run
  defect_run_target := @ok_defect_run_target
  defect_pack := @ok_defect_pack
  defect_pack_src := @ok_defect_pack_src
  defect_pack_tgt := @ok_defect_pack_tgt
  defect_row := @ok_defect_row
  defect_col := @ok_defect_col
  entropy_key := @ok_entropy_key
  defect_triangle := @ok_defect_triangle
  defect_comp := @ok_defect_comp
  defect_add := @ok_defect_add

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof
