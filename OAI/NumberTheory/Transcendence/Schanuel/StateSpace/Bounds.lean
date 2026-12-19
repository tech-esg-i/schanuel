module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Defect
public import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.LoopCost

-- MathDB adaptation. Explicit proofs below replace the upstream tactic calls.
/-!
# Control tests for lower and upper caps (§D4)
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

attribute [local instance] proveReading proveDefectLaw

section
variable {A : StateSpace} {X Y Z W : Type}

/-! ## Helpers: displacement and stability of gates -/

def toll (x : A X) (g : Perm X) : ℝ := dist (run g x) x

def Free (x : A X) (g : Perm X) : Prop := run g x = x

lemma run_trans (e : X ≃ Y) (d : Y ≃ Z) (x : A X) :
    run (e.trans d) x = run d (run e x) := run_seq e d x

lemma undo (e : X ≃ Y) (x : A X) :
    run e.symm (run e x) = x := run_inv e x

lemma undo' (e : X ≃ Y) (y : A Y) :
    run e (run e.symm y) = y := run_inv' e y

lemma free {x : A X} {g : Perm X} (h : run g x = x) : Free x g := h

lemma Free.eq {x : A X} {g : Perm X} (h : Free x g) : run g x = x := h

lemma free_toll (x : A X) (g : Perm X) : Free x g ↔ toll x g = 0 :=
  dist_eq_zero.symm

lemma free_of_le {x : A X} {g : Perm X} (h : toll x g ≤ 0) : Free x g :=
  (free_toll _ _).mpr (le_antisymm h dist_nonneg)

lemma toll_symm (x : A X) (g : Perm X) : toll x g.symm = toll x g := by
  unfold toll
  rw [← dist_run g (run _ _) x, undo', dist_comm]

lemma toll_trans (x : A X) (g h : Perm X) :
    toll x (g.trans h) ≤ toll x g + toll x h := by
  unfold toll
  rw [run_trans, ← dist_run h (run g _) x]
  exact dist_triangle ..

lemma run_target {x : A X} {y : A Y} {e : X ≃ Y} (he : run e x = y)
    (g : X ≃ Z) (h : Y ≃ Z) (k : ∀ p, g p = h (e p)) : run g x = run h y := by
  have : g = e.trans h := Equiv.ext k
  rw [this, run_trans, he]

lemma run_conjugate {x : A X} {y : A Y} {e : X ≃ Y} {g : X ≃ Z} {h : Y ≃ W}
    {d : Z ≃ W} (he : run e x = y) (k : ∀ p, d (g p) = h (e p)) :
    run d (run g x) = run h y := by
  rw [← run_trans]
  exact run_target he (g.trans d) h k

lemma toll_via {x : A X} {y : A Y} {g : Perm X} {h : Perm Y} {e : X ≃ Y}
    (he : run e x = y) (k : ∀ p, e (g p) = h (e p)) : toll x g = toll y h := by
  unfold toll
  rw [← dist_run e (run g _) x, run_conjugate he k, he]

lemma toll_pad (x : A X) (g : Perm X) (y : A Y) :
    toll (x ⊠ y) (prodCongr g (Equiv.refl Y)) = toll x g := by
  have : run (prodCongr g (Equiv.refl Y)) (x ⊠ y) = run g x ⊠ y := by
    refine (
        let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
        let cert8 := (@_root_.Prod (@X) (@Y));
        let cert12 := (@Schanuel.StateSpace.S (@A));
        let cert14 := (@Schanuel.StateSpace.wires (@A));
        let cert21 := (@_root_.Equiv.prodCongr (@X) (@X) (@Y) (@Y) (@g) (@_root_.Equiv.refl (@Y)));
        let cert24 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
        let cert29 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert14);
        let cert34 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert29 (@X)
          (@Y) (@x) (@y));
        let cert36 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert29 cert6
          cert8 cert21 cert34);
        let cert37 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert29 (@X) (@X)
          (@g) (@x));
        (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert6 cert8 cert12
          cert14 cert21 (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X)
          (@Y) (@g) cert24) (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6) cert34
          cert34 cert36 (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert12 cert29 (@X)
          (@Y) cert37 (@y)) (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) cert8) cert36) (@Schanuel.Circuit.Checks.ev_par
          (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y) cert12 cert14 (@g) cert24 (@x) (@y) cert37
          (@y) (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) (@X)) cert37) (@Schanuel.Circuit.Wires.run_id (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert12 cert14 (@Y) (@y))) ?_ (@Schanuel.Circuit.Wires.run_id (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert12 cert14 cert6 cert34)))
    exact Equiv.ext fun _ => rfl
  unfold toll
  rw [this, dist_pack_right]

lemma run_prod (e : X ≃ Z) (d : Y ≃ W) (x : A X) (y : A Y) :
    run (prodCongr e d) (x ⊠ y) = run e x ⊠ run d y := by
  refine (
      let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
      let cert10 := (@_root_.Prod (@Z) (@W));
      let cert14 := (@Schanuel.StateSpace.S (@A));
      let cert16 := (@Schanuel.StateSpace.wires (@A));
      let cert23 := (@_root_.Equiv.prodCongr (@X) (@Z) (@Y) (@W) (@e) (@d));
      let cert30 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16);
      let cert35 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert30 (@X)
        (@Y) (@x) (@y));
      let cert37 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert30 cert6
        cert10 cert23 cert35);
      let cert38 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert30 (@X) (@Z)
        (@e) (@x));
      let cert39 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert30 (@Y) (@W)
        (@d) (@y));
      (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert6 cert10 cert14
        cert16 cert23 (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@Z)
        (@W) (@e) (@d)) (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6) cert35
        cert35 cert37 (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert30 (@Z)
        (@W) cert38 cert39) (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) cert10) cert37)
        (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@Z) (@W) cert14
        cert16 (@e) (@d) (@x) (@y) cert38 cert39 (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) (@Z)) cert38)
        (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) (@W)) cert39)) ?_ (@Schanuel.Circuit.Wires.run_id (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert14 cert16 cert6 cert35)))
  exact Equiv.ext fun _ => rfl

namespace Free

variable {x : A X} {g : Perm X}

lemma inv (h : Free x g) : Free x g.symm := by
  rw [free_toll, toll_symm, ← free_toll]
  exact h

lemma trans (h : Free x g) {f : Perm X} (hf : Free x f) : Free x (g.trans f) := by
  rw [Free, run_trans, h.eq, hf.eq]

lemma via {y : A Y} {d : Perm Y} (hy : Free y d)
    {e : X ≃ Y} (he : run e x = y) (k : ∀ p, e (g p) = d (e p)) : Free x g := by
  rw [free_toll, toll_via he k, ← free_toll]
  exact hy

lemma same {f : Perm X} (hf : Free x f) (k : ∀ p, g p = f p) : Free x g := by
  rw [Equiv.ext k]
  exact hf

lemma pad (h : Free x g) (y : A Y) : Free (x ⊠ y) (prodCongr g (Equiv.refl Y)) := by
  rw [free_toll, toll_pad, ← free_toll]
  exact h

lemma unpad (y : A Y) (h : Free (x ⊠ y) (prodCongr g (Equiv.refl Y))) : Free x g := by
  rw [free_toll, toll_pad, ← free_toll] at h
  exact h

lemma pack (h : Free x g) {y : A Y} {d : Perm Y} (hy : Free y d) :
    Free (x ⊠ y) (prodCongr g d) :=
  (run_prod g d x y).trans (by rw [h.eq, hy.eq])

end Free

/-! ## The commutator trick -/

/-- The auxiliary label $Y$ (on state $y$) allows an echo:
if the original state $x$ can translate $Y$ by a function $f$ of its label,
and $Y$ controls an action $b$ preserving $f$, then we can apply the action
with parameter $f$. -/
lemma echo [AddCommGroup Y] {x : A X} (y : A Y) (f : X → Y) (b : Y → Perm X)
    (hf : Free (x ⊠ y) (shear f)) (hb : Free (y ⊠ x) (byKey b))
    (add : ∀ u v p, b (u+v) p = b u (b v p))
    (stable : ∀ u p, f (b u p) = f p)
    {g : Perm X} (k : ∀ p, g p = b (f p) p) :
    Free x g := by
  let d := prodComm X Y
  have h : Free (x ⊠ y) (d.trans ((byKey b).trans d.symm)) := by
    apply hb.via
    · exact (
        let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
        let cert7 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@X));
        let cert11 := (@Schanuel.StateSpace.S (@A));
        let cert13 := (@Schanuel.StateSpace.wires (@A));
        let cert16 := (@Schanuel.Circuit.GateSystem.swapG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
        let cert19 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
        let cert20 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
        let cert21 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@X) (@Y) (@X)
          cert19 cert20);
        let cert22 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert7 cert7
          cert16 cert21);
        let cert25 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert13);
        let cert30 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert25 (@X)
          (@Y) (@x) (@y));
        let cert31 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert25 (@Y)
          (@X) (@y) (@x));
        let cert33 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert25 cert6
          cert7 cert22 cert30);
        (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert7 cert7 cert11
          cert13 cert22 cert21 cert16 cert30 cert31 cert33 cert31 (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) cert7)
          cert33) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@X) (@Y) (@X)
          cert11 cert13 cert19 cert20 (@y) (@x) (@y) (@x) (@Schanuel.Circuit.Wires.run_id (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert11 cert13 (@Y) (@y)) (@Schanuel.Circuit.Wires.run_id (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert11 cert13 (@X) (@x))) (@_root_.Eq.refl (@_root_.Equiv cert6 cert7)
          cert22) (@Schanuel.Circuit.Wires.run_swap (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert13 (@X) (@Y)
          (@x) (@y))))
    · intro; rfl
  apply Free.unpad y
  apply (hf.inv.trans (h.trans (hf.trans h.inv))).same
  rintro ⟨p,q⟩
  simp [d, stable, k, add]

lemma relay [AddCommGroup Y] {x : A X} {y : A Y} (z : A Y) (f : X → Y)
    (send : Free (x ⊠ z) (shear f))
    (receive : Free (z ⊠ y) (shear id)) :
    Free (x ⊠ y) (shear f) := by
  apply echo z (fun p => f p.1) (fun u => prodCongr (Equiv.refl _) (Equiv.subRight u))
  · apply (send.pad y).via
    · exact (
        let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
        let cert7 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 (@Y));
        let cert11 := (@Schanuel.StateSpace.S (@A));
        let cert13 := (@Schanuel.StateSpace.wires (@A));
        let cert17 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
        let cert18 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
        let cert19 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y)
          cert17 cert18);
        let cert20 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 (@Y) cert6
          (@Y) cert19 cert18);
        let cert23 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Y));
        let cert24 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert23);
        let cert26 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@Y));
        let cert28 := (@Schanuel.Circuit.GateSystem.swapG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Y));
        let cert29 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert23 (@X)
          cert23 cert17 cert28);
        let cert30 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert24 cert24
          cert26 cert29);
        let cert31 := (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert24
          cert26);
        let cert32 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert24 cert7
          cert30 cert31);
        let cert33 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert7 cert7
          cert32 cert20);
        let cert34 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert7 cert7
          (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert7 cert20) cert33);
        let cert38 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert13);
        let cert43 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert38 (@X)
          (@Y) (@x) (@y));
        let cert45 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert38 cert6
          (@Y) cert43 (@z));
        let cert46 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert38 (@X)
          (@Y) (@x) (@z));
        let cert47 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert38 cert6
          (@Y) cert46 (@y));
        let cert50 := (@_root_.Prod (@X) (@Y));
        let cert51 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert50 (@Y));
        let cert52 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert38 cert50
          (@Y) cert43 (@z));
        let cert57 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert13 (@X)
          (@x));
        let cert58 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert13 (@Y)
          (@y));
        let cert60 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert13 (@Y)
          (@z));
        let cert69 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert38 (@Y)
          (@Y) (@z) (@y));
        let cert70 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert38 (@X)
          cert23 (@x) cert69);
        let cert71 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert38 (@Y)
          (@Y) (@y) (@z));
        (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert7 cert7 cert11
          cert13 (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert7 cert7 cert20
          cert34) cert20 cert32 cert45 cert47 (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType)
          cert11 cert38 cert51 cert7 cert34 cert52) cert47 (@Schanuel.Circuit.Checks.ev_compile (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert7 cert51 cert7 cert11 cert13 cert20 cert45 cert52 cert34
          (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 (@Y) cert50 (@Y) cert11
          cert13 cert19 cert18 cert43 (@z) cert43 (@z) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y) cert11 cert13 cert17 cert18 (@x) (@y) (@x) (@y) cert57
          cert58) cert60)) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 (@Y)
          cert6 (@Y) cert11 cert13 cert19 cert18 cert46 (@y) cert46 (@y) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y) cert11 cert13 cert17 cert18 (@x) (@z) (@x) (@z) cert57
          cert60) cert58) (@Schanuel.Circuit.self_seq_inv_cancel (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7
          cert7 cert7 (@Schanuel.Circuit.instCoherentType) cert20 cert33) (@Schanuel.Circuit.Checks.ev_seq (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert7 cert24 cert7 cert11 cert13 cert30 cert31 cert45 cert70 cert47
          (@Schanuel.Circuit.Checks.ev_seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert24 cert24 cert11
          cert13 cert26 cert29 cert45 (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11
          cert38 (@X) cert23 (@x) cert71) cert70 (@Schanuel.Circuit.Wires.run_assoc (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert11 cert13 (@X) (@Y) (@Y) (@x) (@y) (@z))
          (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert23 (@X) cert23 cert11
          cert13 cert17 cert28 (@x) cert71 (@x) cert69 cert57 (@Schanuel.Circuit.Wires.run_swap (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert11 cert13 (@Y) (@Y) (@y) (@z)))) (@Schanuel.Circuit.Checks.ev_inv
          (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert24 cert11 cert13 cert26 cert47 cert70
          (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert13 (@X) (@Y) (@Y)
          (@x) (@z) (@y))))))
    · intro; rfl
  · apply (receive.pad x).via
    · exact (
        let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
        let cert7 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) cert6);
        let cert8 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Y));
        let cert9 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 (@X));
        let cert13 := (@Schanuel.StateSpace.S (@A));
        let cert15 := (@Schanuel.StateSpace.wires (@A));
        let cert19 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
        let cert20 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
        let cert21 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y)
          cert20 cert19);
        let cert22 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) cert6 (@Y)
          cert6 cert19 cert21);
        let cert25 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@X));
        let cert26 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) cert25);
        let cert28 := (@Schanuel.Circuit.GateSystem.swapG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
        let cert29 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) cert6 (@Y)
          cert25 cert19 cert28);
        let cert31 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Y) (@X));
        let cert32 := (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 cert26
          cert31);
        let cert33 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert26 cert9
          cert29 cert32);
        let cert34 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Y) (@Y) (@Y)
          cert19 cert19);
        let cert35 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 (@X) cert8
          (@X) cert34 cert20);
        let cert36 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert9 cert9
          cert33 cert35);
        let cert37 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert7 cert9
          (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert7 cert22) cert36);
        let cert41 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13 cert15);
        let cert47 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13 cert41 (@X)
          (@Y) (@x) (@y));
        let cert48 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13 cert41 (@Y)
          cert6 (@z) cert47);
        let cert49 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13 cert41 (@Y)
          (@Y) (@z) (@y));
        let cert50 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13 cert41 cert8
          (@X) cert49 (@x));
        let cert53 := (@_root_.Prod (@X) (@Y));
        let cert54 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) cert53);
        let cert55 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13 cert41 (@Y)
          cert53 (@z) cert47);
        let cert60 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13 cert15 (@Y)
          (@z));
        let cert61 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13 cert15 (@X)
          (@x));
        let cert62 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13 cert15 (@Y)
          (@y));
        let cert72 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13 cert41 (@Y)
          (@X) (@y) (@x));
        let cert73 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13 cert41 (@Y)
          cert25 (@z) cert72);
        (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert9 cert9 cert13
          cert15 (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7 cert7 cert9 cert22
          cert37) cert35 cert33 cert48 cert50 (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType)
          cert13 cert41 cert54 cert9 cert37 cert55) cert50 (@Schanuel.Circuit.Checks.ev_compile (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert7 cert54 cert9 cert13 cert15 cert22 cert48 cert55 cert37
          (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) cert6 (@Y) cert53 cert13
          cert15 cert19 cert21 (@z) cert47 (@z) cert47 cert60 (@Schanuel.Circuit.Checks.ev_par (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y) cert13 cert15 cert20 cert19 (@x) (@y) (@x) (@y) cert61
          cert62))) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 (@X) cert8 (@X)
          cert13 cert15 cert34 cert20 cert49 (@x) cert49 (@x) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) (@Y) (@Y) (@Y) (@Y) cert13 cert15 cert19 cert19 (@z) (@y) (@z) (@y) cert60
          cert62) cert61) (@Schanuel.Circuit.self_seq_inv_cancel (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert7
          cert7 cert9 (@Schanuel.Circuit.instCoherentType) cert22 cert36) (@Schanuel.Circuit.Checks.ev_seq (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert7 cert26 cert9 cert13 cert15 cert29 cert32 cert48 cert73 cert50
          (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) cert6 (@Y) cert25 cert13
          cert15 cert19 cert28 (@z) cert47 (@z) cert72 cert60 (@Schanuel.Circuit.Wires.run_swap (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert13 cert15 (@X) (@Y) (@x) (@y))) (@Schanuel.Circuit.Checks.ev_inv (Sort
          1) (@Schanuel.Circuit.instGateSystemType) cert9 cert26 cert13 cert15 cert31 cert50 cert73
          (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13 cert15 (@Y) (@Y) (@X)
          (@z) (@y) (@x))))))
    · intro; rfl
  · simp [sub_sub, add_comm]
  · intros; rfl
  · intro; rfl

lemma from_lower [AddCommGroup Y] [Alphabet Y] {l : ℝ} {x : A X} (h : Lower l x)
    (f : X → Y) : Free (x ⊠ A.anchor Y l) (shear f) := h _

end

lemma ok_fix_shear {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) {l : ℝ} {x : A X} {y : A Y}
    (hx : Lower l x) (hy : Upper l y) :
    run (shear f) (x ⊠ y) = x ⊠ y := by
  have := A.alphabet y
  exact relay (A.anchor Y l) f (from_lower hx f) (hy id)

/-! ## One-gate tests -/

lemma ok_lower_anchor (A : StateSpace) {X : Type} [Alphabet X] (t : ℝ) :
    Lower t (A.anchor X t) := by
  intro Y _ f
  rw [← anchor_prod, run_anchor]

lemma ok_upper_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X] (t : ℝ) :
    Upper t (A.anchor X t) := by
  intro Y _ f
  rw [← anchor_prod, run_anchor]

lemma ok_upper_iff {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X] (u : ℝ) (x : A X) :
    Upper u x ↔ run (shear id) (A.anchor X u ⊠ x) = A.anchor X u ⊠ x := by
  refine ⟨fun h => h id, ?_⟩
  intro h Y _ f
  exact relay _ f (ok_upper_anchor A u f) h

/-- Cost to control permutations of fresh anchors.
The lookup lemma (`DigitPhase.LoopCost.read_bill`) is a reusable circuit construction
we apply to this cost. -/
def costs {A : StateSpace} {X : Type} (x : A X) (l : ℝ) : DigitPhase.LoopCost X where
  bill {Y} _ f := toll (x ⊠ A.anchor Y l) (byKey f)
  free {Y} _ g := by
    apply le_of_eq
    rw [← free_toll]
    have h : Free (A.anchor Y l) g := A.run_anchor g l
    apply (h.pad x).via
    · rename_i arg6; exact (
        let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
        let cert7 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@X));
        let cert11 := (@Schanuel.StateSpace.S (@A));
        let cert13 := (@Schanuel.StateSpace.wires (@A));
        let cert16 := (@Schanuel.Circuit.GateSystem.swapG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
        let cert19 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
        let cert20 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
        let cert21 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@X) (@Y) (@X)
          cert19 cert20);
        let cert22 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert7 cert7
          cert16 cert21);
        let cert25 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert13);
        let cert34 := (@Schanuel.StateSpace.anchor (@A) (@Y) (@arg6) (@l));
        let cert35 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert25 (@X)
          (@Y) (@x) cert34);
        let cert36 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert25 (@Y)
          (@X) cert34 (@x));
        let cert38 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert25 cert6
          cert7 cert22 cert35);
        (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert7 cert7 cert11
          cert13 cert22 cert21 cert16 cert35 cert36 cert38 cert36 (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) cert7)
          cert38) (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@X) (@Y) (@X)
          cert11 cert13 cert19 cert20 cert34 (@x) cert34 (@x) (@Schanuel.Circuit.Wires.run_id (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert11 cert13 (@Y) cert34) (@Schanuel.Circuit.Wires.run_id (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert11 cert13 (@X) (@x))) (@_root_.Eq.refl (@_root_.Equiv cert6 cert7)
          cert22) (@Schanuel.Circuit.Wires.run_swap (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert13 (@X) (@Y)
          (@x) cert34)))
    · intro; rfl
  mul_le f g := by
    rw [show byKey (f*g) = (byKey g).trans (byKey f) from Equiv.ext fun _ => rfl, add_comm]
    apply toll_trans
  inv_le f := by
    rw [show byKey f⁻¹ = (byKey f).symm from Equiv.ext fun _ => rfl, toll_symm]
  pad {Y Z V} _ _ _ f g e h := by
    rw [← A.run_anchor e.symm l, A.anchor_prod, ← toll_pad (x ⊠ A.anchor Y l) _ (A.anchor Z l)]
    apply toll_via
    · rename_i arg8 arg9 _; exact (
        let cert7 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
        let cert8 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert7);
        let cert9 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
        let cert10 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z));
        let cert14 := (@Schanuel.StateSpace.S (@A));
        let cert16 := (@Schanuel.StateSpace.wires (@A));
        let cert19 := (@_root_.Prod (@Y) (@Z));
        let cert20 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert19);
        let cert22 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@V));
        let cert25 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
        let cert30 := (@_root_.Equiv.symm (@V) cert19 (@e));
        let cert31 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert19 (@X)
          (@V) cert25 cert30);
        let cert35 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@Z));
        let cert36 := (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert8
          cert35);
        let cert37 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
        let cert38 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y)
          cert25 cert37);
        let cert39 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z));
        let cert40 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert9 (@Z) cert9
          (@Z) cert38 cert39);
        let cert41 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10
          cert36 cert40);
        let cert42 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert22 cert20
          cert10 (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert20 cert22 cert31)
          cert41);
        let cert46 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16);
        let cert55 := (@Schanuel.StateSpace.anchor (@A) (@Y) (@arg8) (@l));
        let cert58 := (@Schanuel.StateSpace.anchor (@A) (@Z) (@arg9) (@l));
        let cert59 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert46 (@Y)
          (@Z) cert55 cert58);
        let cert60 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert46 (@X)
          cert7 (@x) cert59);
        let cert61 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert46 (@X)
          (@Y) (@x) cert55);
        let cert62 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert46 cert9
          (@Z) cert61 cert58);
        let cert64 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert46 cert19
          (@V) cert30 cert59);
        let cert65 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert46 (@X)
          (@V) (@x) cert64);
        let cert70 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@X)
          (@x));
        (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert10 cert10 cert14
          cert16 (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert20 cert22 cert10
          cert31 cert42) cert40 cert36 cert60 cert62 (@Schanuel.Circuit.Wiring.run (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert14 cert46 cert22 cert10 cert42 cert65) cert62
          (@Schanuel.Circuit.Checks.ev_compile (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert8 cert22 cert10 cert14
          cert16 cert31 cert60 cert65 cert42 (@Schanuel.Circuit.Checks.ev_par (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) (@X) cert7 (@X) (@V) cert14 cert16 cert25 cert30 (@x) cert59 (@x) cert64
          cert70 (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) (@V)) cert64))) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert9 (@Z) cert9 (@Z) cert14 cert16 cert38 cert39 cert61 cert58 cert61
          cert58 (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) (@X) (@Y)
          cert14 cert16 cert25 cert37 (@x) cert55 (@x) cert55 cert70 (@Schanuel.Circuit.Wires.run_id (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Y) cert55)) (@Schanuel.Circuit.Wires.run_id (Sort 1)
          (@Schanuel.Circuit.instGateSystemType) cert14 cert16 (@Z) cert58)) (@Schanuel.Circuit.self_seq_inv_cancel (Sort
          1) (@Schanuel.Circuit.instGateSystemType) cert20 cert22 cert10 (@Schanuel.Circuit.instCoherentType) cert31
          cert41) (@Schanuel.Circuit.Checks.ev_inv (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert8 cert14
          cert16 cert35 cert62 cert60 (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType)
          cert14 cert16 (@X) (@Y) (@Z) (@x) cert55 cert58))))
    · intro p
      simp [h]

lemma ok_lower_iff {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X] (l : ℝ) (x : A X) :
    Lower l x ↔ run (shear id) (x ⊠ A.anchor X l) = x ⊠ A.anchor X l := by
  refine ⟨fun h => from_lower h id, ?_⟩
  intro h Y _ f
  have ht := (costs x l).read_bill f id
  have ha : Free (x ⊠ A.anchor X l) (byKey fun p => Equiv.addRight p) := by
    apply (free h).inv.same
    intro
    rfl
  apply free_of_le
  refine ht.trans ?_
  unfold costs
  rw [free_toll] at ha
  simp [ha]

open scoped Alphabet in
@[implicit_reducible] def groupFor (X : Type) [Alphabet X] : AddCommGroup X := by
  letI := Fintype.ofFinite X
  exact (Fintype.equivFin X).addCommGroup

/-! ## Tensor products -/

section
variable {A : StateSpace} {X Y Z W : Type}

lemma shuffle (x : A X) (y : A Y) (z : A Z) (w : A W) :
    run (prodProdProdComm ..) ((x ⊠ y) ⊠ z ⊠ w) = (x ⊠ z) ⊠ y ⊠ w := by
  refine (
      let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y));
      let cert9 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@W));
      let cert10 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert9);
      let cert11 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z));
      let cert12 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@W));
      let cert13 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11 cert12);
      let cert17 := (@_root_.Prod (@_root_.Prod (@X) (@Z)) (@_root_.Prod (@Y) (@W)));
      let cert21 := (@Schanuel.StateSpace.S (@A));
      let cert23 := (@Schanuel.StateSpace.wires (@A));
      let cert25 := (@_root_.Equiv.prodProdProdComm (@X) (@Y) (@Z) (@W));
      let cert28 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
      let cert29 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z));
      let cert30 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@X) (@Z)
        cert28 cert29);
      let cert31 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y));
      let cert32 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@W));
      let cert33 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@W) (@Y) (@W)
        cert31 cert32);
      let cert36 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) cert12);
      let cert37 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert36);
      let cert38 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) cert9);
      let cert39 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert38);
      let cert41 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Y) cert9);
      let cert42 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
      let cert43 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert42 (@W));
      let cert45 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z) (@W));
      let cert46 := (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert43 cert38
        cert45);
      let cert47 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@Y));
      let cert48 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert47 (@W));
      let cert50 := (@Schanuel.Circuit.GateSystem.swapG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
      let cert51 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert42 (@W) cert47
        (@W) cert50 cert32);
      let cert52 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@Y) (@W));
      let cert53 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert43 cert48
        cert36 cert51 cert52);
      let cert54 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert38 cert43
        cert36 cert46 cert53);
      let cert55 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) cert38 (@X)
        cert36 cert28 cert54);
      let cert56 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert39
        cert37 cert41 cert55);
      let cert57 := (@Schanuel.Circuit.GateSystem.assocG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z)
        cert12);
      let cert58 := (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13 cert37
        cert57);
      let cert62 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert23);
      let cert72 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert62 (@Z)
        (@W) (@z) (@w));
      let cert73 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert62 cert6
        cert9 (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert62 (@X) (@Y) (@x)
        (@y)) cert72);
      let cert74 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert62 (@X)
        (@Z) (@x) (@z));
      let cert75 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert62 (@Y)
        (@W) (@y) (@w));
      let cert76 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert62 cert11
        cert12 cert74 cert75);
      let cert78 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert62 cert10
        cert17 cert25 cert73);
      let cert84 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert23 (@X)
        (@x));
      let cert88 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert23 (@W)
        (@w));
      let cert93 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert62 (@Z)
        cert12 (@z) cert75);
      let cert94 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert62 (@X)
        cert36 (@x) cert93);
      let cert95 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert62 (@Y)
        cert9 (@y) cert72);
      let cert99 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert62 (@Y)
        (@Z) (@y) (@z));
      let cert100 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert62 cert42
        (@W) cert99 (@w));
      let cert104 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert62 (@Z)
        (@Y) (@z) (@y));
      (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert13 cert17
        cert21 cert23 cert25 (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert11
        cert12 cert11 cert12 cert30 cert33) (@Schanuel.Circuit.GateSystem.seq (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert10 cert37 cert13 cert56 cert58) cert73 cert76 cert78 cert76
        (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) cert17) cert78) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert11 cert12 cert11 cert12 cert21 cert23 cert30 cert33 cert74 cert75
        cert74 cert75 (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@X)
        (@Z) cert21 cert23 cert28 cert29 (@x) (@z) (@x) (@z) cert84 (@Schanuel.Circuit.Wires.run_id (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert21 cert23 (@Z) (@z))) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) (@Y) (@W) (@Y) (@W) cert21 cert23 cert31 cert32 (@y) (@w) (@y) (@w)
        (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert23 (@Y) (@y)) cert88))
        ?_ (@Schanuel.Circuit.Checks.ev_seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert37 cert13 cert21
        cert23 cert56 cert58 cert73 cert94 cert76 (@Schanuel.Circuit.Checks.ev_seq (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert10 cert39 cert37 cert21 cert23 cert41 cert55 cert73
        (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert62 (@X) cert38 (@x)
        cert95) cert94 (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert23
        (@X) (@Y) cert9 (@x) (@y) cert72) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) (@X) cert38 (@X) cert36 cert21 cert23 cert28 cert54 (@x) cert95 (@x)
        cert93 cert84 (@Schanuel.Circuit.Checks.ev_seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert38 cert43
        cert36 cert21 cert23 cert46 cert53 cert95 cert100 cert93 (@Schanuel.Circuit.Checks.ev_inv (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert43 cert38 cert21 cert23 cert45 cert100 cert95
        (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert23 (@Y) (@Z) (@W)
        (@y) (@z) (@w))) (@Schanuel.Circuit.Checks.ev_seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert43 cert48
        cert36 cert21 cert23 cert51 cert52 cert100 (@Schanuel.Circuit.Wiring.pack (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert21 cert62 cert47 (@W) cert104 (@w)) cert93
        (@Schanuel.Circuit.Checks.ev_par (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert42 (@W) cert47 (@W) cert21
        cert23 cert50 cert32 cert99 (@w) cert104 (@w) (@Schanuel.Circuit.Wires.run_swap (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert21 cert23 (@Y) (@Z) (@y) (@z)) cert88)
        (@Schanuel.Circuit.Wires.run_assoc (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert21 cert23 (@Z) (@Y) (@W)
        (@z) (@y) (@w)))))) (@Schanuel.Circuit.Checks.ev_inv (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert13
        cert37 cert21 cert23 cert57 cert76 cert94 (@Schanuel.Circuit.Wires.run_assoc (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert21 cert23 (@X) (@Z) cert12 (@x) (@z) cert75)))))
  exact Equiv.ext fun _ => rfl

lemma pack_eq (x x' : A X) (y y' : A Y) :
    x ⊠ y = x' ⊠ y' ↔ x = x' ∧ y = y' := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, sq_pack,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp

variable [AddCommGroup X] [AddCommGroup Y]

lemma shear_id_pack (x x' : A X) (y y' : A Y) :
    run (shear id) ((x ⊠ y) ⊠ x' ⊠ y') = (x ⊠ y) ⊠ x' ⊠ y' ↔
    run (shear id) (x ⊠ x') = x ⊠ x' ∧ run (shear id) (y ⊠ y') = y ⊠ y' := by
  let d := prodCongr (shear (@id X)) (shear (@id Y))
  rw [← (run_injective (prodProdProdComm ..)).eq_iff,
    run_conjugate (h := d) (shuffle x y x' y') ?_,
    shuffle, run_prod, pack_eq]
  intro; rfl

end

lemma ok_lower_pack {A : StateSpace} {X Y : Type} (l : ℝ) (x : A X) (y : A Y) :
    Lower l (x ⊠ y) ↔ Lower l x ∧ Lower l y := by
  have := A.alphabet x
  have := A.alphabet y
  let := groupFor X
  let := groupFor Y
  rw [ok_lower_iff, ok_lower_iff, ok_lower_iff, anchor_prod, shear_id_pack]

lemma ok_upper_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (t : ℝ) (x : A X) (y : A Y) :
    Upper t (x ⊠ y) ↔ Upper t x ∧ Upper t y := by
  have := A.alphabet x
  have := A.alphabet y
  rw [ok_upper_iff, ok_upper_iff, ok_upper_iff, anchor_prod, shear_id_pack]

lemma caps_iff {A : StateSpace} {X : Type} [AddCommGroup X] (x : A X) (l u : ℝ) :
    Caps l u x ↔ l ≤ u ∧ Lower l x ∧ Upper u x :=
  ⟨fun h => ⟨h.ordered, h.lower, h.upper⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

lemma ok_caps_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (l u : ℝ) (x : A X) (y : A Y) :
    Caps l u (x ⊠ y) ↔ Caps l u x ∧ Caps l u y := by
  rw [caps_iff, caps_iff, caps_iff, ok_lower_pack, ok_upper_pack]
  tauto

lemma ok_Lower_pack {A : StateSpace} {X Y : Type}
    {t : ℝ} {x : A X} {y : A Y} (hx : Lower t x) (hy : Lower t y) :
    Lower t (x ⊠ y) :=
  (ok_lower_pack ..).mpr ⟨hx,hy⟩

lemma ok_Upper_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {t : ℝ} {x : A X} {y : A Y} (hx : Upper t x) (hy : Upper t y) :
    Upper t (x ⊠ y) :=
  (ok_upper_pack ..).mpr ⟨hx,hy⟩

lemma ok_Caps_pack {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {l u : ℝ} {x : A X} {y : A Y} (hx : Caps l u x) (hy : Caps l u y) :
    Caps l u (x ⊠ y) :=
  (ok_caps_pack ..).mpr ⟨hx,hy⟩

/-! ## Waves: asymptotic flow towards readings -/

section

variable {A : StateSpace} {X Y Z W : Type}

def wave (f : X → Y) (s : ℝ≥0) (x : A X) : A X :=
  letI := A.alphabet x
  (A.readRay f).flow s x

lemma wave_eq [Alphabet X] (f : X → Y) (s : ℝ≥0) (x : A X) :
    wave f s x = (A.readRay f).flow s x := rfl

lemma wave_contract (f : X → Y) (s : ℝ≥0) (x y : A X) :
    dist (wave f s x) (wave f s y) ≤ dist x y :=
  letI := A.alphabet x
  (A.readRay f).dist_flow_le s x y

lemma wave_prod (f : X → Y) (g : Z → W) (s : ℝ≥0) (x : A X) (z : A Z) :
    wave (Prod.map f g) s (x ⊠ z) = wave f s x ⊠ wave g s z := by
  have := A.alphabet x
  have := A.alphabet z
  rw [wave_eq, ray_prod, Ray.flow_pack]
  rfl

lemma wave_left (f : X → Y) (s : ℝ≥0) (x : A X) (z : A Z) :
    wave (fun p => f p.1) s (x ⊠ z) = wave f s x ⊠ z := by
  have := A.alphabet x
  have := A.alphabet z
  rw [wave_eq, ray_left, Ray.flow_pack, flow_const]
  rfl

lemma wave_id (s : ℝ≥0) (x : A X) :
    wave id s x = A.shift x s :=
  letI := A.alphabet x
  flow_id A s x

lemma wave_fst (s : ℝ≥0) (x : A X) (y : A Y) :
    wave Prod.fst s (x ⊠ y) = A.shift x s ⊠ y :=
  letI := A.alphabet x
  letI := A.alphabet y
  flow_fst A s x y

lemma wave_right (f : X → Y) (s : ℝ≥0) (x : A X) (z : A Z) :
    wave (fun p => f p.2) s (z ⊠ x) = z ⊠ wave f s x := by
  have := A.alphabet x
  have := A.alphabet z
  rw [wave_eq, ray_right, Ray.flow_pack, flow_const]
  rfl

lemma run_wave (s : ℝ≥0) (x : A X) {f : X → Z} {g : Y → W}
    {e : X ≃ Y} (d : Z ≃ W) (k : ∀ p, g (e p) = d (f p)) :
    run e (wave f s x) = wave g s (run e x) := by
  have := A.alphabet x
  have := A.alphabet (run e x)
  have h : A.readRay (fun p => g (e p)) = A.readRay f := by
    apply ray_congr
    · intro p q h
      dsimp only at h
      rw [k, k] at h
      exact d.injective h
    · intro p q h
      dsimp only
      rw [k, k, h]
  rw [wave_eq, wave_eq, ray_run A e g, h, Ray.flow_map]

lemma Free.wave {x : A X} {e : Perm X} (h : Free x e) (f : X → Y) (s : ℝ≥0)
    (d : Perm Y) (k : ∀ p, f (e p) = d (f p)) :
    Free (wave f s x) e := by
  rw [Free, run_wave _ _ d k, h.eq]

lemma toll_wave (x : A X) (e : Perm X) (f : X → Y) (s : ℝ≥0) (d : Perm Y)
    (k : ∀ p, f (e p) = d (f p)) :
    toll (wave f s x) e ≤ toll x e := by
  rw [toll, run_wave _ _ d k]
  apply wave_contract

lemma free_shift (x : A X) (e : Perm X) (s : ℝ) :
    Free (A.shift x s) e ↔ Free x e := by
  rw [free_toll, toll, run_shift, dist_shift_shift, dist_eq_zero]
  rfl

end

/-! ## Cap transport -/

lemma ok_lower_read (A : StateSpace) {X Y : Type} [Alphabet X] (f : X → Y) {t : ℝ} (ht : 0 ≤ t) :
    Lower 0 (A.read f t) := by
  intro Z _ g
  let s : ℝ≥0 := ⟨t,ht⟩
  have : wave f s (A.anchor X 0) = A.read f t := by
    simpa [wave_eq] using! (A.readRay f).flow_ray 0 s
  rw [← this, ← wave_left]
  apply (free (ok_lower_anchor A 0 g)).wave _ _ (Equiv.refl Y)
  intro; rfl

lemma ok_Lower_shift {A : StateSpace} {X : Type} {t : ℝ} {x : A X} (hx : Lower t x) (s : ℝ) :
    Lower (t+s) (A.shift x s) := by
  intro Y _ f
  rw [← shift_anchor, ← shift_pack]
  exact (free_shift ..).mpr (hx f)

lemma ok_Upper_shift {A : StateSpace} {X : Type} [AddCommGroup X] {t : ℝ} {x : A X} (hx : Upper t x) (s : ℝ) :
    Upper (t+s) (A.shift x s) := by
  intro Y _ f
  rw [← shift_anchor, ← shift_pack]
  exact (free_shift ..).mpr (hx f)

lemma ok_Caps_shift {A : StateSpace} {X : Type} [AddCommGroup X]
    {l u : ℝ} {x : A X} (hx : Caps l u x) (s : ℝ) :
    Caps (l+s) (u+s) (A.shift x s) :=
  ⟨by linarith [hx.ordered], ok_Lower_shift hx.lower s, ok_Upper_shift hx.upper s⟩

lemma ok_Lower_mono {A : StateSpace} {X : Type} {l k : ℝ} {x : A X} (h : Lower l x) (hk : k ≤ l) :
    Lower k x := by
  intro Y _ f
  let s : ℝ≥0 := ⟨l-k, sub_nonneg.mpr hk⟩
  apply (free_shift _ _ s).mp
  rw [shift_pack, shift_anchor, show k + (s : ℝ) = l by change k + (l-k) = _; ring,
    ← wave_fst]
  exact (free (h f)).wave _ _ (Equiv.refl X) (fun _ => rfl)

lemma ok_Upper_mono {A : StateSpace} {X : Type} [AddCommGroup X]
    {u k : ℝ} {x : A X} (h : Upper u x) (hk : u ≤ k) :
    Upper k x := by
  intro Y _ f
  let s : ℝ≥0 := ⟨k-u, sub_nonneg.mpr hk⟩
  have he : k = u + (s : ℝ) := by change k = u + (k-u); ring
  rw [he, ← shift_anchor, ← wave_fst]
  exact (free (h f)).wave _ _ (Equiv.refl Y) (fun _ => rfl)

lemma ok_Caps_mono {A : StateSpace} {X : Type} [AddCommGroup X]
    {l u l' u' : ℝ} {x : A X} (h : Caps l u x) (hl : l' ≤ l) (hu : u ≤ u') :
    Caps l' u' x :=
  ⟨hl.trans (h.ordered.trans hu), ok_Lower_mono h.lower hl, ok_Upper_mono h.upper hu⟩

lemma ok_caps_anchor (A : StateSpace) {X : Type} [AddCommGroup X] [Alphabet X]
    {l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    Caps l u (A.anchor X t) :=
  ⟨hl.trans hu, ok_Lower_mono (ok_lower_anchor A t) hl, ok_Upper_mono (ok_upper_anchor A t) hu⟩

lemma ok_Lower_run {A : StateSpace} {X Y : Type} {t : ℝ} {x : A X} (hx : Lower t x) (e : X ≃ Y) :
    Lower t (run e x) := by
  intro Z _ f
  apply (free (hx (fun p => f (e p)))).via
  · exact (
      let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z));
      let cert10 := (@Schanuel.StateSpace.S (@A));
      let cert12 := (@Schanuel.StateSpace.wires (@A));
      let cert15 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Y) (@Z));
      let cert21 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z));
      let cert22 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@Y) (@Z)
        (@e) cert21);
      let cert25 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6);
      let cert26 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
      let cert27 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@X) (@Z)
        cert26 cert21);
      let cert28 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert6 cert6
        cert25 cert27);
      let cert29 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert15 cert6 cert6
        (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert15 cert22) cert28);
      let cert33 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert12);
      let cert42 := (@Schanuel.StateSpace.anchor (@A) (@Z) (inferInstanceAs (@Schanuel.Alphabet (@Z))) (@t));
      let cert43 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert33 (@X)
        (@Z) (@x) cert42);
      let cert45 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert33 (@X) (@Y)
        (@e) (@x));
      let cert46 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert33 (@Y)
        (@Z) cert45 cert42);
      let cert54 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert12 (@Z)
        cert42);
      (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert6 cert6 cert10
        cert12 (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert15 cert6
        cert22 cert29) cert27 cert25 cert43 cert43 (@Schanuel.Circuit.Wiring.run (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert10 cert33 cert15 cert6 cert29 cert46) cert43
        (@Schanuel.Circuit.Checks.ev_compile (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert15 cert6 cert10
        cert12 cert22 cert43 cert46 cert29 (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@Y) (@Z) cert10 cert12 (@e) cert21 (@x) cert42 cert45 cert42
        (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) (@Y)) cert45) cert54)) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) (@X) (@Z) (@X) (@Z) cert10 cert12 cert26 cert21 (@x) cert42 (@x) cert42
        (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert12 (@X) (@x)) cert54)
        (@Schanuel.Circuit.self_seq_inv_cancel (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert15 cert6
        (@Schanuel.Circuit.instCoherentType) cert22 cert28) (@Schanuel.Circuit.Wires.run_id (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert10 cert12 cert6 cert43)))
  · intro
    simp

lemma ok_Upper_run {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {t : ℝ} {x : A X} (hx : Upper t x) (e : X ≃+ Y) :
    Upper t (run e.toEquiv x) := by
  intro Z _ f
  apply (free (hx (fun p => e.symm (f p)))).via
  · exact (
      let cert6 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@X));
      let cert10 := (@Schanuel.StateSpace.S (@A));
      let cert12 := (@Schanuel.StateSpace.wires (@A));
      let cert15 := (@Schanuel.Circuit.GateSystem.pair (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@Y));
      let cert18 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z));
      let cert40 := (@_root_.AddEquiv.toEquiv (@X) (@Y) (@_root_.AddCommMagma.toAdd (@X)
        (@_root_.AddCommSemigroup.toAddCommMagma (@X) (@_root_.AddCommMonoid.toAddCommSemigroup (@X)
        (@_root_.AddCommGroup.toAddCommMonoid (@X) (inferInstanceAs (@_root_.AddCommGroup (@X)))))))
        (@_root_.AddCommMagma.toAdd (@Y) (@_root_.AddCommSemigroup.toAddCommMagma (@Y)
        (@_root_.AddCommMonoid.toAddCommSemigroup (@Y) (@_root_.AddCommGroup.toAddCommMonoid (@Y) (inferInstanceAs
        (@_root_.AddCommGroup (@Y))))))) (@e));
      let cert41 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@X) (@Z) (@Y)
        cert18 cert40);
      let cert44 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6);
      let cert45 := (@Schanuel.Circuit.GateSystem.idG (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@X));
      let cert46 := (@Schanuel.Circuit.GateSystem.par (Sort 1) (@Schanuel.Circuit.instGateSystemType) (@Z) (@X) (@Z) (@X)
        cert18 cert45);
      let cert47 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert6 cert6
        cert44 cert46);
      let cert48 := (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert15 cert6 cert6
        (@Schanuel.Circuit.GateSystem.invG (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert15 cert41) cert47);
      let cert52 := (@Schanuel.Circuit.Wires.toWiring (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert12);
      let cert59 := (@Schanuel.StateSpace.anchor (@A) (@Z) (inferInstanceAs (@Schanuel.Alphabet (@Z))) (@t));
      let cert62 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert52 (@Z)
        (@X) cert59 (@x));
      let cert64 := (@Schanuel.Circuit.Wiring.run (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert52 (@X) (@Y)
        cert40 (@x));
      let cert65 := (@Schanuel.Circuit.Wiring.pack (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert52 (@Z)
        (@Y) cert59 cert64);
      let cert70 := (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert12 (@Z)
        cert59);
      (@Schanuel.Circuit.Checks.finished_state (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert6 cert6 cert10
        cert12 (@Schanuel.Circuit.GateSystem.seq (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert15 cert6
        cert41 cert48) cert46 cert44 cert62 cert62 (@Schanuel.Circuit.Wiring.run (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert10 cert52 cert15 cert6 cert48 cert65) cert62
        (@Schanuel.Circuit.Checks.ev_compile (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert15 cert6 cert10
        cert12 cert41 cert62 cert65 cert48 (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) (@Z) (@X) (@Z) (@Y) cert10 cert12 cert18 cert40 cert59 (@x) cert59 cert64
        cert70 (@_root_.Eq.refl (@Schanuel.StateSpace.S (@A) (@Y)) cert64))) (@Schanuel.Circuit.Checks.ev_par (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) (@Z) (@X) (@Z) (@X) cert10 cert12 cert18 cert45 cert59 (@x) cert59 (@x)
        cert70 (@Schanuel.Circuit.Wires.run_id (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert10 cert12 (@X) (@x)))
        (@Schanuel.Circuit.self_seq_inv_cancel (Sort 1) (@Schanuel.Circuit.instGateSystemType) cert6 cert15 cert6
        (@Schanuel.Circuit.instCoherentType) cert41 cert47) (@Schanuel.Circuit.Wires.run_id (Sort 1)
        (@Schanuel.Circuit.instGateSystemType) cert10 cert12 cert6 cert62)))
  · intro
    simp

lemma ok_Caps_run {A : StateSpace} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {l u : ℝ} {x : A X} (hx : Caps l u x) (e : X ≃+ Y) :
    Caps l u (run e.toEquiv x) :=
  ⟨hx.ordered, ok_Lower_run hx.lower e.toEquiv, ok_Upper_run hx.upper e⟩

/-! ## Closure -/

lemma ok_isClosed_lower {A : StateSpace} {X : Type} (t : ℝ) :
    IsClosed {x : A X | Lower t x} := by
  unfold Lower
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun Y => isClosed_iInter fun _ => isClosed_iInter fun f => ?_
  have c : Continuous (fun x : A X => x ⊠ A.anchor Y t) :=
    (isometry_pack_right _).continuous
  exact isClosed_eq ((continuous_run _).comp c) c

lemma ok_isClosed_upper {A : StateSpace} {X : Type} [AddCommGroup X] (t : ℝ) :
    IsClosed {x : A X | Upper t x} := by
  unfold Upper
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun Y => isClosed_iInter fun _ => isClosed_iInter fun f => ?_
  have c : Continuous (fun x : A X => A.anchor Y t ⊠ x) :=
    (isometry_pack_left _).continuous
  exact isClosed_eq ((continuous_run _).comp c) c

lemma ok_isClosed_caps {A : StateSpace} {X : Type} [AddCommGroup X] (l u : ℝ) :
    IsClosed {x : A X | Caps l u x} := by
  simp only [caps_iff, Set.ofPred_and]
  exact isClosed_const.inter ((ok_isClosed_lower _).inter (ok_isClosed_upper _))

lemma ok_Lower_chord {A : StateSpace} {X : Type} {v : ℝ} {x y : A X}
    (hx : Lower v x) (hy : Lower v y) (t : I) :
    Lower v (chord x y t) := by
  intro Y _ f
  rw [← chord_same (A.anchor Y v) t, ← chord_pack, run_chord, hx f, hy f]

lemma ok_Upper_chord {A : StateSpace} {X : Type} [AddCommGroup X] {v : ℝ} {x y : A X}
    (hx : Upper v x) (hy : Upper v y) (t : I) :
    Upper v (chord x y t) := by
  intro Y _ f
  rw [← chord_same (A.anchor Y v) t, ← chord_pack, run_chord, hx f, hy f]

lemma ok_Caps_chord {A : StateSpace} {X : Type} [AddCommGroup X] {l u : ℝ} {x y : A X}
    (hx : Caps l u x) (hy : Caps l u y) (t : I) :
    Caps l u (chord x y t) :=
  ⟨hx.ordered, ok_Lower_chord hx.lower hy.lower t, ok_Upper_chord hx.upper hy.upper t⟩

lemma free_wCenter_pack {A : StateSpace} {X Y : Type} (x : C(Circle,A X)) (y : C(Circle,A Y))
    (e : Perm (X × Y)) (h : ∀ z, Free (x z ⊠ y z) e) :
    Free (wCenter x ⊠ wCenter y) e := by
  let z : C(Circle, A (X × Y)) := ⟨fun t => x t ⊠ y t, by fun_prop⟩
  rw [PreservesInterpolation.wMap_pack.map x y z (fun _ => rfl)]
  exact (PreservesInterpolation.wMap_run (R := Type) (A := X × Y) (B := X × Y) e).map z z h

lemma ok_lower_wCenter {A : StateSpace} {X : Type} {v : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Lower v (x z)) :
    Lower v (wCenter x) := by
  intro Y _ f
  rw [← wCenter_const (A.anchor Y v)]
  exact free_wCenter_pack _ _ _ (fun z => hx z f)

lemma ok_upper_wCenter {A : StateSpace} {X : Type} [AddCommGroup X] {v : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Upper v (x z)) :
    Upper v (wCenter x) := by
  intro Y _ f
  rw [← wCenter_const (A.anchor Y v)]
  exact free_wCenter_pack _ _ _ (fun z => hx z f)

lemma ok_caps_wCenter {A : StateSpace} {X : Type} [AddCommGroup X] {l u : ℝ} (x : C(Circle,A X))
    (hx : ∀ z, Caps l u (x z)) :
    Caps l u (wCenter x) :=
  ⟨(hx 1).ordered, ok_lower_wCenter x (fun z => (hx z).lower),
    ok_upper_wCenter x (fun z => (hx z).upper)⟩

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof
