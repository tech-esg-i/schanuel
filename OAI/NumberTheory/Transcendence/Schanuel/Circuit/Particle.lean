module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Center
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.PairIsometry
import Mathlib.Analysis.SpecificLimits.Basic

-- MathDB adaptation. Explicit proofs below replace the upstream tactic calls.
/-!
# Particle calculus

A particle is like an approximate state
except that it's defined only after tensoring with a background.
Discrepancy of particles is measured by a *fresh* test, their
background registers always separate. The test gives a triangle
inequality and also measures impurity (testing against oneself).
CAT geometry lets us purify particles iteratively.

This file proves:
* saturation for core states (given saturation on ambient),
* exact splitting from a two-copy test in a nice saturated rig.

Particles are also for our stabilization construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open CAT Filter
open scoped Topology

variable {R : Type*} [GateSystem R]
variable {A B C D : R}

/-- Swap last two wires of three. -/
abbrev wakeG : (A ◇ B) ◇ C ⇝ (A ◇ C) ◇ B :=
  assocG ⨟ idG ⨷ swapG ⨟ invG assocG

/-- Swap wires 2 and 3 of four. -/
abbrev weaveG : (A ◇ B) ◇ C ◇ D ⇝ (A ◇ C) ◇ B ◇ D :=
  invG assocG ⨟ wakeG ⨷ idG ⨟ assocG

/-- Swap wires 2 and 4 of four. -/
abbrev crossG : (A ◇ B) ◇ C ◇ D ⇝ (A ◇ D) ◇ C ◇ B :=
  idG ⨷ swapG ⨟ weaveG ⨟ idG ⨷ swapG

variable (X : R → Type*)

structure Particle (A : R) where
  bath : R
  bg : X bath
  body : X (A ◇ bath)

namespace Particle

variable {X} [Wires X]

@[implicit_reducible] def atom (x : X A) : Particle X A :=
  ⟨unitR, vac, x ⊠ vac⟩

@[implicit_reducible] def act (g : A ⇝ B) (p : Particle X A) : Particle X B :=
  ⟨p.bath, p.bg, run (g ⨷ idG) p.body⟩

@[implicit_reducible] def tens (p : Particle X A) (q : Particle X B) : Particle X (A ◇ B) :=
  ⟨p.bath ◇ q.bath, p.bg ⊠ q.bg, run weaveG (p.body ⊠ q.body)⟩

@[implicit_reducible] def pad (p : Particle X A) (x : X B) : Particle X A :=
  ⟨p.bath ◇ B, p.bg ⊠ x, run assocG (p.body ⊠ x)⟩

variable [∀ A, MetricSpace (X A)]

/-- Discrepancy, fresh test. -/
def delta (p q : Particle X A) : ℝ :=
  dist (p.body ⊠ q.bg) (run wakeG (q.body ⊠ p.bg))

theorem delta_nonneg (p q : Particle X A) : 0 ≤ delta p q := dist_nonneg

variable [Coherent R] [IsometricGates X]

theorem delta_comm (p q : Particle X A) : delta p q = delta q p := by
  unfold delta wakeG; exact (
      let cert15 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert16 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15);
      let cert18 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert19 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert18);
      let cert20 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18);
      let cert21 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert15);
      let cert27 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))));
      let cert29 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert31 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert32 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert27 cert16 cert18 cert29 cert31);
      let cert35 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert15);
      let cert36 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert35);
      let cert38 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18 cert15);
      let cert39 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert18);
      let cert40 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert39);
      let cert43 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
      let cert45 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert15);
      let cert46 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert35 (@A) cert39 cert43 cert45);
      let cert48 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 cert18);
      let cert49 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert40 cert48);
      let cert50 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert40 cert19 cert46 cert49);
      let cert51 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert36 cert19 cert38 cert50);
      let cert52 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert53 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert54 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert27 cert20 cert15 cert52 cert53);
      let cert55 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert27 cert21 cert19 cert51 cert54);
      let cert56 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert18);
      let cert57 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert39 (@A) cert35 cert43 cert56);
      let cert58 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert36 cert38);
      let cert59 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert40 cert36 cert21 cert57 cert58);
      let cert60 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert40 cert21 cert48 cert59);
      let cert61 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert27 cert19 cert21 cert60 cert32);
      let cert72 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert19);
      let cert73 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19);
      let cert74 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert27 cert19 cert19 cert32 cert32);
      let cert75 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert27 cert21 cert19 cert54 cert32);
      let cert76 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert16);
      let cert77 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert18);
      let cert78 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert18 cert16 cert18 cert76 cert77);
      let cert79 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert19 cert78);
      let cert80 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert19 cert51 cert79);
      let cert81 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert19);
      let cert82 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert19 cert19 cert80 cert81);
      let cert83 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert20);
      let cert84 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert15);
      let cert85 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert15 cert20 cert15 cert83 cert84);
      let cert86 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert21 cert60);
      let cert87 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert21 cert19 cert85 cert86);
      let cert88 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert19 cert19 cert87 cert81);
      let cert89 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert72);
      let cert90 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert72 cert72 cert82 cert89);
      let cert91 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert72 cert88);
      let cert92 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert72 cert73 cert90 cert91);
      let cert104 := (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert72);
      let cert116 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert73);
      let cert238 := (@fun (xarg1 : (∀ (xarg1 : (@R)), (Sort 1))) => let cert133 := (@_root_.Prod (@xarg1 (@A)) (@xarg1
        cert18));
      let cert135 := (@_root_.Prod cert133 (@xarg1 cert15));
      let cert136 := (@_root_.Prod (@xarg1 (@A)) (@xarg1 cert15));
      let cert137 := (@_root_.Prod cert136 (@xarg1 cert18));
      let cert138 := (@_root_.Prod cert135 cert137);
      let cert168 := (@fun (xarg4 : (@xarg1 cert15)) => (@xarg4));
      let cert169 := (@fun (xarg4 : (@xarg1 (@A))) => (@xarg4));
      let cert170 := (@fun (xarg4 : (@xarg1 cert18)) => (@xarg4));
      let cert237 := (@fun (xarg2 : (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1))) => let cert142 :=
        (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
      (@fun (xarg3 : (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2))) => let cert172 :=
        (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@A));
      let cert173 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert18);
      let cert175 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert15);
      (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert73 (@xarg1) (@xarg2) (@xarg3) cert138 (@fun
        (xarg4 : cert138) => let cert145 := ((((@xarg4)).1).1).1;
      let cert146 := ((((@xarg4)).1).1).2;
      let cert147 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 (@A) cert18 cert145
        cert146);
      let cert149 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 cert20 cert15 cert147
        (((@xarg4)).1).2);
      let cert156 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 cert16 cert18 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 (@A) cert15 ((((@xarg4)).2).1).1 ((((@xarg4)).2).1).2)
        (((@xarg4)).2).2);
      let cert157 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 cert21 cert19 cert149
        cert156);
      cert157) cert92 cert116 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 (@xarg1) (@xarg2)
        (@xarg3) cert135 cert137 (@fun (xarg4 : cert135) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) cert142 cert20 cert15 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 (@A)
        cert18 (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2)) (@fun (xarg4 : cert137) => (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 cert16 cert18 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert142 (@A) cert15 (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2))
        (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert15 (@xarg1) (@xarg2) (@xarg3) cert133
        (@xarg1 cert15) (@fun (xarg4 : cert133) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        cert142 (@A) cert18 ((@xarg4)).1 ((@xarg4)).2)) cert168 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem
        (@R))) (@A) cert18 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert18) cert169 cert170 cert172 cert173)
        cert175) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert18 (@xarg1) (@xarg2) (@xarg3)
        cert136 (@xarg1 cert18) (@fun (xarg4 : cert136) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) cert142 (@A) cert15 ((@xarg4)).1 ((@xarg4)).2)) cert170 (@Checks.richPair (@R) (inferInstanceAs
        (@GateSystem (@R))) (@A) cert15 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert15) cert169 cert168 cert172
        cert175) cert173)) (@fun (xarg4 : cert138) => let cert145 := ((((@xarg4)).1).1).1;
      let cert146 := ((((@xarg4)).1).1).2;
      let cert147 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 (@A) cert18 cert145
        cert146);
      let cert149 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 cert20 cert15 cert147
        (((@xarg4)).1).2);
      let cert156 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 cert16 cert18 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 (@A) cert15 ((((@xarg4)).2).1).1 ((((@xarg4)).2).1).2)
        (((@xarg4)).2).2);
      let cert157 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 cert21 cert19 cert149
        cert156);
      let cert186 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 cert73 cert73 cert116
        cert157);
      let cert188 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 (@A) cert15 cert145
        (((@xarg4)).1).2);
      let cert189 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 cert16 cert18 cert188
        cert146);
      let cert190 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 cert19 cert19 cert189
        cert156);
      let cert192 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 cert18 cert15 cert146
        (((@xarg4)).1).2);
      let cert193 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 (@A) cert35 cert145
        cert192);
      let cert195 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert18 cert15
        cert145 cert146 (((@xarg4)).1).2);
      let cert196 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 cert15 cert18
        (((@xarg4)).1).2 cert146);
      let cert197 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 (@A) cert39 cert145
        cert196);
      let cert199 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert145);
      let cert204 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert15 cert18
        cert145 (((@xarg4)).1).2 cert146);
      let cert213 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 cert156);
      (@_root_.Eq.trans (@xarg1 cert73) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert142 cert73
        cert73 cert92 cert157) cert157 cert186 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert72
        cert73 (@xarg1) (@xarg2) cert90 cert91 cert157 cert190 cert157 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert73 cert72 cert72 (@xarg1) (@xarg2) cert82 cert89 cert157 cert190 cert190 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert19 cert19 (@xarg1) (@xarg2) cert80 cert81 cert149 cert156
        cert189 cert156 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert19 (@xarg1) (@xarg2)
        cert51 cert79 cert149 cert189 cert189 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert36
        cert19 (@xarg1) (@xarg2) cert38 cert50 cert149 cert193 cert189 cert195 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert36 cert40 cert19 (@xarg1) (@xarg2) cert46 cert49 cert193 cert197 cert189 (@Checks.ev_par
        (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert35 (@A) cert39 (@xarg1) (@xarg2) cert43 cert45 cert145 cert192
        cert145 cert196 cert199 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert18
        cert15 cert146 (((@xarg4)).1).2)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert40
        (@xarg1) (@xarg2) cert48 cert189 cert197 cert204))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R)))
        cert19 cert19 (@xarg1) (@xarg2) cert78 cert189 cert189 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R)))
        cert16 cert18 cert16 cert18 (@xarg1) (@xarg2) cert76 cert77 cert188 cert146 cert188 cert146 (@Wires.run_id (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert188) (@Wires.run_id (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert18 cert146)))) cert213) (@Wires.run_id (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert72 cert190)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R)))
        cert73 cert72 (@xarg1) (@xarg2) cert88 cert157 cert190 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R)))
        cert21 cert19 cert19 cert19 (@xarg1) (@xarg2) cert87 cert81 cert149 cert156 cert189 cert156 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert21 cert21 cert19 (@xarg1) (@xarg2) cert85 cert86 cert149 cert149 cert189
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert15 cert20 cert15 (@xarg1) (@xarg2) cert83
        cert84 cert147 (((@xarg4)).1).2 cert147 (((@xarg4)).1).2 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert20 cert147) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        cert15 (((@xarg4)).1).2)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert21 (@xarg1)
        (@xarg2) cert60 cert189 cert149 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert40 cert21
        (@xarg1) (@xarg2) cert48 cert59 cert189 cert197 cert149 cert204 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert40 cert36 cert21 (@xarg1) (@xarg2) cert57 cert58 cert197 cert193 cert149 (@Checks.ev_par
        (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert39 (@A) cert35 (@xarg1) (@xarg2) cert43 cert56 cert145 cert196
        cert145 cert192 cert199 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15
        cert18 (((@xarg4)).1).2 cert146)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert36
        (@xarg1) (@xarg2) cert38 cert149 cert193 cert195))))) cert213))) (@_root_.Eq.symm (@xarg1 cert73) cert186 cert157
        (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert73 cert157)))))));
      cert237);
      let cert242 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert73 cert72 cert92 cert88);
      let cert243 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert72 cert72 cert90 cert89);
      let cert244 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert72 cert73 cert72 cert91 cert88);
      (@IsoPair.dist_rev (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert21 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert32 cert55 cert54 cert61 (inferInstanceAs (∀ (xarg1 : (@R)),
        (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@IsometricGates (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X) (inferInstanceAs (∀ (xarg1 : (@R)), (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))))) (@IsoPair.out (@R) (inferInstanceAs (@GateSystem (@R))) cert19
        cert21 cert72 cert73 cert72 cert73 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert32 cert55 cert61 cert54 cert74 cert75 cert74 cert75 cert82 cert88 cert89 cert92 (@IsoPair.start (@R)
        (inferInstanceAs (@GateSystem (@R))) cert19 cert21 cert19 cert19 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert32 cert54 cert32 cert55 cert32 cert78 cert51 cert82
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert18 cert16 cert18 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert76 cert77 cert29 cert31 cert29 cert31 (@Wires.run_id
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert16 cert29) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert18 cert31)) (@_root_.Eq.refl (@X cert19) cert55) (@_root_.Eq.refl
        cert104 cert82)) (@IsoPair.start (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert21 cert21 cert19 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert32 cert54 cert61 cert54 cert32
        cert60 cert85 cert88 (@_root_.Eq.refl (@X cert21) cert61) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
        (@R))) cert20 cert15 cert20 cert15 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert83 cert84 cert52 cert53 cert52 cert53 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert20 cert52) (@Wires.run_id (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert15 cert53)) (@_root_.Eq.refl cert104 cert88)) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert72 cert74) (@Checks.ev_via
        (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert73 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert92 cert116 cert75 cert75 (@Coherent.ext (@R) (inferInstanceAs (@GateSystem (@R)))
        (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert73 cert73 cert92 cert116 cert238)
        (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert73 cert75)) (@_root_.Eq.symm cert104 cert242 cert90 (@_root_.Eq.trans cert104
        cert242 cert243 cert90 (@_root_.Eq.trans cert104 cert242 (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert73 cert72 cert72 cert90 cert244) cert243 (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert73
        cert72 cert73 cert72 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert90 cert91
        cert88) (@Checks.seqcongr (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert72 cert72 cert90 cert90 cert244
        cert89 (@_root_.Eq.refl cert104 cert90) (@inv_seq_self (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert72
        (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert88))) (@seq_id (@R) (inferInstanceAs
        (@GateSystem (@R))) cert73 cert72 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R)))))
        cert90))))))

theorem delta_triangle (p q r : Particle X A) :
    delta p r ≤ delta p q + delta q r := by
  rw [delta, ← dist_pack_right _ _ q.bg]
  let middle := run (wakeG ⨷ idG ⨟ wakeG) ((q.body ⊠ p.bg) ⊠ r.bg)
  refine (dist_triangle _ middle _).trans_eq ?_
  unfold middle delta wakeG
  exact congrArg₂ _ (by exact (
      let cert15 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert16 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15);
      let cert18 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@r));
      let cert19 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert18);
      let cert21 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert22 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert21);
      let cert23 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert21);
      let cert29 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))));
      let cert31 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert33 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@r));
      let cert34 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert16 cert18 cert31 cert33);
      let cert35 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert36 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert19 cert21 cert34 cert35);
      let cert38 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert21);
      let cert39 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert38 cert15);
      let cert40 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert18);
      let cert42 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert18);
      let cert44 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert15);
      let cert45 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert44);
      let cert47 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert21 cert15);
      let cert48 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert21);
      let cert49 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert48);
      let cert51 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
      let cert53 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert15);
      let cert54 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert44 (@A) cert48 cert51 cert53);
      let cert56 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 cert21);
      let cert57 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert49 cert56);
      let cert58 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert45 cert49 cert23 cert54 cert57);
      let cert59 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert45 cert23 cert47 cert58);
      let cert60 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert18);
      let cert61 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert18 cert23 cert18 cert59 cert60);
      let cert62 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert18);
      let cert63 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert62);
      let cert64 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert21 cert18);
      let cert65 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert21);
      let cert66 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert65);
      let cert67 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert16);
      let cert68 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert18);
      let cert69 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert62 cert16 cert65 cert67 cert68);
      let cert70 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert18 cert21);
      let cert71 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert66 cert70);
      let cert72 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert63 cert66 cert22 cert69 cert71);
      let cert73 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert42 cert63 cert22 cert64 cert72);
      let cert74 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert40 cert42 cert22 cert61 cert73);
      let cert77 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert38 cert15 (@Particle.body
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q)) (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X) (@A) (@p)));
      let cert78 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert39 cert18 cert77 cert33);
      let cert79 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert40 cert22 cert74 cert78);
      let cert80 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert16 cert21 cert31 cert35);
      let cert81 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert39 cert23 cert59 cert77);
      let cert92 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert23);
      let cert93 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert40 cert23);
      let cert94 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert22);
      let cert95 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert22);
      let cert96 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert22 cert23 cert36 cert80);
      let cert97 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert40 cert23 cert78 cert80);
      let cert98 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert23 cert22 cert80 cert36);
      let cert99 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert39 cert22 cert77 cert36);
      let cert100 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert18 cert16 cert18 cert67
        cert60);
      let cert101 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert21);
      let cert102 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert21 cert19 cert21 cert100
        cert101);
      let cert103 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert22 cert102);
      let cert104 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert40 cert22 cert22 cert74 cert103);
      let cert105 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert23);
      let cert106 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert40 cert23 cert22 cert23 cert104
        cert105);
      let cert107 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert21 cert16 cert21 cert67
        cert101);
      let cert108 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert23 cert107);
      let cert109 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert23 cert23 cert59 cert108);
      let cert110 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert22);
      let cert111 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert22 cert23 cert22 cert109
        cert110);
      let cert112 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert23);
      let cert113 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert112);
      let cert114 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert42 cert23);
      let cert115 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert21);
      let cert116 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert65 cert16 cert62 cert67
        cert115);
      let cert117 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert66 cert63 cert70 cert116);
      let cert118 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert42 cert63 cert64);
      let cert119 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert63 cert42 cert117 cert118);
      let cert120 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert23 cert42 cert23 cert119
        cert105);
      let cert121 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert18 cert23);
      let cert122 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert114 cert113 cert120 cert121);
      let cert123 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert16);
      let cert124 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert123 cert21);
      let cert125 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert16 cert21);
      let cert126 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert124 cert112 cert125);
      let cert127 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert16);
      let cert128 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert123 cert21 cert19 cert21 cert127
        cert101);
      let cert129 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert112 cert124 cert22 cert126 cert128);
      let cert130 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert112 cert23 cert22 cert105
        cert129);
      let cert131 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert113 cert94 cert122 cert130);
      let cert132 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92 cert94 cert106 cert131);
      let cert133 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert94 cert111);
      let cert134 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert94 cert95 cert132 cert133);
      let cert138 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert16 cert31);
      let cert141 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert21 cert35);
      let cert158 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert18 cert23 cert33 cert80);
      let cert159 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert23 cert112 cert80 cert158);
      let cert160 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert23 cert18 cert80 cert33);
      let cert162 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert21 cert18 cert35 cert33);
      let cert163 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert16 cert62 cert31 cert162);
      let cert164 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert18 cert21 cert33 cert35);
      let cert176 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert23 cert80);
      let cert180 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert18 cert16 cert33 cert31);
      let cert181 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert123 cert21 cert180 cert35);
      let cert186 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert112 cert124 cert22 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert126 cert128 cert158 cert181 cert36
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert124 cert112 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert125 cert181 cert158 (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert18 cert16
        cert21 cert33 cert31 cert35)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert123 cert21 cert19
        cert21 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert127 cert101 cert180
        cert35 cert34 cert35 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert18 cert16 cert33 cert31) cert141));
      let cert190 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert112);
      let cert191 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert18 cert23);
      let cert192 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert39);
      let cert193 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert112 cert39 cert22 cert192
        cert129);
      let cert194 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert190 cert95 cert191 cert193);
      let cert369 := (@fun (xarg1 : (∀ (xarg1 : (@R)), (Sort 1))) => let cert211 := (@_root_.Prod (@xarg1 (@A)) (@xarg1
        cert21));
      let cert213 := (@_root_.Prod cert211 (@xarg1 cert15));
      let cert215 := (@_root_.Prod cert213 (@xarg1 cert18));
      let cert216 := (@_root_.Prod (@xarg1 (@A)) (@xarg1 cert15));
      let cert217 := (@_root_.Prod cert216 (@xarg1 cert21));
      let cert218 := (@_root_.Prod cert215 cert217);
      let cert256 := (@fun (xarg4 : (@xarg1 cert15)) => (@xarg4));
      let cert257 := (@fun (xarg4 : (@xarg1 (@A))) => (@xarg4));
      let cert258 := (@fun (xarg4 : (@xarg1 cert21)) => (@xarg4));
      let cert368 := (@fun (xarg2 : (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1))) => let cert222 :=
        (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
      (@fun (xarg3 : (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2))) => let cert260 :=
        (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@A));
      let cert261 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert21);
      let cert263 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert15);
      (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert95 (@xarg1) (@xarg2) (@xarg3) cert218 (@fun
        (xarg4 : cert218) => let cert225 := ((((@xarg4)).1).1).1;
      let cert229 := ((((@xarg4)).1).1).2;
      let cert230 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert38 cert15 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 (@A) cert21 (cert225).1 (cert225).2) cert229);
      let cert232 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert39 cert18 cert230
        (((@xarg4)).1).2);
      let cert237 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 (@A) cert15
        ((((@xarg4)).2).1).1 ((((@xarg4)).2).1).2);
      let cert239 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert16 cert21 cert237
        (((@xarg4)).2).2);
      let cert240 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert40 cert23 cert232
        cert239);
      cert240) cert134 cert194 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert40 cert23 (@xarg1)
        (@xarg2) (@xarg3) cert215 cert217 (@fun (xarg4 : cert215) => let cert225 := ((((@xarg4)).1).1).1;
      let cert229 := ((((@xarg4)).1).1).2;
      (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert39 cert18 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert38 cert15 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert222 (@A) cert21 cert225 cert229) (((@xarg4)).1).2) ((@xarg4)).2)) (@fun (xarg4 :
        cert217) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert16 cert21 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 (@A) cert15 (((@xarg4)).1).1 (((@xarg4)).1).2)
        ((@xarg4)).2)) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert18 (@xarg1) (@xarg2)
        (@xarg3) cert213 (@xarg1 cert18) (@fun (xarg4 : cert213) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) cert222 cert38 cert15 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222
        (@A) cert21 (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2)) (@fun (xarg4 : (@xarg1 cert18)) => (@xarg4))
        (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert38 cert15 (@xarg1) (@xarg2) (@xarg3) cert211
        (@xarg1 cert15) (@fun (xarg4 : cert211) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        cert222 (@A) cert21 ((@xarg4)).1 ((@xarg4)).2)) cert256 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem
        (@R))) (@A) cert21 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert21) cert257 cert258 cert260 cert261)
        cert263) (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert18))
        (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert21 (@xarg1) (@xarg2) (@xarg3) cert216
        (@xarg1 cert21) (@fun (xarg4 : cert216) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        cert222 (@A) cert15 ((@xarg4)).1 ((@xarg4)).2)) cert258 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem
        (@R))) (@A) cert15 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert15) cert257 cert256 cert260 cert263)
        cert261)) (@fun (xarg4 : cert218) => let cert225 := ((((@xarg4)).1).1).1;
      let cert229 := ((((@xarg4)).1).1).2;
      let cert230 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert38 cert15 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 (@A) cert21 (cert225).1 (cert225).2) cert229);
      let cert232 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert39 cert18 cert230
        (((@xarg4)).1).2);
      let cert237 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 (@A) cert15
        ((((@xarg4)).2).1).1 ((((@xarg4)).2).1).2);
      let cert239 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert16 cert21 cert237
        (((@xarg4)).2).2);
      let cert240 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert40 cert23 cert232
        cert239);
      let cert276 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert16 cert18 cert237
        (((@xarg4)).1).2);
      let cert277 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert19 cert21 cert276
        (((@xarg4)).2).2);
      let cert278 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert39 cert22 cert230
        cert277);
      let cert279 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert93 cert95 cert194
        cert240);
      let cert281 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 (@A) cert15 (cert225).1
        cert229);
      let cert282 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert16 cert21 cert281
        (cert225).2);
      let cert283 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert23 cert22 cert282
        cert277);
      let cert284 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert16 cert18 cert281
        (((@xarg4)).1).2);
      let cert285 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert19 cert21 cert284
        (cert225).2);
      let cert286 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert22 cert23 cert285
        cert239);
      let cert288 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert23 cert18 cert282
        (((@xarg4)).1).2);
      let cert289 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert21 cert15 (cert225).2
        cert229);
      let cert290 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 (@A) cert44 (cert225).1
        cert289);
      let cert293 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert15 cert21 cert229
        (cert225).2);
      let cert294 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 (@A) cert48 (cert225).1
        cert293);
      let cert304 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert45 cert23 (@xarg1) (@xarg2)
        cert47 cert58 cert230 cert290 cert282 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) (@A) cert21 cert15 (cert225).1 (cert225).2 cert229) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert45 cert49 cert23 (@xarg1) (@xarg2) cert54 cert57 cert290 cert294 cert282 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) (@A) cert44 (@A) cert48 (@xarg1) (@xarg2) cert51 cert53 (cert225).1 cert289
        (cert225).1 cert293 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (cert225).1)
        (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 cert15 (cert225).2 cert229))
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert49 (@xarg1) (@xarg2) cert56 cert282 cert294
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert15 cert21 (cert225).1
        cert229 (cert225).2))));
      let cert305 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert18 (((@xarg4)).1).2);
      let cert307 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert21 cert18 (cert225).2
        (((@xarg4)).1).2);
      let cert308 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert16 cert62 cert281
        cert307);
      let cert309 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert21 cert18
        cert281 (cert225).2 (((@xarg4)).1).2);
      let cert310 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert18 cert21
        (((@xarg4)).1).2 (cert225).2);
      let cert311 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert16 cert65 cert281
        cert310);
      let cert312 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert281);
      let cert315 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert18 cert21
        cert281 (((@xarg4)).1).2 (cert225).2);
      let cert321 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 (cert225).2);
      let cert325 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert23 cert239);
      let cert327 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert18 cert23
        (((@xarg4)).1).2 cert239);
      let cert328 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert23 cert112 cert282
        cert327);
      let cert339 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert18 cert16
        (((@xarg4)).1).2 cert237);
      let cert340 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert123 cert21 cert339
        (((@xarg4)).2).2);
      let cert346 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert112 cert124 cert22 (@xarg1) (@xarg2)
        cert126 cert128 cert327 cert340 cert277 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert124 cert112
        (@xarg1) (@xarg2) cert125 cert340 cert327 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert18 cert16 cert21 (((@xarg4)).1).2 cert237 (((@xarg4)).2).2)) (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert123 cert21 cert19 cert21 (@xarg1) (@xarg2) cert127 cert101 cert339 (((@xarg4)).2).2
        cert276 (((@xarg4)).2).2 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert18
        cert16 (((@xarg4)).1).2 cert237) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        cert21 (((@xarg4)).2).2)));
      (@_root_.Eq.trans (@xarg1 cert95) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert93
        cert95 cert134 cert240) cert278 cert279 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert94
        cert95 (@xarg1) (@xarg2) cert132 cert133 cert240 cert283 cert278 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert93 cert92 cert94 (@xarg1) (@xarg2) cert106 cert131 cert240 cert286 cert283
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert40 cert23 cert22 cert23 (@xarg1) (@xarg2) cert104
        cert105 cert232 cert239 cert285 cert239 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert40 cert22
        cert22 (@xarg1) (@xarg2) cert74 cert103 cert232 cert285 cert285 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert40 cert42 cert22 (@xarg1) (@xarg2) cert61 cert73 cert232 cert288 cert285 (@Checks.ev_par
        (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert18 cert23 cert18 (@xarg1) (@xarg2) cert59 cert60 cert230
        (((@xarg4)).1).2 cert282 (((@xarg4)).1).2 cert304 cert305) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert42 cert63 cert22 (@xarg1) (@xarg2) cert64 cert72 cert288 cert308 cert285 cert309 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert63 cert66 cert22 (@xarg1) (@xarg2) cert69 cert71 cert308 cert311 cert285
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert62 cert16 cert65 (@xarg1) (@xarg2) cert67
        cert68 cert281 cert307 cert281 cert310 cert312 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert21 cert18 (cert225).2 (((@xarg4)).1).2)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem
        (@R))) cert22 cert66 (@xarg1) (@xarg2) cert70 cert285 cert311 cert315)))) (@Checks.ev_inv (@R) (inferInstanceAs
        (@GateSystem (@R))) cert22 cert22 (@xarg1) (@xarg2) cert102 cert285 cert285 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert19 cert21 cert19 cert21 (@xarg1) (@xarg2) cert100 cert101 cert284 (cert225).2 cert284
        (cert225).2 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert18 cert16 cert18 (@xarg1)
        (@xarg2) cert67 cert60 cert281 (((@xarg4)).1).2 cert281 (((@xarg4)).1).2 cert312 cert305) cert321))) cert325)
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert113 cert94 (@xarg1) (@xarg2) cert122 cert130
        cert286 cert328 cert283 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert114 cert113 (@xarg1)
        (@xarg2) cert120 cert121 cert286 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert222 cert42
        cert23 cert288 cert239) cert328 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert23 cert42
        cert23 (@xarg1) (@xarg2) cert119 cert105 cert285 cert239 cert288 cert239 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert22 cert63 cert42 (@xarg1) (@xarg2) cert117 cert118 cert285 cert308 cert288
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert66 cert63 (@xarg1) (@xarg2) cert70 cert116
        cert285 cert311 cert308 cert315 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert65 cert16
        cert62 (@xarg1) (@xarg2) cert67 cert115 cert281 cert310 cert281 cert307 cert312 (@Wires.run_swap (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert18 cert21 (((@xarg4)).1).2 (cert225).2)))
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert42 cert63 (@xarg1) (@xarg2) cert64 cert288 cert308
        cert309)) cert325) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert23 cert18
        cert23 cert282 (((@xarg4)).1).2 cert239)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert23
        cert112 cert23 cert22 (@xarg1) (@xarg2) cert105 cert129 cert282 cert327 cert282 cert277 (@Wires.run_id (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert23 cert282) cert346))) (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert95 cert94 (@xarg1) (@xarg2) cert111 cert278 cert283 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert39 cert22 cert23 cert22 (@xarg1) (@xarg2) cert109 cert110 cert230
        cert277 cert282 cert277 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert23 cert23 (@xarg1)
        (@xarg2) cert59 cert108 cert230 cert282 cert282 cert304 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R)))
        cert23 cert23 (@xarg1) (@xarg2) cert107 cert282 cert282 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R)))
        cert16 cert21 cert16 cert21 (@xarg1) (@xarg2) cert67 cert101 cert281 (cert225).2 cert281 (cert225).2 cert312
        cert321))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert22 cert277))))
        (@_root_.Eq.symm (@xarg1 cert95) cert279 cert278 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93
        cert190 cert95 (@xarg1) (@xarg2) cert191 cert193 cert240 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) cert222 cert39 cert112 cert230 cert327) cert278 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) (@xarg2) cert39 cert18 cert23 cert230 (((@xarg4)).1).2 cert239) (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert39 cert112 cert39 cert22 (@xarg1) (@xarg2) cert192 cert129 cert230
        cert327 cert230 cert277 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert39
        cert230) cert346))))))));
      cert368);
      let cert377 := (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert94);
      let cert378 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert95 cert94 cert134 cert111);
      let cert379 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert94);
      let cert380 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert94 cert94 cert132 cert379);
      let cert381 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert95 cert94 cert133 cert111);
      (@IsoPair.dist_eq (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert23 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert36 cert79 cert80 cert81 (inferInstanceAs (∀ (xarg1 : (@R)),
        (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@IsometricGates (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X) (inferInstanceAs (∀ (xarg1 : (@R)), (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))))) (@IsoPair.out (@R) (inferInstanceAs (@GateSystem (@R))) cert22
        cert23 cert92 cert93 cert94 cert95 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert36 cert79 cert80 cert81 cert96 cert97 cert98 cert99 cert106 cert111 cert131 cert134 (@IsoPair.start (@R)
        (inferInstanceAs (@GateSystem (@R))) cert22 cert40 cert22 cert23 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert36 cert78 cert36 cert79 cert80 cert102 cert74 cert106
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert21 cert19 cert21 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert100 cert101 cert34 cert35 cert34 cert35
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert18 cert16 cert18 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert67 cert60 cert31 cert33 cert31 cert33 cert138
        (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert18 cert33)) cert141) (@_root_.Eq.refl (@X cert22) cert79) (@_root_.Eq.refl
        (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92) cert106)) (@IsoPair.start (@R)
        (inferInstanceAs (@GateSystem (@R))) cert23 cert39 cert23 cert22 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert80 cert77 cert80 cert81 cert36 cert107 cert59 cert111
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert21 cert16 cert21 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert67 cert101 cert31 cert35 cert31 cert35 cert138
        cert141) (@_root_.Eq.refl (@X cert23) cert81) (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs
        (@GateSystem (@R))) cert95 cert94) cert111)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert92
        cert113 cert94 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert122 cert130
        cert96 cert159 cert98 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert114 cert113 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert120 cert121 cert96 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert42 cert23 cert160 cert80) cert159 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert22 cert23 cert42 cert23 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert119 cert105 cert36 cert80 cert160 cert80 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert22 cert63 cert42 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert117 cert118 cert36 cert163 cert160 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert22 cert66 cert63 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert70 cert116 cert36 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert16 cert65
        cert31 cert164) cert163 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert16 cert18 cert21 cert31 cert33 cert35) (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert16 cert65 cert16 cert62 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert67 cert115 cert31 cert164 cert31 cert162 cert138 (@Wires.run_swap
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert18 cert21 cert33 cert35))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert42 cert63
        (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert64 cert160 cert163
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert16 cert21 cert18 cert31 cert35 cert33))) cert176) (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert23 cert18 cert23 cert80 cert33 cert80)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R)))
        cert23 cert112 cert23 cert22 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert105 cert129 cert80 cert158 cert80 cert36 cert176 cert186)) (@Checks.ev_via (@R) (inferInstanceAs (@GateSystem
        (@R))) cert93 cert95 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert134
        cert194 cert97 cert99 (@Coherent.ext (@R) (inferInstanceAs (@GateSystem (@R))) (inferInstanceAs (@Coherent (@R)
        (inferInstanceAs (@GateSystem (@R))))) cert93 cert95 cert134 cert194 cert369) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert93 cert190 cert95 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert191 cert193 cert97 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
        cert29 cert39 cert112 cert77 cert158) cert99 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert39 cert18 cert23 cert77 cert33
        cert80) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert112 cert39 cert22 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert192 cert129 cert77 cert158 cert77
        cert36 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert39 cert77) cert186))) (@_root_.Eq.symm cert377 cert378 cert132
        (@_root_.Eq.trans cert377 cert378 cert380 cert132 (@_root_.Eq.trans cert377 cert378 (@GateSystem.seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert93 cert94 cert94 cert132 cert381) cert380 (@seq_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) cert93 cert94 cert95 cert94 (inferInstanceAs (@Coherent (@R)
        (inferInstanceAs (@GateSystem (@R))))) cert132 cert133 cert111) (@Checks.seqcongr (@R) (inferInstanceAs
        (@GateSystem (@R))) cert93 cert94 cert94 cert132 cert132 cert381 cert379 (@_root_.Eq.refl cert377 cert132)
        (@inv_seq_self (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert94 (inferInstanceAs (@Coherent (@R)
        (inferInstanceAs (@GateSystem (@R))))) cert111))) (@seq_id (@R) (inferInstanceAs (@GateSystem (@R))) cert93
        cert94 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert132))))))) (by exact (
      let cert15 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert16 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15);
      let cert18 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@r));
      let cert19 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert18);
      let cert21 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert22 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert21);
      let cert23 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert21);
      let cert24 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert18);
      let cert30 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))));
      let cert31 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert15);
      let cert32 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert18);
      let cert34 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert21);
      let cert35 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert34 cert18);
      let cert37 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert15);
      let cert38 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert37);
      let cert40 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert21 cert15);
      let cert41 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert21);
      let cert42 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert41);
      let cert44 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
      let cert46 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert15);
      let cert47 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert37 (@A) cert41 cert44 cert46);
      let cert49 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 cert21);
      let cert50 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert34 cert42 cert49);
      let cert51 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert38 cert42 cert34 cert47 cert50);
      let cert52 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert38 cert34 cert40 cert51);
      let cert53 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert18);
      let cert54 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert18 cert34 cert18 cert52 cert53);
      let cert55 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert18);
      let cert56 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert55);
      let cert57 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert21 cert18);
      let cert58 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert21);
      let cert59 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert58);
      let cert60 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert16);
      let cert61 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert18);
      let cert62 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert55 cert16 cert58 cert60 cert61);
      let cert63 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert18 cert21);
      let cert64 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert59 cert63);
      let cert65 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert56 cert59 cert22 cert62 cert64);
      let cert66 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert35 cert56 cert22 cert57 cert65);
      let cert67 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert35 cert22 cert54 cert66);
      let cert70 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert72 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert73 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert23 cert15 cert70 cert72);
      let cert74 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@r));
      let cert75 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert31 cert18 cert73 cert74);
      let cert76 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert32 cert22 cert67 cert75);
      let cert77 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18);
      let cert78 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert77 cert15);
      let cert79 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert15);
      let cert80 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert79);
      let cert81 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18 cert15);
      let cert82 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert18);
      let cert83 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert82);
      let cert84 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert15);
      let cert85 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert79 (@A) cert82 cert44 cert84);
      let cert86 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 cert18);
      let cert87 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert83 cert86);
      let cert88 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert80 cert83 cert19 cert85 cert87);
      let cert89 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert78 cert80 cert19 cert81 cert88);
      let cert90 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@r));
      let cert91 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert77 cert15 cert90 cert72);
      let cert92 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert78 cert19 cert89 cert91);
      let cert93 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert94 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert19 cert21 cert92 cert93);
      let cert95 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert23 cert18 cert70 cert74);
      let cert96 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert77 cert21);
      let cert97 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert58);
      let cert98 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18 cert21);
      let cert99 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert55);
      let cert100 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert21);
      let cert101 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert58 (@A) cert55 cert44 cert100);
      let cert102 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert21 cert18);
      let cert103 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert99 cert102);
      let cert104 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert99 cert24 cert101 cert103);
      let cert105 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert97 cert24 cert98 cert104);
      let cert106 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert77 cert21 cert90 cert93);
      let cert107 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert96 cert24 cert105 cert106);
      let cert118 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert24);
      let cert119 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert78 cert21);
      let cert120 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert119 cert24);
      let cert121 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32);
      let cert122 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert32);
      let cert123 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert32 cert24 cert75 cert95);
      let cert124 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert78 cert21 cert91 cert93);
      let cert125 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert119 cert24 cert124 cert95);
      let cert126 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert24 cert32 cert95 cert75);
      let cert127 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert96 cert32 cert106 cert75);
      let cert128 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert21);
      let cert129 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert78 cert21 cert19 cert21 cert89
        cert128);
      let cert130 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert22 cert67);
      let cert131 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert119 cert22 cert32 cert129 cert130);
      let cert132 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert24);
      let cert133 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert119 cert24 cert32 cert24 cert131
        cert132);
      let cert134 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert23);
      let cert135 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert18 cert23 cert18 cert134
        cert53);
      let cert136 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert24 cert135);
      let cert137 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert24 cert24 cert105 cert136);
      let cert138 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert32);
      let cert139 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert32 cert24 cert32 cert137
        cert138);
      let cert140 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert24);
      let cert141 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert140);
      let cert142 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert15);
      let cert143 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert142 cert24);
      let cert144 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert79);
      let cert145 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert82);
      let cert146 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert15 cert18);
      let cert147 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert18);
      let cert148 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert82 cert23 cert79 cert134
        cert147);
      let cert149 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert145 cert144 cert146 cert148);
      let cert150 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert18 cert15);
      let cert151 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert142 cert144 cert150);
      let cert152 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert144 cert142 cert149 cert151);
      let cert153 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert24 cert142 cert24 cert152
        cert132);
      let cert154 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert15 cert24);
      let cert155 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert118 cert143 cert141 cert153 cert154);
      let cert156 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert23);
      let cert157 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert156 cert18);
      let cert158 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert23 cert18);
      let cert159 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert157 cert140 cert158);
      let cert160 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert23);
      let cert161 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert156 cert18 cert31 cert18 cert160
        cert53);
      let cert162 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert140 cert157 cert32 cert159 cert161);
      let cert163 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert140 cert24 cert32 cert132
        cert162);
      let cert164 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert118 cert141 cert121 cert155 cert163);
      let cert165 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert118 cert121 cert133 cert164);
      let cert166 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert122 cert121 cert139);
      let cert167 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert121 cert122 cert165 cert166);
      let cert183 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert23 cert70);
      let cert184 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert18 cert74);
      let cert192 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert15 cert24 cert72 cert95);
      let cert193 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert24 cert140 cert95 cert192);
      let cert194 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert24 cert15 cert95 cert72);
      let cert196 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert18 cert15 cert74 cert72);
      let cert197 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert23 cert79 cert70 cert196);
      let cert198 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert15 cert18 cert72 cert74);
      let cert210 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert24 cert95);
      let cert214 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert15 cert23 cert72 cert70);
      let cert215 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert156 cert18 cert214 cert74);
      let cert220 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert140 cert157 cert32 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert159 cert161 cert192 cert215 cert75
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert157 cert140 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert158 cert215 cert192 (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert23
        cert18 cert72 cert70 cert74)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert156 cert18 cert31
        cert18 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert160 cert53 cert214
        cert74 cert73 cert74 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert23 cert72 cert70) cert184));
      let cert224 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert140);
      let cert225 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert15);
      let cert226 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert225 cert24);
      let cert227 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert77 cert37);
      let cert228 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert77 cert41);
      let cert229 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert77 cert15 cert21);
      let cert230 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert77);
      let cert231 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert21);
      let cert232 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert77 cert41 cert77 cert37 cert230
        cert231);
      let cert233 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert119 cert228 cert227 cert229 cert232);
      let cert234 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert77 cert21 cert15);
      let cert235 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert225 cert227 cert234);
      let cert236 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert119 cert227 cert225 cert233 cert235);
      let cert237 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert119 cert24 cert225 cert24 cert236
        cert132);
      let cert238 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert15 cert24);
      let cert239 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert226 cert224 cert237 cert238);
      let cert240 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert96);
      let cert241 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert140 cert96 cert32 cert240
        cert162);
      let cert242 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert224 cert122 cert239 cert241);
      let cert461 := (@fun (xarg1 : (∀ (xarg1 : (@R)), (Sort 1))) => let cert259 := (@_root_.Prod (@xarg1 (@A)) (@xarg1
        cert18));
      let cert261 := (@_root_.Prod cert259 (@xarg1 cert15));
      let cert263 := (@_root_.Prod cert261 (@xarg1 cert21));
      let cert264 := (@_root_.Prod (@xarg1 (@A)) (@xarg1 cert21));
      let cert265 := (@_root_.Prod cert264 (@xarg1 cert18));
      let cert266 := (@_root_.Prod cert263 cert265);
      let cert301 := (@fun (xarg4 : (@xarg1 cert21)) => (@xarg4));
      let cert305 := (@fun (xarg4 : (@xarg1 (@A))) => (@xarg4));
      let cert306 := (@fun (xarg4 : (@xarg1 cert18)) => (@xarg4));
      let cert460 := (@fun (xarg2 : (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1))) => let cert270 :=
        (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
      (@fun (xarg3 : (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2))) => let cert308 :=
        (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@A));
      let cert309 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert18);
      let cert313 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert21);
      (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert122 (@xarg1) (@xarg2) (@xarg3) cert266 (@fun
        (xarg4 : cert266) => let cert273 := ((((@xarg4)).1).1).1;
      let cert276 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert18 (cert273).1
        (cert273).2);
      let cert277 := ((((@xarg4)).1).1).2;
      let cert278 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert77 cert15 cert276
        cert277);
      let cert280 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert78 cert21 cert278
        (((@xarg4)).1).2);
      let cert285 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert21
        ((((@xarg4)).2).1).1 ((((@xarg4)).2).1).2);
      let cert287 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert23 cert18 cert285
        (((@xarg4)).2).2);
      let cert288 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert119 cert24 cert280
        cert287);
      cert288) cert167 cert242 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert119 cert24 (@xarg1)
        (@xarg2) (@xarg3) cert263 cert265 (@fun (xarg4 : cert263) => let cert273 := ((((@xarg4)).1).1).1;
      let cert277 := ((((@xarg4)).1).1).2;
      (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert78 cert21 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert77 cert15 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert270 (@A) cert18 cert273 cert277) (((@xarg4)).1).2) ((@xarg4)).2)) (@fun (xarg4 :
        cert265) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert23 cert18 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert21 (((@xarg4)).1).1 (((@xarg4)).1).2)
        ((@xarg4)).2)) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert78 cert21 (@xarg1) (@xarg2)
        (@xarg3) cert261 (@xarg1 cert21) (@fun (xarg4 : cert261) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) cert270 cert77 cert15 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270
        (@A) cert18 (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2)) cert301 (@Checks.richPair (@R) (inferInstanceAs
        (@GateSystem (@R))) cert77 cert15 (@xarg1) (@xarg2) (@xarg3) cert259 (@xarg1 cert15) (@fun (xarg4 : cert259) =>
        (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert18 ((@xarg4)).1 ((@xarg4)).2))
        (@fun (xarg4 : (@xarg1 cert15)) => (@xarg4)) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@A)
        cert18 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert18) cert305 cert306 cert308 cert309)
        (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert15)) cert313)
        (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert18 (@xarg1) (@xarg2) (@xarg3) cert264
        (@xarg1 cert18) (@fun (xarg4 : cert264) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        cert270 (@A) cert21 ((@xarg4)).1 ((@xarg4)).2)) cert306 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem
        (@R))) (@A) cert21 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert21) cert305 cert301 cert308 cert313)
        cert309)) (@fun (xarg4 : cert266) => let cert273 := ((((@xarg4)).1).1).1;
      let cert276 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert18 (cert273).1
        (cert273).2);
      let cert277 := ((((@xarg4)).1).1).2;
      let cert278 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert77 cert15 cert276
        cert277);
      let cert280 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert78 cert21 cert278
        (((@xarg4)).1).2);
      let cert285 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert21
        ((((@xarg4)).2).1).1 ((((@xarg4)).2).1).2);
      let cert287 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert23 cert18 cert285
        (((@xarg4)).2).2);
      let cert288 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert119 cert24 cert280
        cert287);
      let cert324 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert77 cert21 cert276
        (((@xarg4)).1).2);
      let cert325 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert23 cert15 cert285
        cert277);
      let cert326 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert31 cert18 cert325
        (((@xarg4)).2).2);
      let cert327 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert96 cert32 cert324
        cert326);
      let cert328 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert120 cert122 cert242
        cert288);
      let cert330 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert21 (cert273).1
        (((@xarg4)).1).2);
      let cert331 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert23 cert18 cert330
        (cert273).2);
      let cert332 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert24 cert32 cert331
        cert326);
      let cert333 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert23 cert15 cert330
        cert277);
      let cert334 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert31 cert18 cert333
        (cert273).2);
      let cert335 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert32 cert24 cert334
        cert287);
      let cert337 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert15 (cert273).1
        cert277);
      let cert338 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert16 cert18 cert337
        (cert273).2);
      let cert339 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert19 cert21 cert338
        (((@xarg4)).1).2);
      let cert340 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert18 cert15 (cert273).2
        cert277);
      let cert341 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert79 (cert273).1
        cert340);
      let cert344 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert15 cert18 cert277
        (cert273).2);
      let cert345 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert82 (cert273).1
        cert344);
      let cert347 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (cert273).1);
      let cert358 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert16 cert21 cert337
        (((@xarg4)).1).2);
      let cert359 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert34 cert18 cert358
        (cert273).2);
      let cert360 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert21 cert15
        (((@xarg4)).1).2 cert277);
      let cert361 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert37 (cert273).1
        cert360);
      let cert363 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert15 cert21 cert277
        (((@xarg4)).1).2);
      let cert364 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert41 (cert273).1
        cert363);
      let cert371 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert18 (cert273).2);
      let cert373 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert21 cert18
        (((@xarg4)).1).2 (cert273).2);
      let cert374 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert16 cert55 cert337
        cert373);
      let cert376 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert18 cert21 (cert273).2
        (((@xarg4)).1).2);
      let cert377 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert16 cert58 cert337
        cert376);
      let cert388 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert24 cert287);
      let cert390 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert15 cert24 cert277
        cert287);
      let cert391 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert24 cert140 cert331
        cert390);
      let cert392 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert24 cert15 cert331
        cert277);
      let cert394 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert23 cert79 cert330
        cert340);
      let cert397 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert23 cert330);
      let cert408 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert15 cert23 cert277
        cert285);
      let cert409 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert156 cert18 cert408
        (((@xarg4)).2).2);
      let cert415 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert140 cert157 cert32 (@xarg1) (@xarg2)
        cert159 cert161 cert390 cert409 cert326 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert157 cert140
        (@xarg1) (@xarg2) cert158 cert409 cert390 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert15 cert23 cert18 cert277 cert285 (((@xarg4)).2).2)) (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert156 cert18 cert31 cert18 (@xarg1) (@xarg2) cert160 cert53 cert408 (((@xarg4)).2).2
        cert325 (((@xarg4)).2).2 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15
        cert23 cert277 cert285) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert18
        (((@xarg4)).2).2)));
      let cert419 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert58 (cert273).1
        cert376);
      let cert421 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert55 (cert273).1
        cert373);
      let cert436 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert96 cert140 cert324
        cert390);
      let cert437 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert96 cert15 cert324
        cert277);
      let cert439 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert77 cert37 cert276
        cert360);
      (@_root_.Eq.trans (@xarg1 cert122) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert120
        cert122 cert167 cert288) cert327 cert328 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert120
        cert121 cert122 (@xarg1) (@xarg2) cert165 cert166 cert288 cert332 cert327 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert120 cert118 cert121 (@xarg1) (@xarg2) cert133 cert164 cert288 cert335 cert332
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert119 cert24 cert32 cert24 (@xarg1) (@xarg2) cert131
        cert132 cert280 cert287 cert334 cert287 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert119 cert22
        cert32 (@xarg1) (@xarg2) cert129 cert130 cert280 cert339 cert334 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert78 cert21 cert19 cert21 (@xarg1) (@xarg2) cert89 cert128 cert278 (((@xarg4)).1).2 cert338
        (((@xarg4)).1).2 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert78 cert80 cert19 (@xarg1) (@xarg2)
        cert81 cert88 cert278 cert341 cert338 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) (@A) cert18 cert15 (cert273).1 (cert273).2 cert277) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert80 cert83 cert19 (@xarg1) (@xarg2) cert85 cert87 cert341 cert345 cert338 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) (@A) cert79 (@A) cert82 (@xarg1) (@xarg2) cert44 cert84 (cert273).1 cert340
        (cert273).1 cert344 cert347 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert18
        cert15 (cert273).2 cert277)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert83 (@xarg1)
        (@xarg2) cert86 cert338 cert345 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        (@A) cert15 cert18 (cert273).1 cert277 (cert273).2)))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert21 (((@xarg4)).1).2)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert32
        cert22 (@xarg1) (@xarg2) cert67 cert334 cert339 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert32
        cert35 cert22 (@xarg1) (@xarg2) cert54 cert66 cert334 cert359 cert339 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert31 cert18 cert34 cert18 (@xarg1) (@xarg2) cert52 cert53 cert333 (cert273).2 cert358
        (cert273).2 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert38 cert34 (@xarg1) (@xarg2)
        cert40 cert51 cert333 cert361 cert358 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) (@A) cert21 cert15 (cert273).1 (((@xarg4)).1).2 cert277) (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert38 cert42 cert34 (@xarg1) (@xarg2) cert47 cert50 cert361 cert364 cert358 (@Checks.ev_par
        (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert37 (@A) cert41 (@xarg1) (@xarg2) cert44 cert46 (cert273).1
        cert360 (cert273).1 cert363 cert347 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        cert21 cert15 (((@xarg4)).1).2 cert277)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert34 cert42
        (@xarg1) (@xarg2) cert49 cert358 cert364 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) (@A) cert15 cert21 (cert273).1 cert277 (((@xarg4)).1).2)))) cert371) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert35 cert56 cert22 (@xarg1) (@xarg2) cert57 cert65 cert359 cert374 cert339
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert21 cert18 cert337
        (((@xarg4)).1).2 (cert273).2) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert56 cert59 cert22
        (@xarg1) (@xarg2) cert62 cert64 cert374 cert377 cert339 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R)))
        cert16 cert55 cert16 cert58 (@xarg1) (@xarg2) cert60 cert61 cert337 cert373 cert337 cert376 (@Wires.run_id (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert337) (@Wires.run_swap (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 cert18 (((@xarg4)).1).2 (cert273).2)) (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert22 cert59 (@xarg1) (@xarg2) cert63 cert339 cert377 (@Wires.run_assoc
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert18 cert21 cert337 (cert273).2
        (((@xarg4)).1).2))))))) cert388) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert118 cert141
        cert121 (@xarg1) (@xarg2) cert155 cert163 cert335 cert391 cert332 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert118 cert143 cert141 (@xarg1) (@xarg2) cert153 cert154 cert335 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert142 cert24 cert392 cert287) cert391 (@Checks.ev_par
        (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert24 cert142 cert24 (@xarg1) (@xarg2) cert152 cert132 cert334
        cert287 cert392 cert287 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert144 cert142 (@xarg1)
        (@xarg2) cert149 cert151 cert334 cert394 cert392 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert32
        cert145 cert144 (@xarg1) (@xarg2) cert146 cert148 cert334 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) cert270 cert23 cert82 cert330 cert344) cert394 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) (@xarg2) cert23 cert15 cert18 cert330 cert277 (cert273).2) (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert23 cert82 cert23 cert79 (@xarg1) (@xarg2) cert134 cert147 cert330 cert344 cert330 cert340
        cert397 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 cert18 cert277
        (cert273).2))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert142 cert144 (@xarg1) (@xarg2)
        cert150 cert392 cert394 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert23
        cert18 cert15 cert330 (cert273).2 cert277))) cert388) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert24 cert15 cert24 cert331 cert277 cert287)) (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert24 cert140 cert24 cert32 (@xarg1) (@xarg2) cert132 cert162 cert331 cert390 cert331
        cert326 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert24 cert331) cert415)))
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert122 cert121 (@xarg1) (@xarg2) cert139 cert327
        cert332 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert32 cert24 cert32 (@xarg1) (@xarg2)
        cert137 cert138 cert324 cert326 cert331 cert326 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert96
        cert24 cert24 (@xarg1) (@xarg2) cert105 cert136 cert324 cert331 cert331 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert96 cert97 cert24 (@xarg1) (@xarg2) cert98 cert104 cert324 cert419 cert331
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert18 cert21 (cert273).1
        (cert273).2 (((@xarg4)).1).2) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert99 cert24
        (@xarg1) (@xarg2) cert101 cert103 cert419 cert421 cert331 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
        (@R))) (@A) cert58 (@A) cert55 (@xarg1) (@xarg2) cert44 cert100 (cert273).1 cert376 (cert273).1 cert373 cert347
        (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert18 cert21 (cert273).2
        (((@xarg4)).1).2)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert99 (@xarg1) (@xarg2)
        cert102 cert331 cert421 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert21
        cert18 (cert273).1 (((@xarg4)).1).2 (cert273).2)))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R)))
        cert24 cert24 (@xarg1) (@xarg2) cert135 cert331 cert331 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R)))
        cert23 cert18 cert23 cert18 (@xarg1) (@xarg2) cert134 cert53 cert330 (cert273).2 cert330 (cert273).2 cert397
        cert371))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert32 cert326))))
        (@_root_.Eq.symm (@xarg1 cert122) cert328 cert327 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
        cert120 cert224 cert122 (@xarg1) (@xarg2) cert239 cert241 cert288 cert436 cert327 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert120 cert226 cert224 (@xarg1) (@xarg2) cert237 cert238 cert288
        (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert225 cert24 cert437 cert287) cert436
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert119 cert24 cert225 cert24 (@xarg1) (@xarg2) cert236
        cert132 cert280 cert287 cert437 cert287 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert119 cert227
        cert225 (@xarg1) (@xarg2) cert233 cert235 cert280 cert439 cert437 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert119 cert228 cert227 (@xarg1) (@xarg2) cert229 cert232 cert280 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert77 cert41 cert276 cert363) cert439 (@Wires.run_assoc
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert77 cert15 cert21 cert276 cert277
        (((@xarg4)).1).2) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert77 cert41 cert77 cert37 (@xarg1)
        (@xarg2) cert230 cert231 cert276 cert363 cert276 cert360 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert77 cert276) (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        cert15 cert21 cert277 (((@xarg4)).1).2))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert225
        cert227 (@xarg1) (@xarg2) cert234 cert437 cert439 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert77 cert21 cert15 cert276 (((@xarg4)).1).2 cert277))) cert388) (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert96 cert15 cert24 cert324 cert277 cert287))
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert140 cert96 cert32 (@xarg1) (@xarg2) cert240
        cert162 cert324 cert390 cert324 cert326 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert96 cert324) cert415))))))));
      cert460);
      let cert463 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert96 cert140 cert106 cert192);
      let cert464 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert96 cert15 cert106 cert72);
      let cert466 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert21 cert15 cert93 cert72);
      let cert467 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert77 cert37 cert90 cert466);
      let cert468 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert15 cert21 cert72 cert93);
      let cert485 := (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert121);
      let cert486 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert122 cert121 cert167 cert139);
      let cert487 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert121);
      let cert488 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert121 cert121 cert165 cert487);
      let cert489 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert121 cert122 cert121 cert166 cert139);
      (@IsoPair.dist_eq (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert24 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert76 cert94 cert95 cert107 (inferInstanceAs (∀ (xarg1 : (@R)),
        (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@IsometricGates (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X) (inferInstanceAs (∀ (xarg1 : (@R)), (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))))) (@IsoPair.out (@R) (inferInstanceAs (@GateSystem (@R))) cert22
        cert24 cert118 cert120 cert121 cert122 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert76 cert94 cert95 cert107 cert123 cert125 cert126 cert127 cert133 cert139 cert164 cert167
        (@IsoPair.start (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert119 cert22 cert24 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert75 cert124 cert76 cert94 cert95 cert67 cert129
        cert133 (@_root_.Eq.refl (@X cert22) cert76) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert78
        cert21 cert19 cert21 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert89
        cert128 cert91 cert93 cert92 cert93 (@_root_.Eq.refl (@X cert19) cert92) (@Wires.run_id (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert21
        cert93)) (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert118) cert133))
        (@IsoPair.start (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert96 cert24 cert32 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert95 cert106 cert95 cert107 cert75 cert135 cert105
        cert139 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert18 cert23 cert18 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert134 cert53 cert70 cert74 cert70
        cert74 cert183 cert184) (@_root_.Eq.refl (@X cert24) cert107) (@_root_.Eq.refl (@GateSystem.Gate (@R)
        (inferInstanceAs (@GateSystem (@R))) cert122 cert121) cert139)) (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert118 cert141 cert121 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem
        (@R))) (@X))) cert155 cert163 cert123 cert193 cert126 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
        cert118 cert143 cert141 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert153
        cert154 cert123 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert142 cert24 cert194
        cert95) cert193 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert24 cert142 cert24 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert152 cert132 cert75 cert95 cert194
        cert95 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert144 cert142 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert149 cert151 cert75 cert197 cert194 (@Checks.ev_seq
        (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert145 cert144 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert146 cert148 cert75 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) cert30 cert23 cert82 cert70 cert198) cert197 (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert23 cert15
        cert18 cert70 cert72 cert74) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert82 cert23
        cert79 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert134 cert147 cert70
        cert198 cert70 cert196 cert183 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert18 cert72 cert74))) (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert142 cert144 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert150 cert194 cert197 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert23 cert18 cert15 cert70 cert74
        cert72))) cert210) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert24 cert15 cert24 cert95 cert72 cert95)) (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert24 cert140 cert24 cert32 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert132 cert162 cert95 cert192 cert95 cert75 cert210 cert220))
        (@Checks.ev_via (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert122 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert167 cert242 cert125 cert127 (@Coherent.ext (@R) (inferInstanceAs
        (@GateSystem (@R))) (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert120 cert122
        cert167 cert242 cert461) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert224 cert122 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert239 cert241 cert125 cert463 cert127
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert226 cert224 (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert237 cert238 cert125 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) cert30 cert225 cert24 cert464 cert95) cert463 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert119 cert24 cert225 cert24 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert236 cert132 cert124 cert95 cert464 cert95 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert119 cert227 cert225 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem
        (@R))) (@X))) cert233 cert235 cert124 cert467 cert464 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
        cert119 cert228 cert227 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert229
        cert232 cert124 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert30 cert77 cert41 cert90 cert468)
        cert467 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert77 cert15 cert21 cert90 cert72 cert93) (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert77 cert41 cert77 cert37 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert230 cert231 cert90 cert468 cert90 cert466 (@Wires.run_id (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert77 cert90) (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert21 cert72 cert93))) (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert225 cert227 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert234 cert464 cert467 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert77 cert21 cert15 cert90 cert93
        cert72))) cert210) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert96 cert15 cert24 cert106 cert72 cert95)) (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert96 cert140 cert96 cert32 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert240 cert162 cert106 cert192 cert106 cert75 (@Wires.run_id (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert96 cert106) cert220))) (@_root_.Eq.symm cert485 cert486 cert165 (@_root_.Eq.trans cert485 cert486
        cert488 cert165 (@_root_.Eq.trans cert485 cert486 (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R)))
        cert120 cert121 cert121 cert165 cert489) cert488 (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert120
        cert121 cert122 cert121 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert165 cert166
        cert139) (@Checks.seqcongr (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert121 cert121 cert165 cert165
        cert489 cert487 (@_root_.Eq.refl cert485 cert165) (@inv_seq_self (@R) (inferInstanceAs (@GateSystem (@R)))
        cert122 cert121 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert139))) (@seq_id (@R)
        (inferInstanceAs (@GateSystem (@R))) cert120 cert121 (inferInstanceAs (@Coherent (@R) (inferInstanceAs
        (@GateSystem (@R))))) cert165)))))))

theorem delta_atom (x : X A) (p : Particle X A) :
    delta (atom x) p = dist (x ⊠ p.bg) p.body := by
  dsimp +instances only [delta, atom, wakeG]
  exact (
      let cert9 := (@GateSystem.unitR (@R) (inferInstanceAs (@GateSystem (@R))));
      let cert10 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert9);
      let cert18 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert19 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert18);
      let cert20 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18);
      let cert26 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))));
      let cert30 := (@Wiring.vac (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert26);
      let cert31 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert26 (@A) cert9 (@x) cert30);
      let cert33 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert34 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert26 cert10 cert18 cert31 cert33);
      let cert36 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert9);
      let cert38 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert9);
      let cert39 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert38);
      let cert41 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18 cert9);
      let cert42 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert18);
      let cert43 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert42);
      let cert46 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
      let cert48 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert9);
      let cert49 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert38 (@A) cert42 cert46 cert48);
      let cert51 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert9 cert18);
      let cert52 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert43 cert51);
      let cert53 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert43 cert19 cert49 cert52);
      let cert54 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert39 cert19 cert41 cert53);
      let cert56 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert57 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert26 cert20 cert9 cert56 cert30);
      let cert58 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert26 cert36 cert19 cert54 cert57);
      let cert59 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert26 (@A) cert18 (@x) cert33);
      let cert70 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert20);
      let cert71 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert20);
      let cert72 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert19);
      let cert74 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert26 cert36 cert20 cert57 cert59);
      let cert76 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert26 cert20 cert19 cert56 cert34);
      let cert77 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert9);
      let cert78 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert9 (@A) cert9 cert46 cert77);
      let cert79 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert18);
      let cert80 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert18 cert10 cert18 cert78 cert79);
      let cert81 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert19 cert80);
      let cert82 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert19 cert19 cert54 cert81);
      let cert83 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert20);
      let cert84 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert20 cert19 cert20 cert82 cert83);
      let cert85 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18 (@A) cert18 cert46 cert79);
      let cert86 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert20 cert85);
      let cert87 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert20 cert20 cert83 cert86);
      let cert88 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert19);
      let cert89 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert19 cert20 cert19 cert87 cert88);
      let cert91 := (@GateSystem.rightG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
      let cert92 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert18 (@A) cert18 cert91 cert79);
      let cert93 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert10 (@A) cert91);
      let cert94 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18 cert10 cert18 cert93 cert79);
      let cert95 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert20 cert20 cert19 cert92 cert94);
      let cert96 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert70 cert72 cert84 cert95);
      let cert97 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert72 cert72 cert89);
      let cert98 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert72 cert72 cert96 cert97);
      let cert102 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) (@A) (@x));
      let cert105 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert18 cert33);
      let cert121 := (@Wires.run_right (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) (@A) (@x));
      let cert125 := (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18 cert10 cert18 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert93 cert79 (@x) cert33 cert31 cert33
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert10 (@A) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert91 cert31 (@x) cert121) cert105);
      let cert128 := (@GateSystem.rightG (@R) (inferInstanceAs (@GateSystem (@R))) cert20);
      let cert129 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert20 cert20 cert19 cert128
        cert94);
      let cert249 := (@fun (xarg1 : (∀ (xarg1 : (@R)), (Sort 1))) => let cert146 := (@_root_.Prod (@xarg1 (@A)) (@xarg1
        cert18));
      let cert148 := (@_root_.Prod cert146 (@_root_.PUnit));
      let cert149 := (@_root_.Prod cert148 cert146);
      let cert248 := (@fun (xarg2 : (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1))) => let cert153 :=
        (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
      let cert160 := (@Wiring.vac (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153);
      let cert174 := (@fun (xarg4 : cert146) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153
        (@A) cert18 ((@xarg4)).1 ((@xarg4)).2));
      (@fun (xarg3 : (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2))) => let cert181 :=
        (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A))
        (@xarg1 cert18) (@fun (xarg4 : (@xarg1 (@A))) => (@xarg4)) (@fun (xarg4 : (@xarg1 cert18)) => (@xarg4))
        (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@A)) (@Checks.richLeaf
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert18));
      (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert72 (@xarg1) (@xarg2) (@xarg3) cert149 (@fun
        (xarg4 : cert149) => let cert156 := ((((@xarg4)).1).1).1;
      let cert157 := ((((@xarg4)).1).1).2;
      let cert158 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 (@A) cert18 cert156
        cert157);
      let cert161 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 cert20 cert9 cert158
        cert160);
      let cert165 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 (@A) cert18
        (((@xarg4)).2).1 (((@xarg4)).2).2);
      let cert166 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 cert36 cert20 cert161
        cert165);
      cert166) cert98 cert129 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert20 (@xarg1) (@xarg2)
        (@xarg3) cert148 cert146 (@fun (xarg4 : cert148) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) cert153 cert20 cert9 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 (@A)
        cert18 (((@xarg4)).1).1 (((@xarg4)).1).2) cert160)) cert174 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem
        (@R))) cert20 cert9 (@xarg1) (@xarg2) (@xarg3) cert146 (@_root_.PUnit) cert174 (@fun (xarg4 : (@_root_.PUnit)) =>
        cert160) cert181 (@Checks.richVac (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3))) cert181)
        (@fun (xarg4 : cert149) => let cert156 := ((((@xarg4)).1).1).1;
      let cert157 := ((((@xarg4)).1).1).2;
      let cert158 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 (@A) cert18 cert156
        cert157);
      let cert161 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 cert20 cert9 cert158
        cert160);
      let cert165 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 (@A) cert18
        (((@xarg4)).2).1 (((@xarg4)).2).2);
      let cert166 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 cert36 cert20 cert161
        cert165);
      let cert190 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 (@A) cert9 (((@xarg4)).2).1
        cert160);
      let cert191 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 cert10 cert18 cert190
        (((@xarg4)).2).2);
      let cert192 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 cert20 cert19 cert158
        cert191);
      let cert193 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 cert71 cert72 cert129
        cert166);
      let cert195 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 (@A) cert9 cert156 cert160);
      let cert196 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 cert10 cert18 cert195
        cert157);
      let cert199 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 cert18 cert9 cert157
        cert160);
      let cert200 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 (@A) cert38 cert156
        cert199);
      let cert203 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 cert9 cert18 cert160
        cert157);
      let cert204 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 (@A) cert42 cert156
        cert203);
      let cert206 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert156);
      let cert217 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert18 cert157);
      let cert229 := (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18 cert10 cert18 (@xarg1)
        (@xarg2) cert93 cert79 (((@xarg4)).2).1 (((@xarg4)).2).2 cert190 (((@xarg4)).2).2 (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert10 (@A) (@xarg1) (@xarg2) cert91 cert190 (((@xarg4)).2).1
        (@Wires.run_right (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (((@xarg4)).2).1))
        (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert18 (((@xarg4)).2).2));
      (@_root_.Eq.trans (@xarg1 cert72) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert153 cert71
        cert72 cert98 cert166) cert192 cert193 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert72
        cert72 (@xarg1) (@xarg2) cert96 cert97 cert166 cert192 cert192 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert71 cert70 cert72 (@xarg1) (@xarg2) cert84 cert95 cert166 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert153 cert19 cert20 cert196 cert165) cert192 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert36 cert20 cert19 cert20 (@xarg1) (@xarg2) cert82 cert83 cert161 cert165 cert196 cert165
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert19 cert19 (@xarg1) (@xarg2) cert54 cert81
        cert161 cert196 cert196 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert39 cert19 (@xarg1)
        (@xarg2) cert41 cert53 cert161 cert200 cert196 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) (@A) cert18 cert9 cert156 cert157 cert160) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert39 cert43 cert19 (@xarg1) (@xarg2) cert49 cert52 cert200 cert204 cert196 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) (@A) cert38 (@A) cert42 (@xarg1) (@xarg2) cert46 cert48 cert156 cert199
        cert156 cert203 cert206 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert18 cert9
        cert157 cert160)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert43 (@xarg1) (@xarg2)
        cert51 cert196 cert204 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert9
        cert18 cert156 cert160 cert157)))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert19
        (@xarg1) (@xarg2) cert80 cert196 cert196 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert18
        cert10 cert18 (@xarg1) (@xarg2) cert78 cert79 cert195 cert157 cert195 cert157 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) (@A) cert9 (@A) cert9 (@xarg1) (@xarg2) cert46 cert77 cert156 cert160
        cert156 cert160 cert206 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert9
        cert160)) cert217))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert20 cert165))
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert20 cert20 cert19 (@xarg1) (@xarg2) cert92
        cert94 cert196 cert165 cert158 cert191 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert18
        (@A) cert18 (@xarg1) (@xarg2) cert91 cert79 cert195 cert157 cert156 cert157 (@Wires.run_right (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert156) cert217) cert229)) (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert72 cert72 (@xarg1) (@xarg2) cert89 cert192 cert192 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert20 cert19 cert20 cert19 (@xarg1) (@xarg2) cert87 cert88 cert158 cert191
        cert158 cert191 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert20 cert20 (@xarg1) (@xarg2)
        cert83 cert86 cert158 cert158 cert158 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        cert20 cert158) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert20 (@xarg1) (@xarg2) cert85
        cert158 cert158 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18 (@A) cert18 (@xarg1)
        (@xarg2) cert46 cert79 cert156 cert157 cert156 cert157 cert206 cert217))) (@Wires.run_id (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 cert191)))) (@_root_.Eq.symm (@xarg1 cert72) cert193 cert192
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert20 cert20 cert19 (@xarg1) (@xarg2) cert128
        cert94 cert161 cert165 cert158 cert191 (@Wires.run_right (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert20 cert158) cert229)))))));
      cert248);
      let cert254 := (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert72);
      let cert255 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert72 cert72 cert98 cert89);
      let cert256 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert72);
      let cert257 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert72 cert72 cert96 cert256);
      let cert258 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert72 cert72 cert72 cert97 cert89);
      (@IsoPair.dist_eq (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert20 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert34 cert58 cert59 cert56 (inferInstanceAs (∀ (xarg1 : (@R)),
        (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@IsometricGates (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X) (inferInstanceAs (∀ (xarg1 : (@R)), (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))))) (@IsoPair.out (@R) (inferInstanceAs (@GateSystem (@R))) cert19
        cert20 cert70 cert71 cert72 cert72 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert34 cert58 cert59 cert56 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert26 cert19 cert20
        cert34 cert59) cert74 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert26 cert20 cert19 cert59
        cert34) cert76 cert84 cert89 cert95 cert98 (@IsoPair.start (@R) (inferInstanceAs (@GateSystem (@R))) cert19
        cert36 cert19 cert20 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert34 cert57
        cert34 cert58 cert59 cert80 cert54 cert84 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert18
        cert10 cert18 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert78 cert79 cert31
        cert33 cert31 cert33 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert9 (@A) cert9 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert46 cert77 (@x) cert30 (@x) cert30
        cert102 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert9 cert30)) cert105) (@_root_.Eq.refl (@X cert19) cert58)
        (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert70) cert84))
        (@IsoPair.start (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert20 cert20 cert19 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert59 cert56 cert59 cert56 cert34 cert85 cert83 cert89
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18 (@A) cert18 (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert46 cert79 (@x) cert33 (@x) cert33 cert102 cert105)
        (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert20 cert56) (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem
        (@R))) cert72 cert72) cert89)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert20 cert20
        cert19 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert92 cert94 cert34 cert59
        cert59 cert34 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert18 (@A) cert18 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert91 cert79 cert31 cert33 (@x) cert33
        cert121 cert105) cert125) (@Checks.ev_via (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert72 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert98 cert129 cert74 cert76
        (@Coherent.ext (@R) (inferInstanceAs (@GateSystem (@R))) (inferInstanceAs (@Coherent (@R) (inferInstanceAs
        (@GateSystem (@R))))) cert71 cert72 cert98 cert129 cert249) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
        (@R))) cert36 cert20 cert20 cert19 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert128 cert94 cert57 cert59 cert56 cert34 (@Wires.run_right (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert20 cert56) cert125))
        (@_root_.Eq.symm cert254 cert255 cert96 (@_root_.Eq.trans cert254 cert255 cert257 cert96 (@_root_.Eq.trans
        cert254 cert255 (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert72 cert72 cert96 cert258)
        cert257 (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert72 cert72 cert72 (inferInstanceAs
        (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert96 cert97 cert89) (@Checks.seqcongr (@R)
        (inferInstanceAs (@GateSystem (@R))) cert71 cert72 cert72 cert96 cert96 cert258 cert256 (@_root_.Eq.refl cert254
        cert96) (@inv_seq_self (@R) (inferInstanceAs (@GateSystem (@R))) cert72 cert72 (inferInstanceAs (@Coherent (@R)
        (inferInstanceAs (@GateSystem (@R))))) cert89))) (@seq_id (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert72
        (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert96))))))

@[simp] theorem delta_atom_atom (x y : X A) :
    delta (atom x) (atom y) = dist x y := by
  rw [delta_atom]
  exact dist_pack_right ..

theorem delta_act (g : A ⇝ B) (p q : Particle X A) :
    delta (p.act g) (q.act g) = delta p q := by
  dsimp +instances only [delta, act, wakeG]
  exact (
      let cert16 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert17 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert16);
      let cert19 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert20 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert19);
      let cert21 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert16);
      let cert22 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19);
      let cert28 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))));
      let cert35 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert16);
      let cert36 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert16 (@B) cert16 (@g) cert35);
      let cert38 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert39 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert21 cert17 cert36 cert38);
      let cert41 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert42 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert17 cert19 cert39 cert41);
      let cert43 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert19);
      let cert44 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert43 cert16);
      let cert46 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert16);
      let cert47 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert46);
      let cert49 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert19 cert16);
      let cert50 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert19);
      let cert51 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert50);
      let cert52 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@B));
      let cert54 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert16);
      let cert55 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert46 (@B) cert50 cert52 cert54);
      let cert57 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert16 cert19);
      let cert58 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert51 cert57);
      let cert59 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert47 cert51 cert20 cert55 cert58);
      let cert60 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert47 cert20 cert49 cert59);
      let cert61 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert19);
      let cert62 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert19);
      let cert63 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert19 (@B) cert19 (@g) cert62);
      let cert64 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert65 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert61 cert43 cert63 cert64);
      let cert66 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert67 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert43 cert16 cert65 cert66);
      let cert68 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert44 cert20 cert60 cert67);
      let cert69 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert21 cert19 cert38 cert41);
      let cert70 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert61 cert16);
      let cert71 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert46);
      let cert72 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert19 cert16);
      let cert73 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert50);
      let cert74 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
      let cert75 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert46 (@A) cert50 cert74 cert54);
      let cert76 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert16 cert19);
      let cert77 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert73 cert76);
      let cert78 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert73 cert22 cert75 cert77);
      let cert79 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert71 cert22 cert72 cert78);
      let cert80 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert61 cert16 cert64 cert66);
      let cert81 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert70 cert22 cert79 cert80);
      let cert92 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert22);
      let cert93 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert22);
      let cert94 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert22 cert22 cert69 cert69);
      let cert95 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert70 cert22 cert80 cert69);
      let cert97 := (@GateSystem.unitR (@R) (inferInstanceAs (@GateSystem (@R))));
      let cert98 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert97);
      let cert99 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert98);
      let cert100 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert99);
      let cert101 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert100);
      let cert102 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert61 cert99);
      let cert103 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert98);
      let cert104 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert97);
      let cert106 := (@GateSystem.rightG (@R) (inferInstanceAs (@GateSystem (@R))) cert93);
      let cert107 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert104 cert93 cert106);
      let cert108 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert22 cert97);
      let cert109 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert104 cert103 cert107 cert108);
      let cert110 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert61 cert16 cert98);
      let cert111 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert103 cert102 cert109 cert110);
      let cert112 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert19 cert99);
      let cert113 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert102 cert101 cert111 cert112);
      let cert114 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert98);
      let cert115 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert114);
      let cert116 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert115);
      let cert117 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert46 cert98);
      let cert118 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert16 cert98);
      let cert119 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert117 cert100 cert118);
      let cert120 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert50 cert98);
      let cert121 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert98);
      let cert122 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert46 cert98 cert50 cert98 cert54
        cert121);
      let cert123 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert19 cert98);
      let cert124 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert117 cert120 cert115 cert122 cert123);
      let cert125 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert100 cert117 cert115 cert119 cert124);
      let cert126 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert100 (@A) cert115 cert74 cert125);
      let cert127 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert97);
      let cert128 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert98);
      let cert129 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert98);
      let cert130 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert129);
      let cert131 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert114);
      let cert132 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert114);
      let cert133 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert132);
      let cert134 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert116);
      let cert135 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert16 cert114);
      let cert136 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert131 cert116 cert135);
      let cert137 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 (@A));
      let cert138 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert137 cert114);
      let cert139 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert16);
      let cert140 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert114);
      let cert141 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert114 cert137 cert114 cert139
        cert140);
      let cert142 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 (@A) cert114);
      let cert143 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert131 cert138 cert133 cert141 cert142);
      let cert144 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert131 cert133 cert136 cert143);
      let cert145 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert116 cert133 cert134 cert144);
      let cert146 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert16 cert35);
      let cert147 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert132);
      let cert148 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert132 cert16 cert132 cert146
        cert147);
      let cert149 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert133 cert133 cert145 cert148);
      let cert150 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert138 cert133 cert142);
      let cert151 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 (@A));
      let cert152 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert137 cert114 cert21 cert114 cert151
        cert140);
      let cert153 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert133 cert138 cert131 cert150 cert152);
      let cert154 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert133 cert131 cert149 cert153);
      let cert155 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert98);
      let cert156 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert128 cert131 cert155);
      let cert157 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert21);
      let cert158 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert157 cert98);
      let cert159 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19);
      let cert160 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert98 cert157 cert98 cert159
        cert121);
      let cert161 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert21 cert98);
      let cert162 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert128 cert158 cert130 cert160 cert161);
      let cert163 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert131 cert128 cert130 cert156 cert162);
      let cert164 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert131 cert130 cert154 cert163);
      let cert165 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert19 cert62);
      let cert166 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert129);
      let cert167 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert129 cert19 cert129 cert165
        cert166);
      let cert168 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert130 cert130 cert164 cert167);
      let cert169 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert158 cert130 cert161);
      let cert170 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert21);
      let cert171 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert157 cert98 cert22 cert98 cert170
        cert121);
      let cert172 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert130 cert158 cert128 cert169 cert171);
      let cert173 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert130 cert128 cert168 cert172);
      let cert174 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert22 cert97);
      let cert175 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert127 cert128 cert174);
      let cert176 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert22);
      let cert177 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert97);
      let cert178 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert97 cert92 cert97 cert176
        cert177);
      let cert179 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert127 cert127 cert128 cert178 cert174);
      let cert180 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert128 cert127 cert128 cert175 cert179);
      let cert181 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert128 cert128 cert173 cert180);
      let cert182 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert22);
      let cert183 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert98 cert22 cert98 cert182
        cert121);
      let cert184 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert128 cert128 cert181 cert183);
      let cert185 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert128 cert127 cert127 cert175 cert178);
      let cert186 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert128 cert127 cert184 cert185);
      let cert187 := (@GateSystem.rightG (@R) (inferInstanceAs (@GateSystem (@R))) cert92);
      let cert188 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert127 cert92 cert186 cert187);
      let cert189 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert101 cert116 cert92 cert126 cert188);
      let cert190 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert101 cert92 cert113 cert189);
      let cert191 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert21);
      let cert192 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert21 cert19 cert191
        cert62);
      let cert193 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert22 cert192);
      let cert194 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert22 cert22 cert79 cert193);
      let cert195 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert22 cert22 cert22 cert194
        cert182);
      let cert196 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert92);
      let cert197 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92 cert92 cert190 cert196);
      let cert198 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92 cert195);
      let cert199 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92 cert93 cert197 cert198);
      let cert201 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert17 cert19 cert36
        cert62);
      let cert202 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert61 cert16 cert43 cert16 cert63
        cert35);
      let cert203 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert44 cert20 cert202 cert60);
      let cert209 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert19 cert41);
      let cert218 := (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92);
      let cert219 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert20 cert201);
      let cert220 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert20 cert22 cert203 cert219);
      let cert221 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert22 cert22 cert22 cert220
        cert182);
      let cert222 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert115);
      let cert223 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert100);
      let cert226 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert101 cert223 cert113
        (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert100 (@B) cert100 (@g) (@GateSystem.idG (@R)
        (inferInstanceAs (@GateSystem (@R))) cert100)));
      let cert227 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert114);
      let cert228 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert98);
      let cert229 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert98);
      let cert230 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert43 cert98);
      let cert231 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert230);
      let cert232 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert43 cert99);
      let cert233 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert99);
      let cert234 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert233);
      let cert235 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert223);
      let cert236 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert19 cert99);
      let cert237 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert232 cert223 cert236);
      let cert238 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 (@B));
      let cert239 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert238 cert99);
      let cert240 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert19);
      let cert241 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert99);
      let cert242 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert43 cert99 cert238 cert99 cert240
        cert241);
      let cert243 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 (@B) cert99);
      let cert244 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert232 cert239 cert234 cert242 cert243);
      let cert245 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert232 cert234 cert237 cert244);
      let cert246 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert223 cert234 cert235 cert245);
      let cert247 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert233);
      let cert248 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert233 cert19 cert233 cert62
        cert247);
      let cert249 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert234 cert234 cert246 cert248);
      let cert250 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert239 cert234 cert243);
      let cert251 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 (@B));
      let cert252 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert238 cert99 cert43 cert99 cert251
        cert241);
      let cert253 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert234 cert239 cert232 cert250 cert252);
      let cert254 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert234 cert232 cert249 cert253);
      let cert255 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert43 cert16 cert98);
      let cert256 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert229 cert232 cert255);
      let cert257 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert43);
      let cert258 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert257 cert98);
      let cert259 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert43 cert16);
      let cert260 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert98 cert257 cert98 cert259
        cert121);
      let cert261 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert43 cert98);
      let cert262 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert229 cert258 cert231 cert260 cert261);
      let cert263 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert232 cert229 cert231 cert256 cert262);
      let cert264 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert232 cert231 cert254 cert263);
      let cert265 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert230);
      let cert266 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert230 cert16 cert230 cert35
        cert265);
      let cert267 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert231 cert231 cert264 cert266);
      let cert268 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert258 cert231 cert261);
      let cert269 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert43);
      let cert270 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert257 cert98 cert44 cert98 cert269
        cert121);
      let cert271 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert231 cert258 cert229 cert268 cert270);
      let cert272 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert231 cert229 cert267 cert271);
      let cert273 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert98 cert20 cert98 cert60
        cert121);
      let cert274 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert229 cert228 cert272 cert273);
      let cert275 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert19 cert98);
      let cert276 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert228 cert227 cert274 cert275);
      let cert277 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert16 cert114);
      let cert278 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert227 cert222 cert276 cert277);
      let cert279 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert222 cert226 cert278);
      let cert280 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) (@g));
      let cert283 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert222 cert116 cert279
        (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert115 (@A) cert115 cert280 (@GateSystem.idG
        (@R) (inferInstanceAs (@GateSystem (@R))) cert115)));
      let cert284 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116 cert92 cert283 cert188);
      let cert285 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert16 (@A) cert16 cert280 cert146);
      let cert286 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert19 cert21 cert19 cert285
        cert165);
      let cert287 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert20 cert22 cert203 cert286);
      let cert288 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert22 cert22 cert22 cert287
        cert182);
      let cert295 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert17 cert36);
      let cert312 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116 cert127 cert283 cert186);
      let cert314 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116 cert128 cert283 cert173);
      let cert320 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert228 cert226 cert274);
      let cert321 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert229 cert226 cert272);
      let cert322 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert232 cert226 cert254);
      let cert327 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert223 cert226 cert235);
      let cert348 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert227 cert226 cert276);
      let cert349 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116 cert131 cert283 cert154);
      let cert353 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116 cert116 cert283 cert134);
      let cert380 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert100 (@B) cert115 cert52 cert125);
      let cert382 := (∀ (xarg1 : (@R)), (Sort 1));
      let cert576 := (@fun (xarg1 : cert382) => let cert384 := (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1));
      let cert395 := (@_root_.Prod (@xarg1 (@A)) (@xarg1 cert16));
      let cert396 := (@_root_.Prod cert395 (@xarg1 cert19));
      let cert398 := (@_root_.Prod cert396 (@_root_.PUnit));
      let cert399 := (@_root_.Prod (@xarg1 cert16) cert398);
      let cert400 := (@_root_.Prod (@xarg1 cert19) cert399);
      let cert401 := (@_root_.Prod (@xarg1 (@B)) cert400);
      let cert440 := (@fun (xarg4 : (@xarg1 cert19)) => (@xarg4));
      let cert451 := (@fun (xarg4 : (@xarg1 cert16)) => (@xarg4));
      let cert467 := (@fun (xarg4 : (@xarg1 (@A))) => (@xarg4));
      let cert575 := (@fun (xarg2 : cert384) => let cert387 := (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2));
      let cert405 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
      let cert420 := (@Wiring.vac (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405);
      let cert463 := (@fun (xarg4 : cert396) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405
        cert21 cert19 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@A) cert16
        (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2));
      (@fun (xarg3 : cert387) => let cert450 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) (@xarg3) cert19);
      let cert460 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert16);
      let cert468 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@A));
      let cert470 := (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 (@xarg1) (@xarg2) (@xarg3)
        cert395 (@xarg1 cert19) (@fun (xarg4 : cert395) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) cert405 (@A) cert16 ((@xarg4)).1 ((@xarg4)).2)) cert440 (@Checks.richPair (@R) (inferInstanceAs
        (@GateSystem (@R))) (@A) cert16 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert16) cert467 cert451 cert468
        cert460) cert450);
      (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert222 (@xarg1) (@xarg2) (@xarg3) cert401 (@fun
        (xarg4 : cert401) => let cert410 := ((((@xarg4)).2).2).1;
      let cert412 := (((((@xarg4)).2).2).2).1;
      let cert421 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert22 cert97 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert21 cert19 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert405 (@A) cert16 ((cert412).1).1 ((cert412).1).2) (cert412).2) cert420);
      let cert422 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert16 cert98 cert410
        cert421);
      let cert423 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert19 cert99
        (((@xarg4)).2).1 cert422);
      let cert424 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@B) cert100 ((@xarg4)).1
        cert423);
      cert424) cert278 cert380 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert100 (@xarg1) (@xarg2)
        (@xarg3) (@xarg1 (@B)) cert400 (@fun (xarg4 : (@xarg1 (@B))) => (@xarg4)) (@fun (xarg4 : cert400) => let cert410
        := ((((@xarg4)).2).2).1;
      (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert19 cert99 ((@xarg4)).1 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert16 cert98 (((@xarg4)).2).1 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert22 cert97 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert405 cert21 cert19 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) cert405 (@A) cert16 ((cert410).1).1 ((cert410).1).2) (cert410).2) cert420)))) (@Checks.richLeaf (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@B)) (@Checks.richPair (@R) (inferInstanceAs
        (@GateSystem (@R))) cert19 cert99 (@xarg1) (@xarg2) (@xarg3) (@xarg1 cert19) cert399 cert440 (@fun (xarg4 :
        cert399) => let cert441 := ((((@xarg4)).2).1).1;
      let cert445 := ((((@xarg4)).2).1).2;
      (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert16 cert98 ((@xarg4)).1 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert22 cert97 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert405 cert21 cert19 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) cert405 (@A) cert16 (cert441).1 (cert441).2) cert445) cert420))) cert450 (@Checks.richPair (@R)
        (inferInstanceAs (@GateSystem (@R))) cert16 cert98 (@xarg1) (@xarg2) (@xarg3) (@xarg1 cert16) cert398 cert451
        (@fun (xarg4 : cert398) => let cert453 := ((((@xarg4)).1).1).1;
      let cert454 := ((((@xarg4)).1).1).2;
      (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert22 cert97 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert21 cert19 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert405 (@A) cert16 cert453 cert454) (((@xarg4)).1).2) cert420)) cert460
        (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert97 (@xarg1) (@xarg2) (@xarg3) cert396
        (@_root_.PUnit) cert463 (@fun (xarg4 : (@_root_.PUnit)) => cert420) cert470 (@Checks.richVac (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3)))))) (@fun (xarg4 : cert401) => let cert410 :=
        ((((@xarg4)).2).2).1;
      let cert412 := (((((@xarg4)).2).2).2).1;
      let cert421 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert22 cert97 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert21 cert19 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert405 (@A) cert16 ((cert412).1).1 ((cert412).1).2) (cert412).2) cert420);
      let cert422 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert16 cert98 cert410
        cert421);
      let cert423 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert19 cert99
        (((@xarg4)).2).1 cert422);
      let cert424 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@B) cert100 ((@xarg4)).1
        cert423);
      let cert480 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert19 cert98
        (((@xarg4)).2).1 cert421);
      let cert481 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert16 cert114 cert410
        cert480);
      let cert482 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@B) cert115 ((@xarg4)).1
        cert481);
      let cert483 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert223 cert222 cert380
        cert424);
      let cert485 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@B) cert16 ((@xarg4)).1
        cert410);
      let cert486 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert17 cert114 cert485
        cert480);
      let cert487 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert17 cert19 cert485
        (((@xarg4)).2).1);
      let cert488 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert20 cert98 cert487
        cert421);
      let cert489 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@B) cert19 ((@xarg4)).1
        (((@xarg4)).2).1);
      let cert490 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert43 cert16 cert489
        cert410);
      let cert491 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert44 cert98 cert490
        cert421);
      let cert492 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert43 cert98 cert489
        cert421);
      let cert493 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert16 cert230 cert410
        cert492);
      let cert494 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert43 cert99 cert489
        cert422);
      let cert495 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@B) cert99 ((@xarg4)).1
        cert422);
      let cert496 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert19 cert233
        (((@xarg4)).2).1 cert495);
      let cert503 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert19 (@B)
        (((@xarg4)).2).1 ((@xarg4)).1);
      let cert504 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert238 cert99 cert503
        cert422);
      let cert508 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert99 cert422);
      let cert510 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 (@B) cert99
        (((@xarg4)).2).1 ((@xarg4)).1 cert422);
      let cert525 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert16 cert43 cert410
        cert489);
      let cert526 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert257 cert98 cert525
        cert421);
      let cert528 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert98 cert421);
      let cert530 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert43 cert98
        cert410 cert489 cert421);
      let cert543 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert19 cert16
        (((@xarg4)).2).1 cert410);
      let cert544 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@B) cert46 ((@xarg4)).1
        cert543);
      let cert546 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert16 cert19 cert410
        (((@xarg4)).2).1);
      let cert547 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@B) cert50 ((@xarg4)).1
        cert546);
      let cert548 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) ((@xarg4)).1);
      let cert549 := (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 cert16
        (((@xarg4)).2).1 cert410);
      let cert561 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert46 cert98 cert543
        cert421);
      (@_root_.Eq.trans (@xarg1 cert222) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert223
        cert222 cert278 cert424) cert482 cert483 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223
        cert227 cert222 (@xarg1) (@xarg2) cert276 cert277 cert424 cert486 cert482 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert223 cert228 cert227 (@xarg1) (@xarg2) cert274 cert275 cert424 cert488 cert486
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert229 cert228 (@xarg1) (@xarg2) cert272
        cert273 cert424 cert491 cert488 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert231 cert229
        (@xarg1) (@xarg2) cert267 cert271 cert424 cert493 cert491 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert223 cert231 cert231 (@xarg1) (@xarg2) cert264 cert266 cert424 cert493 cert493 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert223 cert232 cert231 (@xarg1) (@xarg2) cert254 cert263 cert424 cert494
        cert493 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert234 cert232 (@xarg1) (@xarg2)
        cert249 cert253 cert424 cert496 cert494 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert223 cert234
        cert234 (@xarg1) (@xarg2) cert246 cert248 cert424 cert496 cert496 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert223 cert223 cert234 (@xarg1) (@xarg2) cert235 cert245 cert424 cert424 cert496
        (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert223 cert424) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert223 cert232 cert234 (@xarg1) (@xarg2) cert237 cert244 cert424 cert494
        cert496 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert232 cert223 (@xarg1) (@xarg2) cert236
        cert494 cert424 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) cert19 cert99
        ((@xarg4)).1 (((@xarg4)).2).1 cert422)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert232 cert239
        cert234 (@xarg1) (@xarg2) cert242 cert243 cert494 cert504 cert496 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert43 cert99 cert238 cert99 (@xarg1) (@xarg2) cert240 cert241 cert489 cert422 cert503
        cert422 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) cert19 ((@xarg4)).1
        (((@xarg4)).2).1) cert508) cert510))) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert233
        cert19 cert233 (@xarg1) (@xarg2) cert62 cert247 (((@xarg4)).2).1 cert495 (((@xarg4)).2).1 cert495 (@Wires.run_id
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 (((@xarg4)).2).1) (@Wires.run_id (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert233 cert495))) (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert234 cert239 cert232 (@xarg1) (@xarg2) cert250 cert252 cert496 cert504 cert494
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert239 cert234 (@xarg1) (@xarg2) cert243 cert504
        cert496 cert510) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert238 cert99 cert43 cert99 (@xarg1)
        (@xarg2) cert251 cert241 cert503 cert422 cert489 cert422 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) (@xarg2) cert19 (@B) (((@xarg4)).2).1 ((@xarg4)).1) cert508))) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert232 cert229 cert231 (@xarg1) (@xarg2) cert256 cert262 cert494 cert491
        cert493 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert229 cert232 (@xarg1) (@xarg2) cert255
        cert491 cert494 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert43 cert16
        cert98 cert489 cert410 cert421)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert229 cert258
        cert231 (@xarg1) (@xarg2) cert260 cert261 cert491 cert526 cert493 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert44 cert98 cert257 cert98 (@xarg1) (@xarg2) cert259 cert121 cert490 cert421 cert525
        cert421 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert43 cert16 cert489
        cert410) cert528) cert530))) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert230 cert16
        cert230 (@xarg1) (@xarg2) cert35 cert265 cert410 cert492 cert410 cert492 (@Wires.run_id (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert410) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert230 cert492))) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert231 cert258
        cert229 (@xarg1) (@xarg2) cert268 cert270 cert493 cert526 cert491 (@Checks.ev_inv (@R) (inferInstanceAs
        (@GateSystem (@R))) cert258 cert231 (@xarg1) (@xarg2) cert261 cert526 cert493 cert530) (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert257 cert98 cert44 cert98 (@xarg1) (@xarg2) cert269 cert121 cert525
        cert421 cert490 cert421 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16
        cert43 cert410 cert489) cert528))) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert98 cert20
        cert98 (@xarg1) (@xarg2) cert60 cert121 cert490 cert421 cert487 cert421 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert44 cert47 cert20 (@xarg1) (@xarg2) cert49 cert59 cert490 cert544 cert487
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) cert19 cert16 ((@xarg4)).1
        (((@xarg4)).2).1 cert410) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert47 cert51 cert20 (@xarg1)
        (@xarg2) cert55 cert58 cert544 cert547 cert487 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@B)
        cert46 (@B) cert50 (@xarg1) (@xarg2) cert52 cert54 ((@xarg4)).1 cert543 ((@xarg4)).1 cert546 cert548 cert549)
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert51 (@xarg1) (@xarg2) cert57 cert487 cert547
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) cert16 cert19 ((@xarg4)).1
        cert410 (((@xarg4)).2).1)))) cert528)) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert17 cert19 cert98 cert485 (((@xarg4)).2).1 cert421)) (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) cert16 cert114 ((@xarg4)).1 cert410 cert480)) (@_root_.Eq.symm (@xarg1
        cert222) cert483 cert482 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert100 (@B) cert115
        (@xarg1) (@xarg2) cert52 cert125 ((@xarg4)).1 cert423 ((@xarg4)).1 cert481 cert548 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert100 cert117 cert115 (@xarg1) (@xarg2) cert119 cert124 cert423 cert561
        cert481 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert117 cert100 (@xarg1) (@xarg2) cert118
        cert561 cert423 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 cert16
        cert98 (((@xarg4)).2).1 cert410 cert421)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert117
        cert120 cert115 (@xarg1) (@xarg2) cert122 cert123 cert561 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) cert405 cert50 cert98 cert546 cert421) cert481 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R)))
        cert46 cert98 cert50 cert98 (@xarg1) (@xarg2) cert54 cert121 cert543 cert421 cert546 cert421 cert549 cert528)
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert19 cert98 cert410
        (((@xarg4)).2).1 cert421))))))))));
      cert575);
      let cert590 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert93);
      let cert746 := (@fun (xarg1 : cert382) => let cert384 := (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1));
      let cert591 := (@_root_.Prod (@xarg1 (@A)) (@xarg1 cert19));
      let cert592 := (@_root_.Prod cert591 (@xarg1 cert16));
      let cert395 := (@_root_.Prod (@xarg1 (@A)) (@xarg1 cert16));
      let cert396 := (@_root_.Prod cert395 (@xarg1 cert19));
      let cert593 := (@_root_.Prod cert592 cert396);
      let cert451 := (@fun (xarg4 : (@xarg1 cert16)) => (@xarg4));
      let cert467 := (@fun (xarg4 : (@xarg1 (@A))) => (@xarg4));
      let cert440 := (@fun (xarg4 : (@xarg1 cert19)) => (@xarg4));
      let cert745 := (@fun (xarg2 : cert384) => let cert387 := (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2));
      let cert405 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
      let cert463 := (@fun (xarg4 : cert396) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405
        cert21 cert19 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@A) cert16
        (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2));
      let cert420 := (@Wiring.vac (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405);
      let cert703 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert97 cert420);
      (@fun (xarg3 : cert387) => let cert468 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) (@xarg3) (@A));
      let cert450 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert19);
      let cert460 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert16);
      let cert470 := (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 (@xarg1) (@xarg2) (@xarg3)
        cert395 (@xarg1 cert19) (@fun (xarg4 : cert395) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) cert405 (@A) cert16 ((@xarg4)).1 ((@xarg4)).2)) cert440 (@Checks.richPair (@R) (inferInstanceAs
        (@GateSystem (@R))) (@A) cert16 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert16) cert467 cert451 cert468
        cert460) cert450);
      (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert93 (@xarg1) (@xarg2) (@xarg3) cert593 (@fun
        (xarg4 : cert593) => let cert453 := ((((@xarg4)).1).1).1;
      let cert454 := ((((@xarg4)).1).1).2;
      let cert594 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@A) cert19 cert453
        cert454);
      let cert595 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert61 cert16 cert594
        (((@xarg4)).1).2);
      let cert441 := ((((@xarg4)).2).1).1;
      let cert445 := ((((@xarg4)).2).1).2;
      let cert597 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert21 cert19 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@A) cert16 cert441 cert445) (((@xarg4)).2).2);
      let cert598 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert70 cert22 cert595
        cert597);
      cert598) cert199 cert590 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert22 (@xarg1)
        (@xarg2) (@xarg3) cert592 cert396 (@fun (xarg4 : cert592) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) cert405 cert61 cert16 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405
        (@A) cert19 (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2)) cert463 (@Checks.richPair (@R) (inferInstanceAs
        (@GateSystem (@R))) cert61 cert16 (@xarg1) (@xarg2) (@xarg3) cert591 (@xarg1 cert16) (@fun (xarg4 : cert591) =>
        (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@A) cert19 ((@xarg4)).1 ((@xarg4)).2))
        cert451 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert19 (@xarg1) (@xarg2) (@xarg3)
        (@xarg1 (@A)) (@xarg1 cert19) cert467 cert440 cert468 cert450) cert460) cert470) (@fun (xarg4 : cert593) => let
        cert453 := ((((@xarg4)).1).1).1;
      let cert454 := ((((@xarg4)).1).1).2;
      let cert594 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@A) cert19 cert453
        cert454);
      let cert595 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert61 cert16 cert594
        (((@xarg4)).1).2);
      let cert441 := ((((@xarg4)).2).1).1;
      let cert445 := ((((@xarg4)).2).1).2;
      let cert597 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert21 cert19 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@A) cert16 cert441 cert445) (((@xarg4)).2).2);
      let cert598 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert70 cert22 cert595
        cert597);
      let cert610 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert93 cert93 cert590
        cert598);
      let cert611 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@A) cert16 cert453
        (((@xarg4)).1).2);
      let cert612 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert21 cert19 cert611
        cert454);
      let cert613 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert22 cert22 cert612
        cert597);
      let cert614 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert22 cert97 cert597
        cert420);
      let cert615 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert16 cert98
        (((@xarg4)).1).2 cert614);
      let cert616 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert19 cert99 cert454
        cert615);
      let cert617 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@A) cert100 cert453
        cert616);
      let cert618 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert61 cert99 cert594
        cert615);
      let cert619 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert70 cert98 cert595
        cert614);
      let cert620 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert93 cert97 cert598
        cert420);
      let cert630 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert19 cert98 cert454
        cert614);
      let cert631 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert16 cert114
        (((@xarg4)).1).2 cert630);
      let cert632 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@A) cert115 cert453
        cert631);
      let cert633 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert453);
      let cert634 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert19 cert16 cert454
        (((@xarg4)).1).2);
      let cert635 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert46 cert98 cert634
        cert614);
      let cert638 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert16 cert19
        (((@xarg4)).1).2 cert454);
      let cert640 := (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 cert16 cert454
        (((@xarg4)).1).2);
      let cert641 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert98 cert614);
      let cert647 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert92 cert97 cert613
        cert420);
      let cert648 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert22 cert97 cert612
        cert420);
      let cert649 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert22 cert98 cert597
        cert648);
      let cert650 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert22 cert98 cert612
        cert614);
      let cert651 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert21 cert98 cert611
        cert614);
      let cert652 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert19 cert129 cert454
        cert651);
      let cert653 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert21 cert114 cert611
        cert630);
      let cert654 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@A) cert114 cert453
        cert630);
      let cert655 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert16 cert132
        (((@xarg4)).1).2 cert654);
      let cert659 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert16 (@A)
        (((@xarg4)).1).2 cert453);
      let cert660 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert137 cert114 cert659
        cert630);
      let cert662 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert114 cert630);
      let cert664 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 (@A) cert114
        (((@xarg4)).1).2 cert453 cert630);
      let cert680 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert19 cert21 cert454
        cert611);
      let cert681 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert157 cert98 cert680
        cert614);
      let cert684 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 cert21 cert98
        cert454 cert611 cert614);
      let cert688 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 cert454);
      let cert700 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert22 cert22 cert597
        cert612);
      let cert701 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert92 cert97 cert700
        cert420);
      let cert705 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert22 cert22 cert97
        cert597 cert612 cert420);
      let cert709 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert22 cert597);
      let cert724 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@A) cert46 cert453
        cert634);
      let cert726 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 (@A) cert50 cert453
        cert638);
      (@_root_.Eq.trans (@xarg1 cert93) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert93
        cert93 cert199 cert598) cert598 cert610 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92
        cert93 (@xarg1) (@xarg2) cert197 cert198 cert598 cert613 cert598 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert93 cert92 cert92 (@xarg1) (@xarg2) cert190 cert196 cert598 cert613 cert613
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert101 cert92 (@xarg1) (@xarg2) cert113 cert189
        cert598 cert617 cert613 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert102 cert101 (@xarg1)
        (@xarg2) cert111 cert112 cert598 cert618 cert617 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93
        cert103 cert102 (@xarg1) (@xarg2) cert109 cert110 cert598 cert619 cert618 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert93 cert104 cert103 (@xarg1) (@xarg2) cert107 cert108 cert598 cert620 cert619
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert104 cert93 (@xarg1) (@xarg2) cert106 cert620
        cert598 (@Wires.run_right (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert93 cert598))
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert70 cert22 cert97 cert595
        cert597 cert420)) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert61 cert16
        cert98 cert594 (((@xarg4)).1).2 cert614)) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) (@A) cert19 cert99 cert453 cert454 cert615)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
        cert101 cert116 cert92 (@xarg1) (@xarg2) cert126 cert188 cert617 cert632 cert613 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) (@A) cert100 (@A) cert115 (@xarg1) (@xarg2) cert74 cert125 cert453 cert616
        cert453 cert631 cert633 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert100 cert117 cert115
        (@xarg1) (@xarg2) cert119 cert124 cert616 cert635 cert631 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem
        (@R))) cert117 cert100 (@xarg1) (@xarg2) cert118 cert635 cert616 (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 cert16 cert98 cert454 (((@xarg4)).1).2 cert614)) (@Checks.ev_seq
        (@R) (inferInstanceAs (@GateSystem (@R))) cert117 cert120 cert115 (@xarg1) (@xarg2) cert122 cert123 cert635
        (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert405 cert50 cert98 cert638 cert614) cert631
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert46 cert98 cert50 cert98 (@xarg1) (@xarg2) cert54
        cert121 cert634 cert614 cert638 cert614 cert640 cert641) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) (@xarg2) cert16 cert19 cert98 (((@xarg4)).1).2 cert454 cert614)))) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert116 cert127 cert92 (@xarg1) (@xarg2) cert186 cert187 cert632 cert647
        cert613 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert128 cert127 (@xarg1) (@xarg2)
        cert184 cert185 cert632 cert649 cert647 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert128
        cert128 (@xarg1) (@xarg2) cert181 cert183 cert632 cert649 cert649 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert116 cert128 cert128 (@xarg1) (@xarg2) cert173 cert180 cert632 cert650 cert649
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert130 cert128 (@xarg1) (@xarg2) cert168
        cert172 cert632 cert652 cert650 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert130 cert130
        (@xarg1) (@xarg2) cert164 cert167 cert632 cert652 cert652 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert116 cert131 cert130 (@xarg1) (@xarg2) cert154 cert163 cert632 cert653 cert652 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert116 cert133 cert131 (@xarg1) (@xarg2) cert149 cert153 cert632 cert655
        cert653 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert133 cert133 (@xarg1) (@xarg2)
        cert145 cert148 cert632 cert655 cert655 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert116
        cert133 (@xarg1) (@xarg2) cert134 cert144 cert632 cert632 cert655 (@Wires.run_id (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert116 cert632) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
        cert116 cert131 cert133 (@xarg1) (@xarg2) cert136 cert143 cert632 cert653 cert655 (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert131 cert116 (@xarg1) (@xarg2) cert135 cert653 cert632 (@Wires.run_assoc
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert16 cert114 cert453 (((@xarg4)).1).2
        cert630)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert131 cert138 cert133 (@xarg1) (@xarg2)
        cert141 cert142 cert653 cert660 cert655 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert114
        cert137 cert114 (@xarg1) (@xarg2) cert139 cert140 cert611 cert630 cert659 cert630 (@Wires.run_swap (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert16 cert453 (((@xarg4)).1).2) cert662) cert664)))
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert132 cert16 cert132 (@xarg1) (@xarg2) cert146
        cert147 (((@xarg4)).1).2 cert654 (((@xarg4)).1).2 cert654 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem
        (@R))) cert16 cert16 (@xarg1) (@xarg2) cert35 (((@xarg4)).1).2 (((@xarg4)).1).2 (@Wires.run_id (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 (((@xarg4)).1).2)) (@Wires.run_id (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert132 cert654))) (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert133 cert138 cert131 (@xarg1) (@xarg2) cert150 cert152 cert655 cert660 cert653
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert138 cert133 (@xarg1) (@xarg2) cert142 cert660
        cert655 cert664) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert137 cert114 cert21 cert114
        (@xarg1) (@xarg2) cert151 cert140 cert659 cert630 cert611 cert630 (@Wires.run_swap (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 (@A) (((@xarg4)).1).2 cert453) cert662))) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert131 cert128 cert130 (@xarg1) (@xarg2) cert156 cert162 cert653 cert650
        cert652 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert128 cert131 (@xarg1) (@xarg2) cert155
        cert650 cert653 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 cert19
        cert98 cert611 cert454 cert614)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert128 cert158
        cert130 (@xarg1) (@xarg2) cert160 cert161 cert650 cert681 cert652 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert22 cert98 cert157 cert98 (@xarg1) (@xarg2) cert159 cert121 cert612 cert614 cert680
        cert614 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 cert19 cert611
        cert454) cert641) cert684))) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert129 cert19
        cert129 (@xarg1) (@xarg2) cert165 cert166 cert454 cert651 cert454 cert651 (@Checks.ev_inv (@R) (inferInstanceAs
        (@GateSystem (@R))) cert19 cert19 (@xarg1) (@xarg2) cert62 cert454 cert454 cert688) (@Wires.run_id (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert129 cert651))) (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert130 cert158 cert128 (@xarg1) (@xarg2) cert169 cert171 cert652 cert681 cert650
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert158 cert130 (@xarg1) (@xarg2) cert161 cert681
        cert652 cert684) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert157 cert98 cert22 cert98 (@xarg1)
        (@xarg2) cert170 cert121 cert680 cert614 cert612 cert614 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) (@xarg2) cert19 cert21 cert454 cert611) cert641))) (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert128 cert127 cert128 (@xarg1) (@xarg2) cert175 cert179 cert650 cert647 cert649
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert127 cert128 (@xarg1) (@xarg2) cert174 cert647
        cert650 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert22 cert22 cert97
        cert612 cert597 cert420)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert127 cert127 cert128
        (@xarg1) (@xarg2) cert178 cert174 cert647 cert701 cert649 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
        (@R))) cert92 cert97 cert92 cert97 (@xarg1) (@xarg2) cert176 cert177 cert613 cert420 cert700 cert420
        (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert22 cert22 cert612 cert597)
        cert703) cert705))) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert98 cert22 cert98
        (@xarg1) (@xarg2) cert182 cert121 cert597 cert648 cert597 cert648 cert709 (@Wires.run_id (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert98 cert648))) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
        cert128 cert127 cert127 (@xarg1) (@xarg2) cert175 cert178 cert649 cert701 cert647 (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert127 cert128 (@xarg1) (@xarg2) cert174 cert701 cert649 cert705)
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert97 cert92 cert97 (@xarg1) (@xarg2) cert176
        cert177 cert700 cert420 cert613 cert420 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert22 cert22 cert597 cert612) cert703))) (@Wires.run_right (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert92 cert613)))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        cert92 cert613)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92 (@xarg1) (@xarg2)
        cert195 cert598 cert613 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert22 cert22 cert22
        (@xarg1) (@xarg2) cert194 cert182 cert595 cert597 cert612 cert597 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert70 cert22 cert22 (@xarg1) (@xarg2) cert79 cert193 cert595 cert612 cert612 (@Checks.ev_seq
        (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert71 cert22 (@xarg1) (@xarg2) cert72 cert78 cert595 cert724
        cert612 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert19 cert16 cert453
        cert454 (((@xarg4)).1).2) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert73 cert22 (@xarg1)
        (@xarg2) cert75 cert77 cert724 cert726 cert612 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A)
        cert46 (@A) cert50 (@xarg1) (@xarg2) cert74 cert54 cert453 cert634 cert453 cert638 cert633 cert640)
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert73 (@xarg1) (@xarg2) cert76 cert612 cert726
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert16 cert19 cert453
        (((@xarg4)).1).2 cert454)))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert22 (@xarg1)
        (@xarg2) cert192 cert612 cert612 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert21
        cert19 (@xarg1) (@xarg2) cert191 cert62 cert611 cert454 cert611 cert454 (@Wires.run_id (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 cert611) cert688))) cert709))) (@_root_.Eq.symm (@xarg1 cert93)
        cert610 cert598 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert93 cert598)))))));
      cert745);
      let cert750 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert93 cert92 cert199 cert195);
      let cert751 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92 cert92 cert197 cert196);
      let cert752 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert93 cert92 cert198 cert195);
      (@IsoPair.dist_eq (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert22 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert42 cert68 cert69 cert81 (inferInstanceAs (∀ (xarg1 : (@R)),
        (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@IsometricGates (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X) (inferInstanceAs (∀ (xarg1 : (@R)), (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))))) (@IsoPair.out (@R) (inferInstanceAs (@GateSystem (@R))) cert20
        cert22 cert92 cert93 cert92 cert93 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert42 cert68 cert69 cert81 cert94 cert95 cert94 cert95 cert190 cert195 cert196 cert199 (@IsoPair.start (@R)
        (inferInstanceAs (@GateSystem (@R))) cert22 cert70 cert20 cert22 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert69 cert80 cert42 cert68 cert69 cert201 cert203 cert190
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert17 cert19 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert36 cert62 cert38 cert41 cert39 cert41
        (@_root_.Eq.refl (@X cert17) cert39) cert209) (@Checks.ev_compile (@R) (inferInstanceAs (@GateSystem (@R)))
        cert70 cert44 cert20 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert202
        cert80 cert67 cert60 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert61 cert16 cert43 cert16 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert63 cert35 cert64 cert66 cert65
        cert66 (@_root_.Eq.refl (@X cert43) cert65) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert16 cert66))) (@_root_.Eq.trans
        cert218 cert221 cert284 cert190 (@_root_.Eq.trans cert218 cert221 cert288 cert284 (@Checks.parcongr (@R)
        (inferInstanceAs (@GateSystem (@R))) cert70 cert22 cert22 cert22 cert220 cert287 cert182 cert182
        (@Checks.seqcongr (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert20 cert22 cert203 cert203 cert219 cert286
        (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert20) cert203)
        (@_root_.Eq.trans (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert22) cert219
        (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert19 cert21 cert19 cert295 cert165) cert286
        (@invG_par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert17 cert19 cert19 (inferInstanceAs (@Coherent (@R)
        (inferInstanceAs (@GateSystem (@R))))) cert36 cert62) (@Checks.parcongr (@R) (inferInstanceAs (@GateSystem (@R)))
        cert17 cert21 cert19 cert19 cert295 cert285 cert165 cert165 (@invG_par (@R) (inferInstanceAs (@GateSystem (@R)))
        (@A) (@B) cert16 cert16 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) (@g) cert35)
        (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert19) cert165))))
        (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert22) cert182))
        (@Checks.sewn (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92 (inferInstanceAs (@Coherent (@R)
        (inferInstanceAs (@GateSystem (@R))))) cert288 cert312 cert284 (@Checks.sewpar (@R) (inferInstanceAs (@GateSystem
        (@R))) cert70 cert22 cert22 cert22 cert93 cert97 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem
        (@R))))) cert107 cert287 cert182 cert109 cert314 (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R)))
        cert93 cert116 cert128 cert283 cert181) (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116
        cert128 cert283 cert184) cert312 (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R)))
        cert93 cert103) cert109) (@Checks.sewseq (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert20 cert22 cert93
        cert98 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert109 cert203 cert286 cert320
        cert314 (@Checks.sewseq (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert44 cert20 cert93 cert98
        (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert109 cert202 cert60 cert321 cert320
        (@Checks.sewpar (@R) (inferInstanceAs (@GateSystem (@R))) cert61 cert43 cert16 cert16 cert93 cert98
        (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert109 cert63 cert35 cert111 cert322
        (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert231 cert226 cert264)
        (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert231 cert226 cert267) cert321
        (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert102) cert111)
        (@Checks.sewpar (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) cert19 cert19 cert93 cert99 (inferInstanceAs
        (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert111 (@g) cert62 cert113 cert327 (@GateSystem.seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert234 cert226 cert246) (@GateSystem.seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert234 cert226 cert249) cert322 (@_root_.Eq.refl
        (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert101) cert113) (@_root_.Eq.symm
        (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223) cert327 cert226 (@seq_id (@R)
        (inferInstanceAs (@GateSystem (@R))) cert93 cert223 (inferInstanceAs (@Coherent (@R) (inferInstanceAs
        (@GateSystem (@R))))) cert226)) (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert223
        cert234 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert226 cert235 cert245)
        (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert234 cert234 (inferInstanceAs (@Coherent
        (@R) (inferInstanceAs (@GateSystem (@R))))) cert226 cert246 cert248) (@seq_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) cert93 cert223 cert234 cert232 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem
        (@R))))) cert226 cert249 cert253)) (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert232
        cert231 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert226 cert254 cert263)
        (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert231 cert231 (inferInstanceAs (@Coherent
        (@R) (inferInstanceAs (@GateSystem (@R))))) cert226 cert264 cert266) (@seq_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) cert93 cert223 cert231 cert229 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem
        (@R))))) cert226 cert267 cert271)) (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert229
        cert228 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert226 cert272 cert273))
        (@Checks.sewpar (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert21 cert19 cert19 cert93 cert98
        (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert320 cert285 cert165 cert348 cert349
        (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116 cert130 cert283 cert164)
        (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116 cert130 cert283 cert168) cert314
        (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223 cert228 cert227 (inferInstanceAs (@Coherent
        (@R) (inferInstanceAs (@GateSystem (@R))))) cert226 cert274 cert275) (@Checks.sewpar (@R) (inferInstanceAs
        (@GateSystem (@R))) (@B) (@A) cert16 cert16 cert93 cert114 (inferInstanceAs (@Coherent (@R) (inferInstanceAs
        (@GateSystem (@R))))) cert348 cert280 cert146 cert279 cert353 (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert93 cert116 cert133 cert283 cert145) (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93
        cert116 cert133 cert283 cert149) cert349 (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert223
        cert227 cert222 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert226 cert276 cert277)
        (@_root_.Eq.symm (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116) cert353 cert283
        (@seq_id (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116 (inferInstanceAs (@Coherent (@R)
        (inferInstanceAs (@GateSystem (@R))))) cert283)) (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93
        cert116 cert116 cert133 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert283 cert134
        cert144) (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116 cert133 cert133 (inferInstanceAs
        (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert283 cert145 cert148) (@seq_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) cert93 cert116 cert133 cert131 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem
        (@R))))) cert283 cert149 cert153)) (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116 cert131
        cert130 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert283 cert154 cert163)
        (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116 cert130 cert130 (inferInstanceAs (@Coherent
        (@R) (inferInstanceAs (@GateSystem (@R))))) cert283 cert164 cert167) (@seq_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) cert93 cert116 cert130 cert128 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem
        (@R))))) cert283 cert168 cert172))) (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116 cert128
        cert128 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert283 cert173 cert180)
        (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116 cert128 cert128 (inferInstanceAs (@Coherent
        (@R) (inferInstanceAs (@GateSystem (@R))))) cert283 cert181 cert183) (@seq_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) cert93 cert116 cert128 cert127 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem
        (@R))))) cert283 cert184 cert185)) (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert116 cert127
        cert92 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert283 cert186 cert187)))
        (@Checks.cancelStep (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) cert100 cert115 cert93 cert92
        (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert113 (@g) cert278 cert280 cert188
        cert125 cert190 (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) (@B) (@A)) cert280)
        (@Coherent.ext (@R) (inferInstanceAs (@GateSystem (@R))) (inferInstanceAs (@Coherent (@R) (inferInstanceAs
        (@GateSystem (@R))))) cert223 cert222 cert278 cert380 cert576) (@_root_.Eq.refl cert218 cert190))))
        (@IsoPair.start (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert70 cert22 cert22 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert69 cert80 cert69 cert81 cert69 cert192 cert79
        cert195 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert21 cert19 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert191 cert62 cert38 cert41 cert38
        cert41 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert21 cert38) cert209) (@_root_.Eq.refl (@X cert22) cert81)
        (@_root_.Eq.refl cert218 cert195)) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert92 cert94) (@Checks.ev_via (@R) (inferInstanceAs
        (@GateSystem (@R))) cert93 cert93 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert199 cert590 cert95 cert95 (@Coherent.ext (@R) (inferInstanceAs (@GateSystem (@R))) (inferInstanceAs
        (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert93 cert93 cert199 cert590 cert746) (@Wires.run_id (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert93 cert95)) (@_root_.Eq.symm cert218 cert750 cert197 (@_root_.Eq.trans cert218 cert750 cert751 cert197
        (@_root_.Eq.trans cert218 cert750 (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92 cert92
        cert197 cert752) cert751 (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92 cert93 cert92
        (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert197 cert198 cert195)
        (@Checks.seqcongr (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92 cert92 cert197 cert197 cert752 cert196
        (@_root_.Eq.refl cert218 cert197) (@inv_seq_self (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92
        (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert195))) (@seq_id (@R) (inferInstanceAs
        (@GateSystem (@R))) cert93 cert92 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R)))))
        cert197))))))

theorem delta_pad (p q : Particle X A) (x : X B) :
    delta (p.pad x) q = delta p q := by
  dsimp +instances only [delta, pad, wakeG]
  exact (
      let cert15 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert17 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 (@B));
      let cert18 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert17);
      let cert20 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert21 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert20);
      let cert22 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15);
      let cert23 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert20);
      let cert29 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))));
      let cert31 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 (@B));
      let cert33 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 (@B));
      let cert35 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert38 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert22 (@B) cert35 (@x));
      let cert39 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert31 cert18 cert33 cert38);
      let cert41 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert42 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert18 cert20 cert39 cert41);
      let cert43 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert20);
      let cert44 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert43 cert17);
      let cert46 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert17);
      let cert47 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert46);
      let cert48 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert20 cert17);
      let cert49 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert20);
      let cert50 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert49);
      let cert53 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
      let cert55 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert17);
      let cert56 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert46 (@A) cert49 cert53 cert55);
      let cert58 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert17 cert20);
      let cert59 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert50 cert58);
      let cert60 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert47 cert50 cert21 cert56 cert59);
      let cert61 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert47 cert21 cert48 cert60);
      let cert62 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert63 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert65 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert43 cert17 cert62
        (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert15 (@B) cert63 (@x)));
      let cert66 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert44 cert21 cert61 cert65);
      let cert67 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert22 cert20 cert35 cert41);
      let cert68 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert43 cert15);
      let cert69 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert15);
      let cert70 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert69);
      let cert71 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert20 cert15);
      let cert72 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert20);
      let cert73 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert72);
      let cert74 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert15);
      let cert75 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert69 (@A) cert72 cert53 cert74);
      let cert76 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 cert20);
      let cert77 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert73 cert76);
      let cert78 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert73 cert23 cert75 cert77);
      let cert79 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert68 cert70 cert23 cert71 cert78);
      let cert80 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert43 cert15 cert62 cert63);
      let cert81 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert68 cert23 cert79 cert80);
      let cert92 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert20);
      let cert93 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert23);
      let cert94 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert23);
      let cert95 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert92);
      let cert96 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert68 cert92);
      let cert97 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert31 cert20 cert38 cert41);
      let cert98 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert92 cert23 cert97 cert67);
      let cert99 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert44 cert23 cert65 cert67);
      let cert100 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert23 cert92 cert67 cert97);
      let cert101 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert68 cert92 cert80 cert97);
      let cert102 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert20);
      let cert103 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert20 cert18 cert20 cert33
        cert102);
      let cert104 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert21 cert103);
      let cert105 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert21 cert92 cert61 cert104);
      let cert106 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert23);
      let cert107 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert23 cert92 cert23 cert105
        cert106);
      let cert108 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert22);
      let cert109 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert20 cert22 cert20 cert108
        cert102);
      let cert110 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert23 cert109);
      let cert111 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert68 cert23 cert23 cert79 cert110);
      let cert112 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert92);
      let cert113 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert68 cert92 cert23 cert92 cert111
        cert112);
      let cert114 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert23);
      let cert115 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert114);
      let cert116 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert23 (@B));
      let cert117 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert23);
      let cert118 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert20 (@B));
      let cert119 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert118);
      let cert120 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert20);
      let cert121 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert120);
      let cert122 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 (@B) cert20);
      let cert123 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert20);
      let cert124 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert120 cert22 cert118 cert108
        cert123);
      let cert125 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert121 cert119 cert122 cert124);
      let cert126 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert20 (@B));
      let cert127 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert119 cert126);
      let cert128 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert119 cert116 cert125 cert127);
      let cert129 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert23 cert116 cert23 cert128
        cert106);
      let cert130 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert23 (@B) cert23);
      let cert131 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert117 cert115 cert129 cert130);
      let cert132 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert22);
      let cert133 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert132 cert20);
      let cert134 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert22 cert20);
      let cert135 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert133 cert114 cert134);
      let cert136 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert22);
      let cert137 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert132 cert20 cert31 cert20 cert136
        cert102);
      let cert138 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert114 cert133 cert92 cert135 cert137);
      let cert139 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert114 cert23 cert92 cert106
        cert138);
      let cert140 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert115 cert95 cert131 cert139);
      let cert141 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert93 cert95 cert107 cert140);
      let cert142 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert95 cert113);
      let cert143 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert95 cert96 cert141 cert142);
      let cert150 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert20 cert41);
      let cert159 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert22 cert35);
      let cert167 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 (@B) cert23 (@x) cert67);
      let cert168 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert23 cert114 cert67 cert167);
      let cert169 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert23 (@B) cert67 (@x));
      let cert171 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert20 (@B) cert41 (@x));
      let cert172 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert22 cert118 cert35 cert171);
      let cert173 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 (@B) cert20 (@x) cert41);
      let cert185 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert23 cert67);
      let cert189 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 (@B) cert22 (@x) cert35);
      let cert190 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert132 cert20 cert189 cert41);
      let cert195 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert114 cert133 cert92 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert135 cert137 cert167 cert190 cert97
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert133 cert114 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert134 cert190 cert167 (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) (@B) cert22
        cert20 (@x) cert35 cert41)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert132 cert20 cert31
        cert20 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert136 cert102 cert189
        cert41 cert38 cert41 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) (@B) cert22 (@x) cert35) cert150));
      let cert199 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert68 cert114);
      let cert200 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert68 (@B));
      let cert201 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert200 cert23);
      let cert202 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert43 cert15 (@B));
      let cert203 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert200 cert44 cert202);
      let cert204 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert23 cert200 cert23 cert203
        cert106);
      let cert205 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert68 (@B) cert23);
      let cert206 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert201 cert199 cert204 cert205);
      let cert207 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert68);
      let cert208 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert68 cert114 cert68 cert92 cert207
        cert138);
      let cert209 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert199 cert96 cert206 cert208);
      let cert395 := (@fun (xarg1 : (∀ (xarg1 : (@R)), (Sort 1))) => let cert226 := (@_root_.Prod (@xarg1 (@A)) (@xarg1
        cert20));
      let cert229 := (@_root_.Prod (@xarg1 cert15) (@xarg1 (@B)));
      let cert230 := (@_root_.Prod cert226 cert229);
      let cert231 := (@_root_.Prod (@xarg1 (@A)) (@xarg1 cert15));
      let cert232 := (@_root_.Prod cert231 (@xarg1 cert20));
      let cert233 := (@_root_.Prod cert230 cert232);
      let cert269 := (@fun (xarg4 : (@xarg1 (@A))) => (@xarg4));
      let cert270 := (@fun (xarg4 : (@xarg1 cert20)) => (@xarg4));
      let cert275 := (@fun (xarg4 : (@xarg1 cert15)) => (@xarg4));
      let cert394 := (@fun (xarg2 : (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1))) => let cert237 :=
        (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
      (@fun (xarg3 : (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2))) => let cert272 :=
        (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@A));
      let cert273 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert20);
      let cert277 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert15);
      (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert96 (@xarg1) (@xarg2) (@xarg3) cert233 (@fun
        (xarg4 : cert233) => let cert240 := ((((@xarg4)).1).1).1;
      let cert241 := ((((@xarg4)).1).1).2;
      let cert242 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@A) cert20 cert240
        cert241);
      let cert244 := ((((@xarg4)).1).2).1;
      let cert245 := ((((@xarg4)).1).2).2;
      let cert246 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert15 (@B) cert244
        cert245);
      let cert247 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert43 cert17 cert242
        cert246);
      let cert252 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@A) cert15
        ((((@xarg4)).2).1).1 ((((@xarg4)).2).1).2);
      let cert254 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert22 cert20 cert252
        (((@xarg4)).2).2);
      let cert255 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert44 cert23 cert247
        cert254);
      cert255) cert143 cert209 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert23 (@xarg1)
        (@xarg2) (@xarg3) cert230 cert232 (@fun (xarg4 : cert230) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) cert237 cert43 cert17 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237
        (@A) cert20 (((@xarg4)).1).1 (((@xarg4)).1).2) (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        cert237 cert15 (@B) (((@xarg4)).2).1 (((@xarg4)).2).2))) (@fun (xarg4 : cert232) => (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert22 cert20 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert237 (@A) cert15 (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2))
        (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert43 cert17 (@xarg1) (@xarg2) (@xarg3) cert226
        cert229 (@fun (xarg4 : cert226) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@A)
        cert20 ((@xarg4)).1 ((@xarg4)).2)) (@fun (xarg4 : cert229) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) cert237 cert15 (@B) ((@xarg4)).1 ((@xarg4)).2)) (@Checks.richPair (@R) (inferInstanceAs
        (@GateSystem (@R))) (@A) cert20 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert20) cert269 cert270 cert272
        cert273) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 (@B) (@xarg1) (@xarg2) (@xarg3)
        (@xarg1 cert15) (@xarg1 (@B)) cert275 (@fun (xarg4 : (@xarg1 (@B))) => (@xarg4)) cert277 (@Checks.richLeaf (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@B)))) (@Checks.richPair (@R) (inferInstanceAs
        (@GateSystem (@R))) cert22 cert20 (@xarg1) (@xarg2) (@xarg3) cert231 (@xarg1 cert20) (@fun (xarg4 : cert231) =>
        (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@A) cert15 ((@xarg4)).1 ((@xarg4)).2))
        cert270 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 (@xarg1) (@xarg2) (@xarg3)
        (@xarg1 (@A)) (@xarg1 cert15) cert269 cert275 cert272 cert277) cert273)) (@fun (xarg4 : cert233) => let cert240
        := ((((@xarg4)).1).1).1;
      let cert241 := ((((@xarg4)).1).1).2;
      let cert242 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@A) cert20 cert240
        cert241);
      let cert244 := ((((@xarg4)).1).2).1;
      let cert245 := ((((@xarg4)).1).2).2;
      let cert246 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert15 (@B) cert244
        cert245);
      let cert247 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert43 cert17 cert242
        cert246);
      let cert252 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@A) cert15
        ((((@xarg4)).2).1).1 ((((@xarg4)).2).1).2);
      let cert254 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert22 cert20 cert252
        (((@xarg4)).2).2);
      let cert255 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert44 cert23 cert247
        cert254);
      let cert290 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert43 cert15 cert242
        cert244);
      let cert291 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert22 (@B) cert252
        cert245);
      let cert292 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert31 cert20 cert291
        (((@xarg4)).2).2);
      let cert293 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert68 cert92 cert290
        cert292);
      let cert294 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert94 cert96 cert209
        cert255);
      let cert296 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@A) cert15 cert240
        cert244);
      let cert297 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert22 cert20 cert296
        cert241);
      let cert298 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert23 cert92 cert297
        cert292);
      let cert299 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert22 (@B) cert296
        cert245);
      let cert300 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert31 cert20 cert299
        cert241);
      let cert301 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert92 cert23 cert300
        cert254);
      let cert303 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@A) cert17 cert240
        cert246);
      let cert304 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert18 cert20 cert303
        cert241);
      let cert305 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert20 cert17 cert241
        cert246);
      let cert306 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@A) cert46 cert240
        cert305);
      let cert309 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert17 cert20 cert246
        cert241);
      let cert310 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@A) cert49 cert240
        cert309);
      let cert312 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert240);
      let cert322 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert20 cert241);
      let cert326 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert23 cert254);
      let cert328 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@B) cert23 cert245
        cert254);
      let cert329 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert23 cert114 cert297
        cert328);
      let cert330 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert23 (@B) cert297
        cert245);
      let cert332 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert20 (@B) cert241
        cert245);
      let cert333 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert22 cert118 cert296
        cert332);
      let cert334 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@B) cert20 cert245
        cert241);
      let cert337 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert22 cert296);
      let cert348 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@B) cert22 cert245
        cert252);
      let cert349 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert132 cert20 cert348
        (((@xarg4)).2).2);
      let cert355 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert114 cert133 cert92 (@xarg1) (@xarg2)
        cert135 cert137 cert328 cert349 cert292 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert133 cert114
        (@xarg1) (@xarg2) cert134 cert349 cert328 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) (@B) cert22 cert20 cert245 cert252 (((@xarg4)).2).2)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
        (@R))) cert132 cert20 cert31 cert20 (@xarg1) (@xarg2) cert136 cert102 cert348 (((@xarg4)).2).2 cert291
        (((@xarg4)).2).2 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) cert22 cert245
        cert252) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert20 (((@xarg4)).2).2)));
      let cert359 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert20 cert15 cert241
        cert244);
      let cert360 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@A) cert69 cert240
        cert359);
      let cert362 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert15 cert20 cert244
        cert241);
      let cert363 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 (@A) cert72 cert240
        cert362);
      let cert378 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert68 cert114 cert290
        cert328);
      let cert379 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert68 (@B) cert290
        cert245);
      (@_root_.Eq.trans (@xarg1 cert96) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert94
        cert96 cert143 cert255) cert293 cert294 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert95
        cert96 (@xarg1) (@xarg2) cert141 cert142 cert255 cert298 cert293 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert94 cert93 cert95 (@xarg1) (@xarg2) cert107 cert140 cert255 cert301 cert298
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert23 cert92 cert23 (@xarg1) (@xarg2) cert105
        cert106 cert247 cert254 cert300 cert254 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert21
        cert92 (@xarg1) (@xarg2) cert61 cert104 cert247 cert304 cert300 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert44 cert47 cert21 (@xarg1) (@xarg2) cert48 cert60 cert247 cert306 cert304
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert20 cert17 cert240 cert241
        cert246) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert47 cert50 cert21 (@xarg1) (@xarg2) cert56
        cert59 cert306 cert310 cert304 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert46 (@A) cert49
        (@xarg1) (@xarg2) cert53 cert55 cert240 cert305 cert240 cert309 cert312 (@Wires.run_swap (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert20 cert17 cert241 cert246)) (@Checks.ev_inv (@R) (inferInstanceAs
        (@GateSystem (@R))) cert21 cert50 (@xarg1) (@xarg2) cert58 cert304 cert310 (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert17 cert20 cert240 cert246 cert241))))
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert21 (@xarg1) (@xarg2) cert103 cert300 cert304
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert20 cert18 cert20 (@xarg1) (@xarg2) cert33
        cert102 cert299 cert241 cert303 cert241 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) (@A) cert15 (@B) cert240 cert244 cert245) cert322))) cert326) (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert93 cert115 cert95 (@xarg1) (@xarg2) cert131 cert139 cert301 cert329 cert298
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert117 cert115 (@xarg1) (@xarg2) cert129
        cert130 cert301 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert116 cert23 cert330
        cert254) cert329 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert23 cert116 cert23 (@xarg1)
        (@xarg2) cert128 cert106 cert300 cert254 cert330 cert254 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert92 cert119 cert116 (@xarg1) (@xarg2) cert125 cert127 cert300 cert333 cert330 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert92 cert121 cert119 (@xarg1) (@xarg2) cert122 cert124 cert300
        (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert22 cert120 cert296 cert334) cert333
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert22 (@B) cert20 cert296 cert245
        cert241) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert120 cert22 cert118 (@xarg1)
        (@xarg2) cert108 cert123 cert296 cert334 cert296 cert332 cert337 (@Wires.run_swap (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) cert20 cert245 cert241))) (@Checks.ev_inv (@R) (inferInstanceAs
        (@GateSystem (@R))) cert116 cert119 (@xarg1) (@xarg2) cert126 cert330 cert333 (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert22 cert20 (@B) cert296 cert241 cert245))) cert326)
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert23 (@B) cert23 cert297 cert245
        cert254)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert114 cert23 cert92 (@xarg1)
        (@xarg2) cert106 cert138 cert297 cert328 cert297 cert292 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert23 cert297) cert355))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert96
        cert95 (@xarg1) (@xarg2) cert113 cert293 cert298 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert68
        cert92 cert23 cert92 (@xarg1) (@xarg2) cert111 cert112 cert290 cert292 cert297 cert292 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert68 cert23 cert23 (@xarg1) (@xarg2) cert79 cert110 cert290 cert297
        cert297 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert68 cert70 cert23 (@xarg1) (@xarg2) cert71
        cert78 cert290 cert360 cert297 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A)
        cert20 cert15 cert240 cert241 cert244) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert70 cert73
        cert23 (@xarg1) (@xarg2) cert75 cert77 cert360 cert363 cert297 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
        (@R))) (@A) cert69 (@A) cert72 (@xarg1) (@xarg2) cert53 cert74 cert240 cert359 cert240 cert362 cert312
        (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert20 cert15 cert241 cert244))
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert73 (@xarg1) (@xarg2) cert76 cert297 cert363
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert15 cert20 cert240 cert244
        cert241)))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert23 (@xarg1) (@xarg2) cert109
        cert297 cert297 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert20 cert22 cert20 (@xarg1)
        (@xarg2) cert108 cert102 cert296 cert241 cert296 cert241 cert337 cert322))) (@Wires.run_id (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert92 cert292)))) (@_root_.Eq.symm (@xarg1 cert96) cert294 cert293
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert199 cert96 (@xarg1) (@xarg2) cert206 cert208
        cert255 cert378 cert293 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert201 cert199 (@xarg1)
        (@xarg2) cert204 cert205 cert255 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert237 cert200
        cert23 cert379 cert254) cert378 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert23 cert200
        cert23 (@xarg1) (@xarg2) cert203 cert106 cert247 cert254 cert379 cert254 (@Checks.ev_inv (@R) (inferInstanceAs
        (@GateSystem (@R))) cert200 cert44 (@xarg1) (@xarg2) cert202 cert379 cert247 (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert43 cert15 (@B) cert242 cert244 cert245)) cert326)
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert68 (@B) cert23 cert290 cert245
        cert254)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert68 cert114 cert68 cert92 (@xarg1)
        (@xarg2) cert207 cert138 cert290 cert328 cert290 cert292 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert68 cert290) cert355))))))));
      cert394);
      let cert397 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert68 cert114 cert80 cert167);
      let cert398 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert68 (@B) cert80 (@x));
      let cert409 := (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert95);
      let cert410 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert96 cert95 cert143 cert113);
      let cert411 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert95);
      let cert412 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert95 cert95 cert141 cert411);
      let cert413 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert96 cert95 cert142 cert113);
      (@IsoPair.dist_eq (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert23 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert42 cert66 cert67 cert81 (inferInstanceAs (∀ (xarg1 : (@R)),
        (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@IsometricGates (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X) (inferInstanceAs (∀ (xarg1 : (@R)), (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))))) (@IsoPair.out (@R) (inferInstanceAs (@GateSystem (@R))) cert21
        cert23 cert93 cert94 cert95 cert96 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert42 cert66 cert67 cert81 cert98 cert99 cert100 cert101 cert107 cert113 cert140 cert143 (@IsoPair.start (@R)
        (inferInstanceAs (@GateSystem (@R))) cert92 cert44 cert21 cert23 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert97 cert65 cert42 cert66 cert67 cert103 cert61 cert107
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert20 cert18 cert20 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert33 cert102 cert38 cert41 cert39 cert41
        (@_root_.Eq.refl (@X cert18) cert39) cert150) (@_root_.Eq.refl (@X cert21) cert66) (@_root_.Eq.refl
        (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert93) cert107)) (@IsoPair.start (@R)
        (inferInstanceAs (@GateSystem (@R))) cert23 cert68 cert23 cert92 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert67 cert80 cert67 cert81 cert97 cert109 cert79 cert113
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert20 cert22 cert20 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert108 cert102 cert35 cert41 cert35 cert41 cert159
        cert150) (@_root_.Eq.refl (@X cert23) cert81) (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs
        (@GateSystem (@R))) cert96 cert95) cert113)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93
        cert115 cert95 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert131 cert139
        cert98 cert168 cert100 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert117 cert115 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert129 cert130 cert98 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert116 cert23 cert169 cert67) cert168 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert92 cert23 cert116 cert23 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert128 cert106 cert97 cert67 cert169 cert67 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert92 cert119 cert116 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert125 cert127 cert97 cert172 cert169 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert92 cert121 cert119 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem
        (@R))) (@X))) cert122 cert124 cert97 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert22
        cert120 cert35 cert173) cert172 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert22 (@B) cert20 cert35 (@x) cert41) (@Checks.ev_par
        (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert120 cert22 cert118 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert108 cert123 cert35 cert173 cert35 cert171 cert159
        (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) (@B) cert20 (@x) cert41))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R)))
        cert116 cert119 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert126 cert169
        cert172 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert22 cert20 (@B) cert35 cert41 (@x)))) cert185) (@Wires.run_assoc
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert23 (@B) cert23 cert67 (@x) cert67)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert23
        cert114 cert23 cert92 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert106
        cert138 cert67 cert167 cert67 cert97 cert185 cert195)) (@Checks.ev_via (@R) (inferInstanceAs (@GateSystem (@R)))
        cert94 cert96 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert143 cert209
        cert99 cert101 (@Coherent.ext (@R) (inferInstanceAs (@GateSystem (@R))) (inferInstanceAs (@Coherent (@R)
        (inferInstanceAs (@GateSystem (@R))))) cert94 cert96 cert143 cert209 cert395) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert94 cert199 cert96 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert206 cert208 cert99 cert397 cert101 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert94 cert201 cert199 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem
        (@R))) (@X))) cert204 cert205 cert99 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert29 cert200
        cert23 cert398 cert67) cert397 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert23 cert200
        cert23 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert203 cert106 cert65
        cert67 cert398 cert67 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert200 cert44 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert202 cert398 cert65
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert43 cert15 (@B) cert62 cert63 (@x))) cert185) (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert68 (@B) cert23 cert80 (@x) cert67)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert68
        cert114 cert68 cert92 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert207
        cert138 cert80 cert167 cert80 cert97 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert68 cert80) cert195)))
        (@_root_.Eq.symm cert409 cert410 cert141 (@_root_.Eq.trans cert409 cert410 cert412 cert141 (@_root_.Eq.trans
        cert409 cert410 (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert95 cert95 cert141 cert413)
        cert412 (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert94 cert95 cert96 cert95 (inferInstanceAs
        (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert141 cert142 cert113) (@Checks.seqcongr (@R)
        (inferInstanceAs (@GateSystem (@R))) cert94 cert95 cert95 cert141 cert141 cert413 cert411 (@_root_.Eq.refl
        cert409 cert141) (@inv_seq_self (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert95 (inferInstanceAs
        (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert113))) (@seq_id (@R) (inferInstanceAs (@GateSystem
        (@R))) cert94 cert95 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert141))))))

theorem delta_pad_right (p q : Particle X A) (x : X B) :
    delta p (q.pad x) = delta p q := by rw [delta_comm, delta_pad, delta_comm]

theorem delta_tens_atom (p q : Particle X A) :
    delta (p.tens (atom q.bg)) (atom q.body) = delta p q := by
  dsimp +instances only [delta, tens, atom, weaveG, wakeG]
  exact (
      let cert15 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert16 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15);
      let cert18 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert20 := (@GateSystem.unitR (@R) (inferInstanceAs (@GateSystem (@R))));
      let cert21 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert20);
      let cert22 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert21);
      let cert23 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert20);
      let cert24 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18);
      let cert25 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert15);
      let cert31 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))));
      let cert33 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert20);
      let cert34 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert33);
      let cert36 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert20);
      let cert39 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert15 cert20);
      let cert40 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert34 cert39);
      let cert41 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert18);
      let cert42 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert41 cert20);
      let cert44 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert15);
      let cert45 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert44);
      let cert46 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18 cert15);
      let cert47 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert18);
      let cert48 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert47);
      let cert50 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
      let cert52 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert15);
      let cert53 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert44 (@A) cert47 cert50 cert52);
      let cert54 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 cert18);
      let cert55 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert41 cert48 cert54);
      let cert56 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert45 cert48 cert41 cert53 cert55);
      let cert57 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert45 cert41 cert46 cert56);
      let cert58 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert20);
      let cert59 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert20 cert41 cert20 cert57 cert58);
      let cert60 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert18 cert20);
      let cert61 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert42 cert22 cert59 cert60);
      let cert62 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert34 cert36 cert22 cert40 cert61);
      let cert64 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert66 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert68 := (@Wiring.vac (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31);
      let cert69 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert15 cert20 cert66 cert68);
      let cert70 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert24 cert33 cert64 cert69);
      let cert71 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert34 cert22 cert62 cert70);
      let cert72 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert22 cert20 cert71 cert68);
      let cert73 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert20);
      let cert74 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert21);
      let cert75 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert21);
      let cert76 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert75);
      let cert77 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert20 cert21);
      let cert78 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert20);
      let cert79 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert78);
      let cert80 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert16);
      let cert81 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert21);
      let cert82 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert75 cert16 cert78 cert80 cert81);
      let cert83 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert21 cert20);
      let cert84 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert79 cert83);
      let cert85 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert76 cert79 cert23 cert82 cert84);
      let cert86 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert74 cert76 cert23 cert77 cert85);
      let cert87 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
      let cert88 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert16 cert20 cert87 cert68);
      let cert89 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert90 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert18 cert20 cert89 cert68);
      let cert91 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert73 cert21 cert88 cert90);
      let cert92 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert74 cert23 cert86 cert91);
      let cert93 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert24 cert15 cert64 cert66);
      let cert94 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert18);
      let cert95 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert47 (@A) cert44 cert50 cert94);
      let cert96 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert45 cert46);
      let cert97 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert48 cert45 cert25 cert95 cert96);
      let cert98 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert41 cert48 cert25 cert54 cert97);
      let cert99 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert16 cert18 cert87 cert89);
      let cert100 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert41 cert25 cert98 cert99);
      let cert111 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert34 cert20);
      let cert112 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert111 cert25);
      let cert113 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert74 cert25);
      let cert114 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert111);
      let cert115 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert41 cert111);
      let cert116 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert34 cert20 cert70 cert68);
      let cert118 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert74 cert25 cert91 cert93);
      let cert120 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert41 cert111 cert99 cert116);
      let cert121 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert34 cert20 cert22 cert20 cert62
        cert58);
      let cert122 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert111 cert23 cert121);
      let cert123 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert74 cert23 cert111 cert86 cert122);
      let cert124 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert25);
      let cert125 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert74 cert25 cert111 cert25 cert123
        cert124);
      let cert126 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert24);
      let cert127 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert15);
      let cert128 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert15 cert24 cert15 cert126
        cert127);
      let cert129 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert25 cert128);
      let cert130 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert41 cert25 cert25 cert98 cert129);
      let cert131 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert111);
      let cert132 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert41 cert111 cert25 cert111 cert130
        cert131);
      let cert133 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert20);
      let cert134 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert133);
      let cert135 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert33 cert20);
      let cert137 := (@GateSystem.rightG (@R) (inferInstanceAs (@GateSystem (@R))) cert15);
      let cert138 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert20 cert15 cert20 cert137
        cert58);
      let cert139 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert133 cert33 cert15 cert138 cert137);
      let cert140 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert133 cert24 cert15 cert126
        cert139);
      let cert141 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert111 cert134 cert25 cert135 cert140);
      let cert142 := (@GateSystem.rightG (@R) (inferInstanceAs (@GateSystem (@R))) cert25);
      let cert143 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert25 cert142);
      let cert144 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert15 cert137);
      let cert145 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert15 cert24 cert33 cert126
        cert144);
      let cert146 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert20 cert34 cert20 cert145
        cert58);
      let cert147 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert36 cert111 cert143 cert146);
      let cert148 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert111 cert25 cert25 cert111 cert141
        cert147);
      let cert149 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert113 cert112 cert114 cert125 cert148);
      let cert150 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert115 cert114 cert132);
      let cert151 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert113 cert114 cert115 cert149 cert150);
      let cert158 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert20 cert68);
      let cert167 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert24 cert64);
      let cert176 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert33 cert20 cert69 cert68);
      let cert181 := (@Wires.run_right (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert66);
      let cert186 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert25 cert20 cert93 cert68);
      let cert193 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert36 cert111 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert143 cert146 cert93 cert186 cert116
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert25 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert142 cert186 cert93 (@Wires.run_right (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert25
        cert93)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert20 cert34 cert20 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert145 cert58 cert93 cert68 cert70
        cert68 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert15 cert24 cert33 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert126 cert144 cert64 cert66 cert64
        cert69 cert167 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert15 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert137 cert69 cert66 cert181)) cert158));
      let cert196 := (@GateSystem.rightG (@R) (inferInstanceAs (@GateSystem (@R))) cert16);
      let cert197 := (@GateSystem.rightG (@R) (inferInstanceAs (@GateSystem (@R))) cert18);
      let cert198 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert21 cert16 cert18 cert196
        cert197);
      let cert199 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert74 cert25 cert41 cert111 cert198
        cert147);
      let cert395 := (@fun (xarg1 : (∀ (xarg1 : (@R)), (Sort 1))) => let cert216 := (@_root_.Prod (@xarg1 (@A)) (@xarg1
        cert15));
      let cert218 := (@_root_.Prod cert216 (@_root_.PUnit));
      let cert220 := (@_root_.Prod (@xarg1 cert18) (@_root_.PUnit));
      let cert221 := (@_root_.Prod cert218 cert220);
      let cert222 := (@_root_.Prod (@xarg1 (@A)) (@xarg1 cert18));
      let cert223 := (@_root_.Prod cert222 (@xarg1 cert15));
      let cert224 := (@_root_.Prod cert221 cert223);
      let cert269 := (@fun (xarg4 : (@xarg1 (@A))) => (@xarg4));
      let cert270 := (@fun (xarg4 : (@xarg1 cert15)) => (@xarg4));
      let cert278 := (@fun (xarg4 : (@xarg1 cert18)) => (@xarg4));
      let cert394 := (@fun (xarg2 : (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1))) => let cert228 :=
        (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
      let cert236 := (@Wiring.vac (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228);
      let cert268 := (@fun (xarg4 : (@_root_.PUnit)) => cert236);
      let cert340 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert20 cert236);
      (@fun (xarg3 : (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2))) => let cert272 :=
        (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@A));
      let cert273 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert15);
      let cert276 := (@Checks.richVac (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3));
      let cert279 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert18);
      (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert113 cert115 (@xarg1) (@xarg2) (@xarg3) cert224 (@fun
        (xarg4 : cert224) => let cert231 := ((((@xarg4)).1).1).1;
      let cert234 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 (@A) cert15 (cert231).1
        (cert231).2);
      let cert237 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert16 cert20 cert234
        cert236);
      let cert239 := ((((@xarg4)).1).2).1;
      let cert240 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert18 cert20 cert239
        cert236);
      let cert241 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert73 cert21 cert237
        cert240);
      let cert246 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 (@A) cert18
        ((((@xarg4)).2).1).1 ((((@xarg4)).2).1).2);
      let cert248 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert24 cert15 cert246
        (((@xarg4)).2).2);
      let cert249 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert74 cert25 cert241
        cert248);
      cert249) cert151 cert199 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert74 cert25 (@xarg1)
        (@xarg2) (@xarg3) cert221 cert223 (@fun (xarg4 : cert221) => let cert231 := ((((@xarg4)).1).1).1;
      (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert73 cert21 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert16 cert20 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert228 (@A) cert15 cert231 ((((@xarg4)).1).1).2) cert236) (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert18 cert20 (((@xarg4)).2).1 cert236))) (@fun (xarg4 :
        cert223) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert24 cert15 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 (@A) cert18 (((@xarg4)).1).1 (((@xarg4)).1).2)
        ((@xarg4)).2)) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert21 (@xarg1) (@xarg2)
        (@xarg3) cert218 cert220 (@fun (xarg4 : cert218) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) cert228 cert16 cert20 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 (@A)
        cert15 (((@xarg4)).1).1 (((@xarg4)).1).2) cert236)) (@fun (xarg4 : cert220) => (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert18 cert20 ((@xarg4)).1 cert236)) (@Checks.richPair (@R)
        (inferInstanceAs (@GateSystem (@R))) cert16 cert20 (@xarg1) (@xarg2) (@xarg3) cert216 (@_root_.PUnit) (@fun
        (xarg4 : cert216) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 (@A) cert15
        ((@xarg4)).1 ((@xarg4)).2)) cert268 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15
        (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert15) cert269 cert270 cert272 cert273) cert276)
        (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert18 cert20 (@xarg1) (@xarg2) (@xarg3) (@xarg1
        cert18) (@_root_.PUnit) cert278 cert268 cert279 cert276)) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem
        (@R))) cert24 cert15 (@xarg1) (@xarg2) (@xarg3) cert222 (@xarg1 cert15) (@fun (xarg4 : cert222) => (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 (@A) cert18 ((@xarg4)).1 ((@xarg4)).2)) cert270
        (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert18 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A))
        (@xarg1 cert18) cert269 cert278 cert272 cert279) cert273)) (@fun (xarg4 : cert224) => let cert231 :=
        ((((@xarg4)).1).1).1;
      let cert234 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 (@A) cert15 (cert231).1
        (cert231).2);
      let cert237 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert16 cert20 cert234
        cert236);
      let cert239 := ((((@xarg4)).1).2).1;
      let cert240 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert18 cert20 cert239
        cert236);
      let cert241 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert73 cert21 cert237
        cert240);
      let cert246 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 (@A) cert18
        ((((@xarg4)).2).1).1 ((((@xarg4)).2).1).2);
      let cert248 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert24 cert15 cert246
        (((@xarg4)).2).2);
      let cert249 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert74 cert25 cert241
        cert248);
      let cert291 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert16 cert18 cert234
        cert239);
      let cert292 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert15 cert20
        (((@xarg4)).2).2 cert236);
      let cert293 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert24 cert33 cert246
        cert292);
      let cert294 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert34 cert20 cert293
        cert236);
      let cert295 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert41 cert111 cert291
        cert294);
      let cert296 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert113 cert115 cert199
        cert249);
      let cert298 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 (@A) cert18 (cert231).1
        cert239);
      let cert299 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert24 cert15 cert298
        (cert231).2);
      let cert300 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert25 cert111 cert299
        cert294);
      let cert301 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert15 cert20 (cert231).2
        cert236);
      let cert302 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert24 cert33 cert298
        cert301);
      let cert303 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert34 cert20 cert302
        cert236);
      let cert306 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert16 cert21 cert234
        cert240);
      let cert307 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert22 cert20 cert306
        cert236);
      let cert308 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert20 cert21 cert236
        cert240);
      let cert309 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert16 cert75 cert234
        cert308);
      let cert312 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert21 cert20 cert240
        cert236);
      let cert313 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert16 cert78 cert234
        cert312);
      let cert324 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert25 cert20 cert299
        cert236);
      let cert328 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert18 cert15 cert239
        (cert231).2);
      let cert329 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 (@A) cert44 (cert231).1
        cert328);
      let cert330 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert18 cert15
        (cert231).1 cert239 (cert231).2);
      let cert331 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert15 cert18 (cert231).2
        cert239);
      let cert332 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 (@A) cert47 (cert231).1
        cert331);
      let cert333 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (cert231).1);
      let cert336 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert15 cert18
        (cert231).1 (cert231).2 cert239);
      let cert350 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert33 cert20 cert301
        cert236);
      let cert353 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert24 cert298);
      let cert355 := (@Wires.run_right (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 (cert231).2);
      let cert360 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert25 cert20 cert248
        cert236);
      let cert368 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert36 cert111 (@xarg1) (@xarg2)
        cert143 cert146 cert248 cert360 cert294 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert25
        (@xarg1) (@xarg2) cert142 cert360 cert248 (@Wires.run_right (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert25 cert248)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert20 cert34 cert20
        (@xarg1) (@xarg2) cert145 cert58 cert248 cert236 cert293 cert236 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert24 cert15 cert24 cert33 (@xarg1) (@xarg2) cert126 cert144 cert246 (((@xarg4)).2).2
        cert246 cert292 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert24 cert246)
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert15 (@xarg1) (@xarg2) cert137 cert292
        (((@xarg4)).2).2 (@Wires.run_right (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15
        (((@xarg4)).2).2))) cert340));
      (@_root_.Eq.trans (@xarg1 cert115) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert113
        cert115 cert151 cert249) cert295 cert296 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert113
        cert114 cert115 (@xarg1) (@xarg2) cert149 cert150 cert249 cert300 cert295 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert113 cert112 cert114 (@xarg1) (@xarg2) cert125 cert148 cert249 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert111 cert25 cert303 cert248) cert300 (@Checks.ev_par
        (@R) (inferInstanceAs (@GateSystem (@R))) cert74 cert25 cert111 cert25 (@xarg1) (@xarg2) cert123 cert124 cert241
        cert248 cert303 cert248 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert74 cert23 cert111 (@xarg1)
        (@xarg2) cert86 cert122 cert241 cert307 cert303 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert74
        cert76 cert23 (@xarg1) (@xarg2) cert77 cert85 cert241 cert309 cert307 (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert20 cert21 cert234 cert236 cert240) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert76 cert79 cert23 (@xarg1) (@xarg2) cert82 cert84 cert309 cert313 cert307
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert75 cert16 cert78 (@xarg1) (@xarg2) cert80
        cert81 cert234 cert308 cert234 cert312 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        cert16 cert234) (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert20 cert21
        cert236 cert240)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert79 (@xarg1) (@xarg2)
        cert83 cert307 cert313 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16
        cert21 cert20 cert234 cert240 cert236)))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert111
        cert23 (@xarg1) (@xarg2) cert121 cert303 cert307 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert34
        cert20 cert22 cert20 (@xarg1) (@xarg2) cert62 cert58 cert302 cert236 cert306 cert236 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert34 cert36 cert22 (@xarg1) (@xarg2) cert40 cert61 cert302 cert324 cert306
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert34 (@xarg1) (@xarg2) cert39 cert324 cert302
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert24 cert15 cert20 cert298
        (cert231).2 cert236)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert36 cert42 cert22 (@xarg1)
        (@xarg2) cert59 cert60 cert324 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert228 cert41
        cert20 cert291 cert236) cert306 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert20 cert41
        cert20 (@xarg1) (@xarg2) cert57 cert58 cert299 cert236 cert291 cert236 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert25 cert45 cert41 (@xarg1) (@xarg2) cert46 cert56 cert299 cert329 cert291 cert330
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert45 cert48 cert41 (@xarg1) (@xarg2) cert53 cert55
        cert329 cert332 cert291 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert44 (@A) cert47
        (@xarg1) (@xarg2) cert50 cert52 (cert231).1 cert328 (cert231).1 cert331 cert333 (@Wires.run_swap (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert18 cert15 cert239 (cert231).2)) (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert41 cert48 (@xarg1) (@xarg2) cert54 cert291 cert332 cert336))) cert340)
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert18 cert20 cert234
        cert239 cert236))) cert340))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert25
        cert248)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert111 cert25 cert25 cert111 (@xarg1)
        (@xarg2) cert141 cert147 cert303 cert248 cert299 cert294 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert111 cert134 cert25 (@xarg1) (@xarg2) cert135 cert140 cert303 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert228 cert24 cert133 cert298 cert350) cert299 (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert24 cert33 cert20 cert298 cert301 cert236)
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert133 cert24 cert15 (@xarg1) (@xarg2) cert126
        cert139 cert298 cert350 cert298 (cert231).2 cert353 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
        cert133 cert33 cert15 (@xarg1) (@xarg2) cert138 cert137 cert350 cert301 (cert231).2 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert33 cert20 cert15 cert20 (@xarg1) (@xarg2) cert137 cert58 cert301 cert236
        (cert231).2 cert236 cert355 cert340) cert355))) cert368)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem
        (@R))) cert115 cert114 (@xarg1) (@xarg2) cert132 cert295 cert300 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert41 cert111 cert25 cert111 (@xarg1) (@xarg2) cert130 cert131 cert291 cert294 cert299
        cert294 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert41 cert25 cert25 (@xarg1) (@xarg2) cert98
        cert129 cert291 cert299 cert299 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert41 cert48 cert25
        (@xarg1) (@xarg2) cert54 cert97 cert291 cert332 cert299 cert336 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert48 cert45 cert25 (@xarg1) (@xarg2) cert95 cert96 cert332 cert329 cert299 (@Checks.ev_par
        (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert47 (@A) cert44 (@xarg1) (@xarg2) cert50 cert94 (cert231).1
        cert331 (cert231).1 cert328 cert333 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        cert15 cert18 (cert231).2 cert239)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert45
        (@xarg1) (@xarg2) cert46 cert299 cert329 cert330))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R)))
        cert25 cert25 (@xarg1) (@xarg2) cert128 cert299 cert299 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R)))
        cert24 cert15 cert24 cert15 (@xarg1) (@xarg2) cert126 cert127 cert298 (cert231).2 cert298 (cert231).2 cert353
        (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 (cert231).2)))) (@Wires.run_id
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert111 cert294)))) (@_root_.Eq.symm (@xarg1 cert115)
        cert296 cert295 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert74 cert25 cert41 cert111 (@xarg1)
        (@xarg2) cert198 cert147 cert241 cert248 cert291 cert294 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
        (@R))) cert73 cert21 cert16 cert18 (@xarg1) (@xarg2) cert196 cert197 cert237 cert240 cert234 cert239
        (@Wires.run_right (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert234) (@Wires.run_right
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert18 cert239)) cert368)))))));
      cert394);
      let cert402 := (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert113 cert114);
      let cert403 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert113 cert115 cert114 cert151 cert132);
      let cert404 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert114);
      let cert405 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert113 cert114 cert114 cert149 cert404);
      let cert406 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert114 cert115 cert114 cert150 cert132);
      (@IsoPair.dist_eq (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert25 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert72 cert92 cert93 cert100 (inferInstanceAs (∀ (xarg1 : (@R)),
        (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@IsometricGates (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X) (inferInstanceAs (∀ (xarg1 : (@R)), (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))))) (@IsoPair.out (@R) (inferInstanceAs (@GateSystem (@R))) cert23
        cert25 cert112 cert113 cert114 cert115 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert72 cert92 cert93 cert100 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert111
        cert25 cert116 cert93) cert118 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert25 cert111
        cert93 cert116) cert120 cert125 cert132 cert148 cert151 (@IsoPair.start (@R) (inferInstanceAs (@GateSystem (@R)))
        cert111 cert74 cert23 cert25 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert116 cert91 cert72 cert92 cert93 cert121 cert86 cert125 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
        (@R))) cert34 cert20 cert22 cert20 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert62 cert58 cert70 cert68 cert71 cert68 (@_root_.Eq.refl (@X cert22) cert71) cert158) (@_root_.Eq.refl (@X
        cert23) cert92) (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert113 cert112)
        cert125)) (@IsoPair.start (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert41 cert25 cert111 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert93 cert99 cert93 cert100 cert116
        cert128 cert98 cert132 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert15 cert24 cert15 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert126 cert127 cert64 cert66 cert64
        cert66 cert167 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert66)) (@_root_.Eq.refl (@X cert25) cert100)
        (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert115 cert114) cert132))
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert111 cert25 cert25 cert111 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert141 cert147 cert116 cert93 cert93 cert116
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert111 cert134 cert25 (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert135 cert140 cert116 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) cert31 cert24 cert133 cert64 cert176) cert93 (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert24 cert33
        cert20 cert64 cert69 cert68) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert133 cert24
        cert15 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert126 cert139 cert64
        cert176 cert64 cert66 cert167 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert133 cert33 cert15
        (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert138 cert137 cert176 cert69
        cert66 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert20 cert15 cert20 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert137 cert58 cert69 cert68 cert66
        cert68 cert181 cert158) cert181))) cert193) (@Checks.ev_via (@R) (inferInstanceAs (@GateSystem (@R))) cert113
        cert115 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert151 cert199 cert118
        cert120 (@Coherent.ext (@R) (inferInstanceAs (@GateSystem (@R))) (inferInstanceAs (@Coherent (@R)
        (inferInstanceAs (@GateSystem (@R))))) cert113 cert115 cert151 cert199 cert395) (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert74 cert25 cert41 cert111 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert198 cert147 cert91 cert93 cert99 cert116 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert73 cert21 cert16 cert18 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert196 cert197 cert88 cert90 cert87 cert89 (@Wires.run_right (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert16 cert87) (@Wires.run_right (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert18 cert89)) cert193)) (@_root_.Eq.symm cert402 cert403
        cert149 (@_root_.Eq.trans cert402 cert403 cert405 cert149 (@_root_.Eq.trans cert402 cert403 (@GateSystem.seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert113 cert114 cert114 cert149 cert406) cert405 (@seq_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) cert113 cert114 cert115 cert114 (inferInstanceAs (@Coherent (@R)
        (inferInstanceAs (@GateSystem (@R))))) cert149 cert150 cert132) (@Checks.seqcongr (@R) (inferInstanceAs
        (@GateSystem (@R))) cert113 cert114 cert114 cert149 cert149 cert406 cert404 (@_root_.Eq.refl cert402 cert149)
        (@inv_seq_self (@R) (inferInstanceAs (@GateSystem (@R))) cert115 cert114 (inferInstanceAs (@Coherent (@R)
        (inferInstanceAs (@GateSystem (@R))))) cert132))) (@seq_id (@R) (inferInstanceAs (@GateSystem (@R))) cert113
        cert114 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert149))))))

private theorem delta_tens_eq (p p' : Particle X A) (q q' : Particle X B) :
    delta (p.tens q) (p'.tens q') =
      dist ((p.body ⊠ p'.bg) ⊠ q.body ⊠ q'.bg)
        (run wakeG (p'.body ⊠ p.bg) ⊠ run wakeG (q'.body ⊠ q.bg)) := by
  dsimp +instances only [delta, tens, weaveG, wakeG]
  exact (
      let cert9 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B));
      let cert17 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert20 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q));
      let cert21 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert20);
      let cert22 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert21);
      let cert24 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p'));
      let cert26 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q'));
      let cert27 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert26);
      let cert28 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert27);
      let cert29 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert17);
      let cert30 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert24);
      let cert31 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert20);
      let cert32 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert26);
      let cert33 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert32);
      let cert39 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))));
      let cert41 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert31);
      let cert43 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 (@B));
      let cert44 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert43 cert20);
      let cert47 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert29 (@B) cert20);
      let cert48 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert41 cert47);
      let cert49 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert17);
      let cert50 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert49 cert20);
      let cert52 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 (@B));
      let cert53 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert52);
      let cert54 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert17 (@B));
      let cert55 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert17);
      let cert56 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert55);
      let cert58 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
      let cert60 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert17 (@B));
      let cert61 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert52 (@A) cert55 cert58 cert60);
      let cert62 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) cert17);
      let cert63 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert49 cert56 cert62);
      let cert64 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert53 cert56 cert49 cert61 cert63);
      let cert65 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert43 cert53 cert49 cert54 cert64);
      let cert66 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert20);
      let cert67 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert43 cert20 cert49 cert20 cert65 cert66);
      let cert68 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert17 cert20);
      let cert69 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert50 cert22 cert67 cert68);
      let cert70 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert41 cert44 cert22 cert48 cert69);
      let cert72 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert73 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q));
      let cert74 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert29 cert31 cert72 cert73);
      let cert75 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert41 cert22 cert70 cert74);
      let cert77 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p'));
      let cert78 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q'));
      let cert79 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert24 cert26 cert77 cert78);
      let cert80 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert22 cert27 cert75 cert79);
      let cert81 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert27);
      let cert82 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert81 cert21);
      let cert83 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert21);
      let cert84 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert83);
      let cert85 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert27 cert21);
      let cert86 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert27);
      let cert87 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert86);
      let cert88 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert9);
      let cert89 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert21);
      let cert90 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert83 cert9 cert86 cert88 cert89);
      let cert91 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert21 cert27);
      let cert92 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert87 cert91);
      let cert93 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert84 cert87 cert28 cert90 cert92);
      let cert94 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert82 cert84 cert28 cert85 cert93);
      let cert95 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert24);
      let cert96 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert26);
      let cert97 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert96);
      let cert98 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert95 (@B));
      let cert99 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert98 cert26);
      let cert100 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert95 (@B) cert26);
      let cert101 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert99 cert97 cert100);
      let cert102 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert24);
      let cert103 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert102 cert26);
      let cert104 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert24 (@B));
      let cert105 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert104);
      let cert106 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert24 (@B));
      let cert107 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert24);
      let cert108 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert107);
      let cert109 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert24 (@B));
      let cert110 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert104 (@A) cert107 cert58 cert109);
      let cert111 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) cert24);
      let cert112 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert102 cert108 cert111);
      let cert113 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert105 cert108 cert102 cert110 cert112);
      let cert114 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert98 cert105 cert102 cert106 cert113);
      let cert115 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert26);
      let cert116 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert98 cert26 cert102 cert26 cert114
        cert115);
      let cert117 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert24 cert26);
      let cert118 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert99 cert103 cert81 cert116 cert117);
      let cert119 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert99 cert81 cert101 cert118);
      let cert120 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p'));
      let cert121 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q'));
      let cert122 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert95 cert96 cert120 cert121);
      let cert123 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert97 cert81 cert119 cert122);
      let cert124 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert125 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q));
      let cert126 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert17 cert20 cert124 cert125);
      let cert127 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert81 cert21 cert123 cert126);
      let cert128 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert82 cert28 cert94 cert127);
      let cert129 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert29 cert24 cert72 cert77);
      let cert130 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert31 cert26 cert73 cert78);
      let cert131 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert30 cert32 cert129 cert130);
      let cert132 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert17);
      let cert133 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert17);
      let cert134 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert133);
      let cert135 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert24 cert17);
      let cert136 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert24);
      let cert137 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert136);
      let cert138 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert17);
      let cert139 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert133 (@A) cert136 cert58 cert138);
      let cert140 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert17 cert24);
      let cert141 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert137 cert140);
      let cert142 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert134 cert137 cert30 cert139 cert141);
      let cert143 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert132 cert134 cert30 cert135 cert142);
      let cert144 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert95 cert17 cert120 cert124);
      let cert145 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert132 cert30 cert143 cert144);
      let cert146 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert20);
      let cert147 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert26 cert20);
      let cert148 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert147);
      let cert149 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert26 cert20);
      let cert150 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert26);
      let cert151 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert150);
      let cert152 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@B));
      let cert153 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert26 cert20);
      let cert154 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert147 (@B) cert150 cert152
        cert153);
      let cert155 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert20 cert26);
      let cert156 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert151 cert155);
      let cert157 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert148 cert151 cert32 cert154 cert156);
      let cert158 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert146 cert148 cert32 cert149 cert157);
      let cert159 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert96 cert20 cert121 cert125);
      let cert160 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert146 cert32 cert158 cert159);
      let cert161 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert30 cert32 cert145 cert160);
      let cert172 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert41 cert27);
      let cert173 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert172 cert33);
      let cert174 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert21);
      let cert175 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert33);
      let cert176 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert172);
      let cert177 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert132 cert146);
      let cert178 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert177 cert172);
      let cert179 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert41 cert27 cert74 cert79);
      let cert181 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert97 cert21 cert122 cert126);
      let cert182 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert174 cert33 cert181 cert131);
      let cert184 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert132 cert146 cert144 cert159);
      let cert185 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert177 cert172 cert184 cert179);
      let cert186 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert17);
      let cert187 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert20 cert17 cert20 cert186
        cert66);
      let cert188 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert21 cert81 cert21 cert119
        cert187);
      let cert189 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert82 cert28 cert188 cert94);
      let cert190 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert24);
      let cert191 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert26 cert24 cert26 cert190
        cert115);
      let cert192 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert41 cert27 cert22 cert27 cert70
        cert191);
      let cert193 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert172 cert28 cert192);
      let cert194 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert28 cert172 cert189 cert193);
      let cert195 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert33);
      let cert196 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert33 cert172 cert33 cert194
        cert195);
      let cert197 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert132 cert146 cert30 cert32 cert143
        cert158);
      let cert198 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert29);
      let cert199 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert24 cert29 cert24 cert198
        cert190);
      let cert200 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert31);
      let cert201 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert26 cert31 cert26 cert200
        cert115);
      let cert202 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert32 cert30 cert32 cert199
        cert201);
      let cert203 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert33 cert202);
      let cert204 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert177 cert33 cert33 cert197 cert203);
      let cert205 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert172);
      let cert206 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert177 cert172 cert33 cert172 cert204
        cert205);
      let cert207 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32);
      let cert208 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert207);
      let cert209 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert27);
      let cert210 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert209);
      let cert211 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert31 cert27);
      let cert212 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert24);
      let cert213 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert212 cert26);
      let cert214 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert24 cert26);
      let cert215 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert213 cert209 cert214);
      let cert216 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert31);
      let cert217 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert216 cert26);
      let cert218 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert24);
      let cert219 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert212 cert26 cert216 cert26 cert218
        cert115);
      let cert220 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert31 cert26);
      let cert221 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert213 cert217 cert207 cert219 cert220);
      let cert222 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert209 cert213 cert207 cert215 cert221);
      let cert223 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert209 cert29 cert207 cert198
        cert222);
      let cert224 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert172 cert210 cert208 cert211 cert223);
      let cert225 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert24 cert32);
      let cert226 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert208 cert225);
      let cert227 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert172 cert208 cert33 cert224 cert226);
      let cert228 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert217 cert207 cert220);
      let cert229 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert31);
      let cert230 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert216 cert26 cert212 cert26 cert229
        cert115);
      let cert231 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert217 cert213 cert209 cert230 cert214);
      let cert232 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert207 cert217 cert209 cert228 cert231);
      let cert233 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert207 cert29 cert209 cert198
        cert232);
      let cert234 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert208 cert210 cert225 cert233);
      let cert235 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert172 cert210 cert211);
      let cert236 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert210 cert172 cert234 cert235);
      let cert237 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert172 cert33 cert33 cert172 cert227
        cert236);
      let cert238 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert175 cert173 cert176 cert196 cert237);
      let cert239 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert178 cert176 cert206);
      let cert240 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert175 cert176 cert178 cert238 cert239);
      let cert247 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert24 cert77);
      let cert248 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert26 cert78);
      let cert255 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert20 cert125);
      let cert264 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert29 cert72);
      let cert278 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert24 cert32 cert77 cert130);
      let cert279 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert29 cert207 cert72 cert278);
      let cert280 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert31 cert27 cert73 cert79);
      let cert281 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert29 cert209 cert72 cert280);
      let cert283 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert29 cert31 cert27 cert72 cert73 cert79);
      let cert284 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert31 cert24 cert73 cert77);
      let cert285 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert212 cert26 cert284 cert78);
      let cert287 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert31 cert24 cert26 cert73 cert77 cert78);
      let cert289 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert24 cert31 cert77 cert73);
      let cert290 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert216 cert26 cert289 cert78);
      let cert294 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert24 cert31 cert26 cert77 cert73 cert78);
      let cert299 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert29 cert24 cert32 cert72 cert77 cert130);
      let cert310 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert210 cert172 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert234 cert235 cert131 cert281 cert179
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert208 cert210 (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert225 cert233 cert131 cert279 cert281 cert299 (@Checks.ev_par
        (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert207 cert29 cert209 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert198 cert232 cert72 cert278 cert72 cert280 cert264 (@Checks.ev_seq
        (@R) (inferInstanceAs (@GateSystem (@R))) cert207 cert217 cert209 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert228 cert231 cert278 cert290 cert280 (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert217 cert207 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert220 cert290 cert278 cert294) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert217 cert213 cert209 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert230 cert214 cert290 cert285 cert280 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert216 cert26
        cert212 cert26 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert229 cert115
        cert289 cert78 cert284 cert78 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert24 cert31 cert77 cert73) cert248) cert287))))
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert172 cert210 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert211 cert179 cert281 cert283));
      let cert313 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert146);
      let cert314 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert313);
      let cert315 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert21);
      let cert316 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert315);
      let cert317 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert96 cert21);
      let cert318 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert95);
      let cert319 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert17);
      let cert320 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert319 cert20);
      let cert321 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert17 cert20);
      let cert322 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert320 cert315 cert321);
      let cert323 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert96);
      let cert324 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert323 cert20);
      let cert325 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert17);
      let cert326 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert319 cert20 cert323 cert20 cert325
        cert66);
      let cert327 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert96 cert20);
      let cert328 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert320 cert324 cert313 cert326 cert327);
      let cert329 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert315 cert320 cert313 cert322 cert328);
      let cert330 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert315 cert95 cert313 cert318
        cert329);
      let cert331 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert316 cert314 cert317 cert330);
      let cert332 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert17 cert146);
      let cert333 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert177 cert314 cert332);
      let cert334 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert314 cert177 cert331 cert333);
      let cert335 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert33 cert177 cert172 cert334
        cert236);
      let cert674 := (@fun (xarg1 : (∀ (xarg1 : (@R)), (Sort 1))) => let cert352 := (@_root_.Prod (@xarg1 (@A)) (@xarg1
        cert24));
      let cert355 := (@_root_.Prod (@xarg1 (@B)) (@xarg1 cert26));
      let cert356 := (@_root_.Prod cert352 cert355);
      let cert359 := (@_root_.Prod (@xarg1 cert17) (@xarg1 cert20));
      let cert360 := (@_root_.Prod cert356 cert359);
      let cert361 := (@_root_.Prod (@xarg1 (@A)) (@xarg1 cert17));
      let cert362 := (@_root_.Prod cert361 (@xarg1 cert24));
      let cert363 := (@_root_.Prod (@xarg1 (@B)) (@xarg1 cert20));
      let cert364 := (@_root_.Prod cert363 (@xarg1 cert26));
      let cert365 := (@_root_.Prod cert362 cert364);
      let cert366 := (@_root_.Prod cert360 cert365);
      let cert428 := (@fun (xarg4 : (@xarg1 (@A))) => (@xarg4));
      let cert429 := (@fun (xarg4 : (@xarg1 cert24)) => (@xarg4));
      let cert434 := (@fun (xarg4 : (@xarg1 (@B))) => (@xarg4));
      let cert435 := (@fun (xarg4 : (@xarg1 cert26)) => (@xarg4));
      let cert440 := (@fun (xarg4 : (@xarg1 cert17)) => (@xarg4));
      let cert441 := (@fun (xarg4 : (@xarg1 cert20)) => (@xarg4));
      let cert673 := (@fun (xarg2 : (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1))) => let cert370 :=
        (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
      (@fun (xarg3 : (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2))) => let cert431 :=
        (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@A));
      let cert432 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert24);
      let cert436 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@B));
      let cert437 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert26);
      let cert442 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert17);
      let cert443 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert20);
      (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert175 cert178 (@xarg1) (@xarg2) (@xarg3) cert366 (@fun
        (xarg4 : cert366) => let cert373 := ((((@xarg4)).1).1).1;
      let cert376 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert24 (cert373).1
        (cert373).2);
      let cert377 := ((((@xarg4)).1).1).2;
      let cert380 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@B) cert26 (cert377).1
        (cert377).2);
      let cert381 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert95 cert96 cert376
        cert380);
      let cert383 := ((((@xarg4)).1).2).1;
      let cert384 := ((((@xarg4)).1).2).2;
      let cert385 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert17 cert20 cert383
        cert384);
      let cert386 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert97 cert21 cert381
        cert385);
      let cert389 := ((((@xarg4)).2).1).1;
      let cert392 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert17 (cert389).1
        (cert389).2);
      let cert393 := ((((@xarg4)).2).1).2;
      let cert396 := ((((@xarg4)).2).2).1;
      let cert399 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@B) cert20 (cert396).1
        (cert396).2);
      let cert400 := ((((@xarg4)).2).2).2;
      let cert401 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert31 cert26 cert399
        cert400);
      let cert402 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert30 cert32 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert29 cert24 cert392 cert393) cert401);
      let cert403 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert174 cert33 cert386
        cert402);
      cert403) cert240 cert335 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert33 (@xarg1)
        (@xarg2) (@xarg3) cert360 cert365 (@fun (xarg4 : cert360) => let cert373 := ((((@xarg4)).1).1).1;
      let cert377 := ((((@xarg4)).1).1).2;
      let cert383 := ((((@xarg4)).1).2).1;
      let cert384 := ((((@xarg4)).1).2).2;
      (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert97 cert21 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert95 cert96 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert370 (@A) cert24 cert373 cert377) (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert370 (@B) cert26 cert383 cert384)) (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert370 cert17 cert20 (((@xarg4)).2).1 (((@xarg4)).2).2))) (@fun (xarg4 : cert365)
        => let cert373 := ((((@xarg4)).1).1).1;
      let cert377 := ((((@xarg4)).1).1).2;
      let cert389 := ((((@xarg4)).2).1).1;
      let cert393 := ((((@xarg4)).2).1).2;
      (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert30 cert32 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert29 cert24 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert370 (@A) cert17 cert373 cert377) (((@xarg4)).1).2) (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert31 cert26 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert370 (@B) cert20 cert389 cert393) (((@xarg4)).2).2))) (@Checks.richPair (@R)
        (inferInstanceAs (@GateSystem (@R))) cert97 cert21 (@xarg1) (@xarg2) (@xarg3) cert356 cert359 (@fun (xarg4 :
        cert356) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert95 cert96 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert24 (((@xarg4)).1).1 (((@xarg4)).1).2)
        (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@B) cert26 (((@xarg4)).2).1
        (((@xarg4)).2).2))) (@fun (xarg4 : cert359) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        cert370 cert17 cert20 ((@xarg4)).1 ((@xarg4)).2)) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R)))
        cert95 cert96 (@xarg1) (@xarg2) (@xarg3) cert352 cert355 (@fun (xarg4 : cert352) => (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert24 ((@xarg4)).1 ((@xarg4)).2)) (@fun (xarg4 :
        cert355) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@B) cert26 ((@xarg4)).1
        ((@xarg4)).2)) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert24 (@xarg1) (@xarg2) (@xarg3)
        (@xarg1 (@A)) (@xarg1 cert24) cert428 cert429 cert431 cert432) (@Checks.richPair (@R) (inferInstanceAs
        (@GateSystem (@R))) (@B) cert26 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@B)) (@xarg1 cert26) cert434 cert435 cert436
        cert437)) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert20 (@xarg1) (@xarg2) (@xarg3)
        (@xarg1 cert17) (@xarg1 cert20) cert440 cert441 cert442 cert443)) (@Checks.richPair (@R) (inferInstanceAs
        (@GateSystem (@R))) cert30 cert32 (@xarg1) (@xarg2) (@xarg3) cert362 cert364 (@fun (xarg4 : cert362) =>
        (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert29 cert24 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert17 (((@xarg4)).1).1 (((@xarg4)).1).2)
        ((@xarg4)).2)) (@fun (xarg4 : cert364) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        cert370 cert31 cert26 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@B) cert20
        (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2)) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R)))
        cert29 cert24 (@xarg1) (@xarg2) (@xarg3) cert361 (@xarg1 cert24) (@fun (xarg4 : cert361) => (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert17 ((@xarg4)).1 ((@xarg4)).2)) cert429
        (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert17 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A))
        (@xarg1 cert17) cert428 cert440 cert431 cert442) cert432) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem
        (@R))) cert31 cert26 (@xarg1) (@xarg2) (@xarg3) cert363 (@xarg1 cert26) (@fun (xarg4 : cert363) => (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@B) cert20 ((@xarg4)).1 ((@xarg4)).2)) cert435
        (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert20 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@B))
        (@xarg1 cert20) cert434 cert441 cert436 cert443) cert437))) (@fun (xarg4 : cert366) => let cert373 :=
        ((((@xarg4)).1).1).1;
      let cert376 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert24 (cert373).1
        (cert373).2);
      let cert377 := ((((@xarg4)).1).1).2;
      let cert380 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@B) cert26 (cert377).1
        (cert377).2);
      let cert381 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert95 cert96 cert376
        cert380);
      let cert383 := ((((@xarg4)).1).2).1;
      let cert384 := ((((@xarg4)).1).2).2;
      let cert385 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert17 cert20 cert383
        cert384);
      let cert386 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert97 cert21 cert381
        cert385);
      let cert389 := ((((@xarg4)).2).1).1;
      let cert392 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert17 (cert389).1
        (cert389).2);
      let cert393 := ((((@xarg4)).2).1).2;
      let cert396 := ((((@xarg4)).2).2).1;
      let cert399 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@B) cert20 (cert396).1
        (cert396).2);
      let cert400 := ((((@xarg4)).2).2).2;
      let cert401 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert31 cert26 cert399
        cert400);
      let cert402 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert30 cert32 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert29 cert24 cert392 cert393) cert401);
      let cert403 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert174 cert33 cert386
        cert402);
      let cert466 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert95 cert17 cert376
        cert383);
      let cert467 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert96 cert20 cert380
        cert384);
      let cert468 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert132 cert146 cert466
        cert467);
      let cert470 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert24 cert26 cert393
        cert400);
      let cert471 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert41 cert27 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert29 cert31 cert392 cert399) cert470);
      let cert472 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert177 cert172 cert468
        cert471);
      let cert473 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert175 cert178 cert335
        cert403);
      let cert475 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert17 (cert373).1
        cert383);
      let cert476 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert29 cert24 cert475
        (cert373).2);
      let cert477 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@B) cert20 (cert377).1
        cert384);
      let cert478 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert31 cert26 cert477
        (cert377).2);
      let cert479 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert30 cert32 cert476
        cert478);
      let cert480 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert33 cert172 cert479
        cert471);
      let cert481 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert29 cert31 cert475
        cert477);
      let cert482 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert24 cert26 (cert373).2
        (cert377).2);
      let cert483 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert41 cert27 cert481
        cert482);
      let cert486 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) (@B) (cert373).1
        (cert377).1);
      let cert487 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert9 cert21 cert486
        cert385);
      let cert488 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert22 cert27 cert487
        cert482);
      let cert489 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert9 cert27 cert486
        cert482);
      let cert490 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert81 cert21 cert489
        cert385);
      let cert491 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert95 (@B) cert376
        (cert377).1);
      let cert492 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert98 cert26 cert491
        (cert377).2);
      let cert497 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert9 cert24 cert486
        (cert373).2);
      let cert499 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert24 (@B) (cert373).2
        (cert377).1);
      let cert500 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert104 (cert373).1
        cert499);
      let cert502 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@B) cert24 (cert377).1
        (cert373).2);
      let cert503 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert107 (cert373).1
        cert502);
      let cert505 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (cert373).1);
      let cert513 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert26 (cert377).2);
      let cert519 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert20 cert384);
      let cert522 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert27 cert21 cert482
        cert385);
      let cert523 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert9 cert83 cert486
        cert522);
      let cert525 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert21 cert27 cert385
        cert482);
      let cert526 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert9 cert86 cert486
        cert525);
      let cert535 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert29 (@B) cert475
        (cert377).1);
      let cert536 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert43 cert20 cert535
        cert384);
      let cert539 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert9 cert17 cert486
        cert383);
      let cert541 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert17 (@B) cert383
        (cert377).1);
      let cert542 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert52 (cert373).1
        cert541);
      let cert544 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@B) cert17 (cert377).1
        cert383);
      let cert545 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert55 (cert373).1
        cert544);
      let cert556 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert24 (cert373).2);
      let cert563 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert24 cert32 (cert373).2
        cert478);
      let cert564 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert29 cert207 cert475
        cert563);
      let cert565 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert31 cert27 cert477
        cert482);
      let cert568 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert29 cert475);
      let cert569 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert31 cert24 cert477
        (cert373).2);
      let cert570 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert212 cert26 cert569
        (cert377).2);
      let cert573 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert24 cert31 (cert373).2
        cert477);
      let cert585 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert31 cert27 cert399
        cert470);
      let cert586 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert29 cert209 cert392
        cert585);
      let cert587 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert24 cert32 cert393
        cert401);
      let cert591 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert24 cert31 cert393
        cert399);
      let cert592 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert216 cert26 cert591
        cert400);
      let cert595 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert31 cert24 cert399
        cert393);
      let cert607 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert210 cert172 (@xarg1) (@xarg2)
        cert234 cert235 cert402 cert586 cert471 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert208
        cert210 (@xarg1) (@xarg2) cert225 cert233 cert402 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) cert370 cert29 cert207 cert392 cert587) cert586 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) (@xarg2) cert29 cert24 cert32 cert392 cert393 cert401) (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert29 cert207 cert29 cert209 (@xarg1) (@xarg2) cert198 cert232 cert392 cert587 cert392
        cert585 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert29 cert392)
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert207 cert217 cert209 (@xarg1) (@xarg2) cert228
        cert231 cert587 cert592 cert585 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert217 cert207
        (@xarg1) (@xarg2) cert220 cert592 cert587 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert24 cert31 cert26 cert393 cert399 cert400)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
        cert217 cert213 cert209 (@xarg1) (@xarg2) cert230 cert214 cert592 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert370 cert212 cert26 cert595 cert400) cert585 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert216 cert26 cert212 cert26 (@xarg1) (@xarg2) cert229 cert115 cert591
        cert400 cert595 cert400 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert24
        cert31 cert393 cert399) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert26
        cert400)) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert31 cert24 cert26
        cert399 cert393 cert400))))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert172 cert210 (@xarg1)
        (@xarg2) cert211 cert471 cert586 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        cert29 cert31 cert27 cert392 cert399 cert470)));
      let cert610 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert24 cert17 (cert373).2
        cert383);
      let cert611 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert133 (cert373).1
        cert610);
      let cert613 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert17 cert24 cert383
        (cert373).2);
      let cert614 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@A) cert136 (cert373).1
        cert613);
      let cert621 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert26 cert20 (cert377).2
        cert384);
      let cert622 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@B) cert147 (cert377).1
        cert621);
      let cert624 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert20 cert26 cert384
        (cert377).2);
      let cert625 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 (@B) cert150 (cert377).1
        cert624);
      let cert645 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert17 cert146 cert383
        cert467);
      let cert646 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert95 cert313 cert376
        cert645);
      let cert647 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert96 cert21 cert380
        cert385);
      let cert651 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert96 cert17 cert380
        cert383);
      let cert652 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert319 cert20 cert651
        cert384);
      let cert655 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert17 cert96 cert383
        cert380);
      (@_root_.Eq.trans (@xarg1 cert178) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert175
        cert178 cert240 cert403) cert472 cert473 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert175
        cert176 cert178 (@xarg1) (@xarg2) cert238 cert239 cert403 cert480 cert472 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert175 cert173 cert176 (@xarg1) (@xarg2) cert196 cert237 cert403 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert172 cert33 cert483 cert402) cert480 (@Checks.ev_par
        (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert33 cert172 cert33 (@xarg1) (@xarg2) cert194 cert195 cert386
        cert402 cert483 cert402 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert28 cert172 (@xarg1)
        (@xarg2) cert189 cert193 cert386 cert488 cert483 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
        cert174 cert82 cert28 (@xarg1) (@xarg2) cert188 cert94 cert386 cert490 cert488 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert97 cert21 cert81 cert21 (@xarg1) (@xarg2) cert119 cert187 cert381
        cert385 cert489 cert385 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert99 cert81 (@xarg1)
        (@xarg2) cert101 cert118 cert381 cert492 cert489 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert99
        cert97 (@xarg1) (@xarg2) cert100 cert492 cert381 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert95 (@B) cert26 cert376 (cert377).1 (cert377).2)) (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert99 cert103 cert81 (@xarg1) (@xarg2) cert116 cert117 cert492 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert102 cert26 cert497 (cert377).2) cert489 (@Checks.ev_par
        (@R) (inferInstanceAs (@GateSystem (@R))) cert98 cert26 cert102 cert26 (@xarg1) (@xarg2) cert114 cert115 cert491
        (cert377).2 cert497 (cert377).2 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert98 cert105 cert102
        (@xarg1) (@xarg2) cert106 cert113 cert491 cert500 cert497 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) (@xarg2) (@A) cert24 (@B) (cert373).1 (cert373).2 (cert377).1) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert105 cert108 cert102 (@xarg1) (@xarg2) cert110 cert112 cert500 cert503
        cert497 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert104 (@A) cert107 (@xarg1) (@xarg2)
        cert58 cert109 (cert373).1 cert499 (cert373).1 cert502 cert505 (@Wires.run_swap (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert24 (@B) (cert373).2 (cert377).1)) (@Checks.ev_inv (@R) (inferInstanceAs
        (@GateSystem (@R))) cert102 cert108 (@xarg1) (@xarg2) cert111 cert497 cert503 (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (@B) cert24 (cert373).1 (cert377).1 (cert373).2))))
        cert513) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert9 cert24 cert26
        cert486 (cert373).2 (cert377).2))) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert20 cert17
        cert20 (@xarg1) (@xarg2) cert186 cert66 cert383 cert384 cert383 cert384 (@Wires.run_id (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert17 cert383) cert519)) (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert82 cert84 cert28 (@xarg1) (@xarg2) cert85 cert93 cert490 cert523 cert488
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert9 cert27 cert21 cert486 cert482
        cert385) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert84 cert87 cert28 (@xarg1) (@xarg2) cert90
        cert92 cert523 cert526 cert488 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert83 cert9
        cert86 (@xarg1) (@xarg2) cert88 cert89 cert486 cert522 cert486 cert525 (@Wires.run_id (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert9 cert486) (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert27 cert21 cert482 cert385)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R)))
        cert28 cert87 (@xarg1) (@xarg2) cert91 cert488 cert526 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) (@xarg2) cert9 cert21 cert27 cert486 cert385 cert482))))) (@Checks.ev_inv (@R) (inferInstanceAs
        (@GateSystem (@R))) cert172 cert28 (@xarg1) (@xarg2) cert192 cert483 cert488 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert41 cert27 cert22 cert27 (@xarg1) (@xarg2) cert70 cert191 cert481 cert482
        cert487 cert482 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert41 cert44 cert22 (@xarg1) (@xarg2)
        cert48 cert69 cert481 cert536 cert487 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert41
        (@xarg1) (@xarg2) cert47 cert536 cert481 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert29 (@B) cert20 cert475 (cert377).1 cert384)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert44 cert50 cert22 (@xarg1) (@xarg2) cert67 cert68 cert536 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert370 cert49 cert20 cert539 cert384) cert487 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert43 cert20 cert49 cert20 (@xarg1) (@xarg2) cert65 cert66 cert535 cert384 cert539 cert384
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert43 cert53 cert49 (@xarg1) (@xarg2) cert54 cert64
        cert535 cert542 cert539 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert17
        (@B) (cert373).1 cert383 (cert377).1) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert53 cert56
        cert49 (@xarg1) (@xarg2) cert61 cert63 cert542 cert545 cert539 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
        (@R))) (@A) cert52 (@A) cert55 (@xarg1) (@xarg2) cert58 cert60 (cert373).1 cert541 (cert373).1 cert544 cert505
        (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert17 (@B) cert383 (cert377).1))
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert49 cert56 (@xarg1) (@xarg2) cert62 cert539 cert545
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (@B) cert17 (cert373).1
        (cert377).1 cert383)))) cert519) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        cert9 cert17 cert20 cert486 cert383 cert384))) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert24
        cert26 cert24 cert26 (@xarg1) (@xarg2) cert190 cert115 (cert373).2 (cert377).2 (cert373).2 (cert377).2 cert556
        cert513)))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert33 cert402))
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert172 cert33 cert33 cert172 (@xarg1) (@xarg2) cert227
        cert236 cert483 cert402 cert479 cert471 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert172 cert208
        cert33 (@xarg1) (@xarg2) cert224 cert226 cert483 cert564 cert479 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert172 cert210 cert208 (@xarg1) (@xarg2) cert211 cert223 cert483 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert29 cert209 cert475 cert565) cert564 (@Wires.run_assoc
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert29 cert31 cert27 cert475 cert477 cert482)
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert209 cert29 cert207 (@xarg1) (@xarg2) cert198
        cert222 cert475 cert565 cert475 cert563 cert568 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert209
        cert213 cert207 (@xarg1) (@xarg2) cert215 cert221 cert565 cert570 cert563 (@Checks.ev_inv (@R) (inferInstanceAs
        (@GateSystem (@R))) cert213 cert209 (@xarg1) (@xarg2) cert214 cert570 cert565 (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert31 cert24 cert26 cert477 (cert373).2 (cert377).2))
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert213 cert217 cert207 (@xarg1) (@xarg2) cert219
        cert220 cert570 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert216 cert26 cert573
        (cert377).2) cert563 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert212 cert26 cert216 cert26
        (@xarg1) (@xarg2) cert218 cert115 cert569 (cert377).2 cert573 (cert377).2 (@Wires.run_swap (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert31 cert24 cert477 (cert373).2) cert513) (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert24 cert31 cert26 (cert373).2 cert477 (cert377).2)))))
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert208 (@xarg1) (@xarg2) cert225 cert479
        cert564 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert29 cert24 cert32
        cert475 (cert373).2 cert478))) cert607)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert178
        cert176 (@xarg1) (@xarg2) cert206 cert472 cert480 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R)))
        cert177 cert172 cert33 cert172 (@xarg1) (@xarg2) cert204 cert205 cert468 cert471 cert479 cert471 (@Checks.ev_seq
        (@R) (inferInstanceAs (@GateSystem (@R))) cert177 cert33 cert33 (@xarg1) (@xarg2) cert197 cert203 cert468 cert479
        cert479 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert132 cert146 cert30 cert32 (@xarg1) (@xarg2)
        cert143 cert158 cert466 cert467 cert476 cert478 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert132
        cert134 cert30 (@xarg1) (@xarg2) cert135 cert142 cert466 cert611 cert476 (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert24 cert17 (cert373).1 (cert373).2 cert383) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert134 cert137 cert30 (@xarg1) (@xarg2) cert139 cert141 cert611 cert614
        cert476 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert133 (@A) cert136 (@xarg1) (@xarg2)
        cert58 cert138 (cert373).1 cert610 (cert373).1 cert613 cert505 (@Wires.run_swap (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert24 cert17 (cert373).2 cert383)) (@Checks.ev_inv (@R) (inferInstanceAs
        (@GateSystem (@R))) cert30 cert137 (@xarg1) (@xarg2) cert140 cert476 cert614 (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert17 cert24 (cert373).1 cert383 (cert373).2))))
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert146 cert148 cert32 (@xarg1) (@xarg2) cert149
        cert157 cert467 cert622 cert478 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        (@B) cert26 cert20 (cert377).1 (cert377).2 cert384) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
        cert148 cert151 cert32 (@xarg1) (@xarg2) cert154 cert156 cert622 cert625 cert478 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) (@B) cert147 (@B) cert150 (@xarg1) (@xarg2) cert152 cert153 (cert377).1
        cert621 (cert377).1 cert624 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@B)
        (cert377).1) (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert26 cert20
        (cert377).2 cert384)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert151 (@xarg1) (@xarg2)
        cert155 cert478 cert625 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) cert20
        cert26 (cert377).1 cert384 (cert377).2))))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert33
        cert33 (@xarg1) (@xarg2) cert202 cert479 cert479 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert30
        cert32 cert30 cert32 (@xarg1) (@xarg2) cert199 cert201 cert476 cert478 cert476 cert478 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert29 cert24 cert29 cert24 (@xarg1) (@xarg2) cert198 cert190 cert475
        (cert373).2 cert475 (cert373).2 cert568 cert556) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert31
        cert26 cert31 cert26 (@xarg1) (@xarg2) cert200 cert115 cert477 (cert377).2 cert477 (cert377).2 (@Wires.run_id
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert31 cert477) cert513)))) (@Wires.run_id (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert172 cert471)))) (@_root_.Eq.symm (@xarg1 cert178)
        cert473 cert472 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert33 cert177 cert172 (@xarg1)
        (@xarg2) cert334 cert236 cert386 cert402 cert468 cert471 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert174 cert314 cert177 (@xarg1) (@xarg2) cert331 cert333 cert386 cert646 cert468 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert174 cert316 cert314 (@xarg1) (@xarg2) cert317 cert330 cert386
        (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert95 cert315 cert376 cert647) cert646
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert95 cert96 cert21 cert376
        cert380 cert385) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert315 cert95 cert313 (@xarg1)
        (@xarg2) cert318 cert329 cert376 cert647 cert376 cert645 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert95 cert376) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert315 cert320
        cert313 (@xarg1) (@xarg2) cert322 cert328 cert647 cert652 cert645 (@Checks.ev_inv (@R) (inferInstanceAs
        (@GateSystem (@R))) cert320 cert315 (@xarg1) (@xarg2) cert321 cert652 cert647 (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert96 cert17 cert20 cert380 cert383 cert384))
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert320 cert324 cert313 (@xarg1) (@xarg2) cert326
        cert327 cert652 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert370 cert323 cert20 cert655
        cert384) cert645 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert319 cert20 cert323 cert20 (@xarg1)
        (@xarg2) cert325 cert66 cert651 cert384 cert655 cert384 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) (@xarg2) cert96 cert17 cert380 cert383) cert519) (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert17 cert96 cert20 cert383 cert380 cert384))))) (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert177 cert314 (@xarg1) (@xarg2) cert332 cert468 cert646 (@Wires.run_assoc
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert95 cert17 cert146 cert376 cert383 cert467)))
        cert607)))))));
      cert673);
      let cert676 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert17 cert146 cert124 cert159);
      let cert677 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert95 cert313 cert120 cert676);
      let cert678 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert96 cert21 cert121 cert126);
      let cert682 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert96 cert17 cert121 cert124);
      let cert683 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert319 cert20 cert682 cert125);
      let cert686 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert17 cert96 cert124 cert121);
      let cert700 := (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert175 cert176);
      let cert701 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert175 cert178 cert176 cert240 cert206);
      let cert702 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert176);
      let cert703 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert175 cert176 cert176 cert238 cert702);
      let cert704 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert176 cert178 cert176 cert239 cert206);
      (@IsoPair.dist_eq (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert33 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert80 cert128 cert131 cert161 (inferInstanceAs (∀ (xarg1 : (@R)),
        (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@IsometricGates (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X) (inferInstanceAs (∀ (xarg1 : (@R)), (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))))) (@IsoPair.out (@R) (inferInstanceAs (@GateSystem (@R))) cert28
        cert33 cert173 cert175 cert176 cert178 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert80 cert128 cert131 cert161 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert172
        cert33 cert179 cert131) cert182 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert39 cert33
        cert172 cert131 cert179) cert185 cert196 cert206 cert237 cert240 (@IsoPair.start (@R) (inferInstanceAs
        (@GateSystem (@R))) cert172 cert174 cert28 cert33 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert179 cert181 cert80 cert128 cert131 cert192 cert189 cert196 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert41 cert27 cert22 cert27 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert70 cert191 cert74 cert79 cert75 cert79 (@_root_.Eq.refl (@X
        cert22) cert75) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert26 cert24 cert26 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert190 cert115 cert77 cert78 cert77
        cert78 cert247 cert248)) (@Checks.ev_compile (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert82 cert28 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert188 cert181 cert127 cert94
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert21 cert81 cert21 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert119 cert187 cert122 cert126 cert123 cert126
        (@_root_.Eq.refl (@X cert81) cert123) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert20
        cert17 cert20 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert186 cert66
        cert124 cert125 cert124 cert125 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert17 cert124) cert255))) (@_root_.Eq.refl
        (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert175 cert173) cert196)) (@IsoPair.start (@R)
        (inferInstanceAs (@GateSystem (@R))) cert33 cert177 cert33 cert172 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert131 cert184 cert131 cert161 cert179 cert202 cert197 cert206
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert32 cert30 cert32 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert199 cert201 cert129 cert130 cert129 cert130
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert24 cert29 cert24 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert198 cert190 cert72 cert77 cert72 cert77 cert264
        cert247) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert31 cert26 cert31 cert26 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert200 cert115 cert73 cert78 cert73
        cert78 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert31 cert73) cert248)) (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert132 cert146 cert30 cert32 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert143 cert158 cert144 cert159 cert145 cert160 (@_root_.Eq.refl (@X cert30) cert145)
        (@_root_.Eq.refl (@X cert32) cert160)) (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem
        (@R))) cert178 cert176) cert206)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert172 cert33 cert33
        cert172 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert227 cert236 cert179
        cert131 cert131 cert179 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert172 cert208 cert33 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert224 cert226 cert179 cert279 cert131
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert172 cert210 cert208 (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert211 cert223 cert179 cert281 cert279 cert283 (@Checks.ev_par
        (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert209 cert29 cert207 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert198 cert222 cert72 cert280 cert72 cert278 cert264 (@Checks.ev_seq
        (@R) (inferInstanceAs (@GateSystem (@R))) cert209 cert213 cert207 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert215 cert221 cert280 cert285 cert278 (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert213 cert209 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert214 cert285 cert280 cert287) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert213 cert217 cert207 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert219 cert220 cert285 cert290 cert278 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert212 cert26
        cert216 cert26 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert218 cert115
        cert284 cert78 cert289 cert78 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert31 cert24 cert73 cert77) cert248) cert294))))
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert208 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert225 cert131 cert279 cert299)) cert310) (@Checks.ev_via (@R)
        (inferInstanceAs (@GateSystem (@R))) cert175 cert178 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert240 cert335 cert182 cert185 (@Coherent.ext (@R) (inferInstanceAs (@GateSystem
        (@R))) (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert175 cert178 cert240 cert335
        cert674) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert33 cert177 cert172 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert334 cert236 cert181 cert131 cert184
        cert179 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert314 cert177 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert331 cert333 cert181 cert677 cert184 (@Checks.ev_seq
        (@R) (inferInstanceAs (@GateSystem (@R))) cert174 cert316 cert314 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert317 cert330 cert181 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) cert39 cert95 cert315 cert120 cert678) cert677 (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert95 cert96
        cert21 cert120 cert121 cert126) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert315 cert95
        cert313 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert318 cert329 cert120
        cert678 cert120 cert676 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert95 cert120) (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert315 cert320 cert313 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem
        (@R))) (@X))) cert322 cert328 cert678 cert683 cert676 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R)))
        cert320 cert315 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert321 cert683
        cert678 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert96 cert17 cert20 cert121 cert124 cert125)) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert320 cert324 cert313 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert326 cert327 cert683 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
        cert39 cert323 cert20 cert686 cert125) cert676 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert319
        cert20 cert323 cert20 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert325
        cert66 cert682 cert125 cert686 cert125 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert96 cert17 cert121 cert124) cert255)
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert17 cert96 cert20 cert124 cert121 cert125))))) (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert177 cert314 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert332 cert184 cert677 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert95 cert17 cert146 cert120
        cert124 cert159))) cert310)) (@_root_.Eq.symm cert700 cert701 cert238 (@_root_.Eq.trans cert700 cert701 cert703
        cert238 (@_root_.Eq.trans cert700 cert701 (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert175
        cert176 cert176 cert238 cert704) cert703 (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert175 cert176
        cert178 cert176 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert238 cert239 cert206)
        (@Checks.seqcongr (@R) (inferInstanceAs (@GateSystem (@R))) cert175 cert176 cert176 cert238 cert238 cert704
        cert702 (@_root_.Eq.refl cert700 cert238) (@inv_seq_self (@R) (inferInstanceAs (@GateSystem (@R))) cert178
        cert176 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert206))) (@seq_id (@R)
        (inferInstanceAs (@GateSystem (@R))) cert175 cert176 (inferInstanceAs (@Coherent (@R) (inferInstanceAs
        (@GateSystem (@R))))) cert238))))))

theorem delta_tens_le (p p' : Particle X A) (q q' : Particle X B) :
    delta (p.tens q) (p'.tens q') ≤ delta p p' + delta q q' := by
  rw [delta_tens_eq]
  exact dist_pack_le ..

theorem le_delta_tens (p p' : Particle X A) (q q' : Particle X B) :
    delta p p' ≤ delta (p.tens q) (p'.tens q') + delta q q' := by
  rw [delta_tens_eq, delta, ← dist_pack_right _ _ (q.body ⊠ q'.bg)]
  exact (dist_triangle_right ..).trans_eq (congrArg (_ + ·) (dist_pack_left ..))

omit [Coherent R] in
/-- The test varies continuously under errors in the reference and body. -/
theorem delta_error (b b' : X B) (x x' : X (A ◇ B)) (p : Particle X A) :
    delta ⟨B,b,x⟩ p ≤ delta ⟨B,b',x'⟩ p + dist b b' + dist x x' := by
  dsimp +instances only [delta]
  rw [add_comm _ (dist x x'), ← add_assoc]
  refine (dist_triangle4 _ (x' ⊠ p.bg) (run wakeG (p.body ⊠ b')) _).trans_eq ?_
  rw [dist_pack_right, dist_run, dist_pack_left, dist_comm b' b]

theorem saturated_iff :
    Saturated X ↔ ∀ {A} (p : Particle X A), ∃ x, delta (atom x) p ≤ delta p p := by
  simp_rw [delta_atom, dist_comm (_ ⊠ _) (body _)]
  constructor
  · exact fun _ _ _ => Saturated.split ..
  · exact fun h => ⟨fun x y => h ⟨_, y, x⟩⟩

/-! ## Purification -/

variable [∀ A, Space (X A)]

@[implicit_reducible] def step (p : Particle X A) : Particle X A :=
  ⟨p.bath ◇ p.bath, p.bg ⊠ p.bg,
    run assocG (chord (p.body ⊠ p.bg) (run wakeG (p.body ⊠ p.bg)) halfTime)⟩

theorem delta_step_sq (p q : Particle X A) :
    delta p.step q ^ 2 ≤ delta p q ^ 2 - delta p p ^ 2 / 4 := by
  rw [delta]
  dsimp +instances only [step]
  rw [(isometry_run _).map_chord, pack_chord_right, dist_comm]
  refine (cn ..).trans_eq ?_
  rw [dist_pack_right, dist_run]
  let z := run wakeG (q.body ⊠ p.bg ⊠ p.bg)
  have e₁ : dist z (run assocG (p.body ⊠ p.bg) ⊠ q.bg) = delta p q := by
    unfold z delta wakeG; exact (
        let cert15 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
        let cert16 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert15);
        let cert17 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert16);
        let cert19 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
        let cert20 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert19);
        let cert21 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15);
        let cert22 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19);
        let cert28 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))));
        let cert29 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert19);
        let cert30 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert16);
        let cert32 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert16);
        let cert33 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert32);
        let cert35 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert19 cert16);
        let cert36 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert19);
        let cert37 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert36);
        let cert40 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
        let cert42 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert16);
        let cert43 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert32 (@A) cert36 cert40 cert42);
        let cert45 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert16 cert19);
        let cert46 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert37 cert45);
        let cert47 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert37 cert20 cert43 cert46);
        let cert48 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert33 cert20 cert35 cert47);
        let cert51 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
        let cert53 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
        let cert55 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert29 cert16 cert51
          (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert15 cert15 cert53 cert53));
        let cert56 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert30 cert20 cert48 cert55);
        let cert57 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert15);
        let cert58 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 cert15);
        let cert59 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
        let cert60 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert21 cert15 cert59 cert53);
        let cert61 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert57 cert17 cert58 cert60);
        let cert62 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
        let cert63 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert17 cert19 cert61 cert62);
        let cert64 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert21 cert19 cert59 cert62);
        let cert65 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert15);
        let cert66 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert15);
        let cert67 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert66);
        let cert68 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert19 cert15);
        let cert69 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert19);
        let cert70 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert69);
        let cert71 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert15);
        let cert72 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert66 (@A) cert69 cert40 cert71);
        let cert73 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 cert19);
        let cert74 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert70 cert73);
        let cert75 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert67 cert70 cert22 cert72 cert74);
        let cert76 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert65 cert67 cert22 cert68 cert75);
        let cert77 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert29 cert15 cert51 cert53);
        let cert78 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert65 cert22 cert76 cert77);
        let cert89 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert65);
        let cert90 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert57 cert19);
        let cert91 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert65);
        let cert92 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert65 cert30);
        let cert93 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert30);
        let cert94 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert30 cert65 cert55 cert77);
        let cert95 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert57 cert19 cert60 cert62);
        let cert96 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert90 cert65 cert95 cert77);
        let cert97 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert65 cert30 cert77 cert55);
        let cert98 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert22 cert30 cert64 cert55);
        let cert99 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert19);
        let cert100 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert57 cert19 cert17 cert19 cert58
          cert99);
        let cert101 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert20 cert48);
        let cert102 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert20 cert30 cert100 cert101);
        let cert103 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert65);
        let cert104 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert65 cert30 cert65 cert102
          cert103);
        let cert105 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert21);
        let cert106 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert21 cert19 cert105
          cert99);
        let cert107 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert65 cert22 cert76);
        let cert108 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert22 cert65 cert106 cert107);
        let cert109 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert30);
        let cert110 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert30 cert65 cert30 cert108
          cert109);
        let cert111 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert65);
        let cert112 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert65 cert111);
        let cert113 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert65 cert15);
        let cert114 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert113 cert65);
        let cert115 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert15 cert15);
        let cert116 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert113 cert30 cert115);
        let cert117 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert65 cert113 cert65 cert116
          cert103);
        let cert118 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert65 cert15 cert65);
        let cert119 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert89 cert114 cert112 cert117 cert118);
        let cert120 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert29);
        let cert121 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert15);
        let cert122 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert29 cert15);
        let cert123 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert121 cert111 cert122);
        let cert124 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert29);
        let cert125 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert15);
        let cert126 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert15 cert65 cert15 cert124
          cert125);
        let cert127 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert121 cert113 cert30 cert126 cert115);
        let cert128 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert111 cert121 cert30 cert123 cert127);
        let cert129 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert65 cert111 cert65 cert30 cert103
          cert128);
        let cert130 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert89 cert112 cert92 cert119 cert129);
        let cert131 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert89 cert92 cert104 cert130);
        let cert132 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92 cert110);
        let cert133 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert92 cert93 cert131 cert132);
        let cert142 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert19 cert62);
        let cert151 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert21 cert59);
        let cert157 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert15 cert65 cert53 cert77);
        let cert158 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert65 cert111 cert77 cert157);
        let cert159 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert65 cert15 cert77 cert53);
        let cert163 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert29 cert15 cert15 cert51 cert53 cert53);
        let cert165 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert65 cert77);
        let cert169 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert15 cert29 cert53 cert51);
        let cert170 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert120 cert15 cert169 cert53);
        let cert178 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert111 cert121 cert30 (@X)
          (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert123 cert127 cert157 cert170 cert55
          (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert121 cert111 (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert122 cert170 cert157 (@Wires.run_assoc (@R) (inferInstanceAs
          (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert29
          cert15 cert53 cert51 cert53)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert121 cert113 cert30
          (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert126 cert115 cert170 cert159
          cert55 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert15 cert65 cert15 (@X)
          (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert124 cert125 cert169 cert53 cert77
          cert53 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert29 cert53 cert51) (@Wires.run_id (@R) (inferInstanceAs
          (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15
          cert53)) cert163));
        let cert182 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert111);
        let cert183 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert15);
        let cert184 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert183 cert65);
        let cert185 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert66);
        let cert186 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert69);
        let cert187 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert15 cert19);
        let cert188 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert19);
        let cert189 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert69 cert21 cert66 cert105
          cert188);
        let cert190 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert186 cert185 cert187 cert189);
        let cert191 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert15);
        let cert192 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert183 cert185 cert191);
        let cert193 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert185 cert183 cert190 cert192);
        let cert194 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert65 cert183 cert65 cert193
          cert103);
        let cert195 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert15 cert65);
        let cert196 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert184 cert182 cert194 cert195);
        let cert197 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert22);
        let cert198 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert111 cert22 cert30 cert197
          cert128);
        let cert199 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert182 cert93 cert196 cert198);
        let cert387 := (@fun (xarg1 : (∀ (xarg1 : (@R)), (Sort 1))) => let cert216 := (@_root_.Prod (@xarg1 (@A)) (@xarg1
          cert15));
        let cert217 := (@_root_.Prod cert216 (@xarg1 cert15));
        let cert219 := (@_root_.Prod cert217 (@xarg1 cert19));
        let cert220 := (@_root_.Prod (@xarg1 (@A)) (@xarg1 cert19));
        let cert221 := (@_root_.Prod cert220 (@xarg1 cert15));
        let cert222 := (@_root_.Prod cert219 cert221);
        let cert257 := (@fun (xarg4 : (@xarg1 cert19)) => (@xarg4));
        let cert260 := (@fun (xarg4 : (@xarg1 cert15)) => (@xarg4));
        let cert261 := (@fun (xarg4 : (@xarg1 (@A))) => (@xarg4));
        let cert386 := (@fun (xarg2 : (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1))) => let cert226 :=
          (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
        (@fun (xarg3 : (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2))) => let cert263 :=
          (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@A));
        let cert264 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert15);
        let cert267 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert19);
        (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert93 (@xarg1) (@xarg2) (@xarg3) cert222 (@fun
          (xarg4 : cert222) => let cert229 := ((((@xarg4)).1).1).1;
        let cert232 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 (@A) cert15 (cert229).1
          (cert229).2);
        let cert233 := ((((@xarg4)).1).1).2;
        let cert234 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert21 cert15 cert232
          cert233);
        let cert236 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert57 cert19 cert234
          (((@xarg4)).1).2);
        let cert241 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 (@A) cert19
          ((((@xarg4)).2).1).1 ((((@xarg4)).2).1).2);
        let cert243 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert29 cert15 cert241
          (((@xarg4)).2).2);
        let cert244 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert90 cert65 cert236
          cert243);
        cert244) cert133 cert199 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert65 (@xarg1)
          (@xarg2) (@xarg3) cert219 cert221 (@fun (xarg4 : cert219) => let cert229 := ((((@xarg4)).1).1).1;
        let cert233 := ((((@xarg4)).1).1).2;
        (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert57 cert19 (@Wiring.pack (@R)
          (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert21 cert15 (@Wiring.pack (@R) (inferInstanceAs
          (@GateSystem (@R))) (@xarg1) cert226 (@A) cert15 cert229 cert233) (((@xarg4)).1).2) ((@xarg4)).2)) (@fun (xarg4 :
          cert221) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert29 cert15 (@Wiring.pack
          (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 (@A) cert19 (((@xarg4)).1).1 (((@xarg4)).1).2)
          ((@xarg4)).2)) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert57 cert19 (@xarg1) (@xarg2)
          (@xarg3) cert217 (@xarg1 cert19) (@fun (xarg4 : cert217) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem
          (@R))) (@xarg1) cert226 cert21 cert15 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226
          (@A) cert15 (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2)) cert257 (@Checks.richPair (@R) (inferInstanceAs
          (@GateSystem (@R))) cert21 cert15 (@xarg1) (@xarg2) (@xarg3) cert216 (@xarg1 cert15) (@fun (xarg4 : cert216) =>
          (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 (@A) cert15 ((@xarg4)).1 ((@xarg4)).2))
          cert260 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 (@xarg1) (@xarg2) (@xarg3)
          (@xarg1 (@A)) (@xarg1 cert15) cert261 cert260 cert263 cert264) cert264) cert267) (@Checks.richPair (@R)
          (inferInstanceAs (@GateSystem (@R))) cert29 cert15 (@xarg1) (@xarg2) (@xarg3) cert220 (@xarg1 cert15) (@fun
          (xarg4 : cert220) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 (@A) cert19
          ((@xarg4)).1 ((@xarg4)).2)) cert260 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert19
          (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert19) cert261 cert257 cert263 cert267) cert264)) (@fun (xarg4
          : cert222) => let cert229 := ((((@xarg4)).1).1).1;
        let cert232 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 (@A) cert15 (cert229).1
          (cert229).2);
        let cert233 := ((((@xarg4)).1).1).2;
        let cert234 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert21 cert15 cert232
          cert233);
        let cert236 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert57 cert19 cert234
          (((@xarg4)).1).2);
        let cert241 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 (@A) cert19
          ((((@xarg4)).2).1).1 ((((@xarg4)).2).1).2);
        let cert243 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert29 cert15 cert241
          (((@xarg4)).2).2);
        let cert244 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert90 cert65 cert236
          cert243);
        let cert278 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert21 cert19 cert232
          (((@xarg4)).1).2);
        let cert280 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert29 cert16 cert241
          (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert15 cert15 cert233 (((@xarg4)).2).2));
        let cert281 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert22 cert30 cert278
          cert280);
        let cert282 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert91 cert93 cert199
          cert244);
        let cert284 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 (@A) cert19 (cert229).1
          (((@xarg4)).1).2);
        let cert285 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert29 cert15 cert284
          (cert229).2);
        let cert286 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert65 cert30 cert285
          cert280);
        let cert287 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert15 cert15 (cert229).2
          cert233);
        let cert288 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert29 cert16 cert284
          cert287);
        let cert289 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert30 cert65 cert288
          cert243);
        let cert291 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 (@A) cert16 (cert229).1
          cert287);
        let cert292 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert17 cert19 cert291
          (((@xarg4)).1).2);
        let cert296 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 (((@xarg4)).1).2);
        let cert299 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert19 cert16
          (((@xarg4)).1).2 cert287);
        let cert300 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 (@A) cert32 (cert229).1
          cert299);
        let cert302 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert16 cert19 cert287
          (((@xarg4)).1).2);
        let cert303 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 (@A) cert36 (cert229).1
          cert302);
        let cert304 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (cert229).1);
        let cert314 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert65 cert243);
        let cert316 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert15 cert65 cert233
          cert243);
        let cert317 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert65 cert111 cert285
          cert316);
        let cert318 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert65 cert15 cert285
          cert233);
        let cert326 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert15 cert29 cert233
          cert241);
        let cert327 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert120 cert15 cert326
          (((@xarg4)).2).2);
        let cert330 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert29 cert15 cert241
          cert233);
        let cert337 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert111 cert121 cert30 (@xarg1) (@xarg2)
          cert123 cert127 cert316 cert327 cert280 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert121 cert111
          (@xarg1) (@xarg2) cert122 cert327 cert316 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
          (@xarg2) cert15 cert29 cert15 cert233 cert241 (((@xarg4)).2).2)) (@Checks.ev_seq (@R) (inferInstanceAs
          (@GateSystem (@R))) cert121 cert113 cert30 (@xarg1) (@xarg2) cert126 cert115 cert327 (@Wiring.pack (@R)
          (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert65 cert15 cert330 (((@xarg4)).2).2) cert280
          (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert15 cert65 cert15 (@xarg1) (@xarg2) cert124
          cert125 cert326 (((@xarg4)).2).2 cert330 (((@xarg4)).2).2 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem
          (@R))) (@xarg1) (@xarg2) cert15 cert29 cert233 cert241) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R)))
          (@xarg1) (@xarg2) cert15 (((@xarg4)).2).2)) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
          (@xarg2) cert29 cert15 cert15 cert241 cert233 (((@xarg4)).2).2)));
        let cert341 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 cert232);
        let cert343 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert19 cert15
          (((@xarg4)).1).2 (cert229).2);
        let cert344 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 (@A) cert66 (cert229).1
          cert343);
        let cert346 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert15 cert19 (cert229).2
          (((@xarg4)).1).2);
        let cert347 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 (@A) cert69 (cert229).1
          cert346);
        let cert361 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert22 cert111 cert278
          cert316);
        let cert362 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert22 cert15 cert278
          cert233);
        let cert364 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert19 cert15
          (((@xarg4)).1).2 cert233);
        let cert365 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert21 cert66 cert232
          cert364);
        let cert366 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert15 cert19 cert233
          (((@xarg4)).1).2);
        (@_root_.Eq.trans (@xarg1 cert93) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert91
          cert93 cert133 cert244) cert281 cert282 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert92
          cert93 (@xarg1) (@xarg2) cert131 cert132 cert244 cert286 cert281 (@Checks.ev_seq (@R) (inferInstanceAs
          (@GateSystem (@R))) cert91 cert89 cert92 (@xarg1) (@xarg2) cert104 cert130 cert244 cert289 cert286
          (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert65 cert30 cert65 (@xarg1) (@xarg2) cert102
          cert103 cert236 cert243 cert288 cert243 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert20
          cert30 (@xarg1) (@xarg2) cert100 cert101 cert236 cert292 cert288 (@Checks.ev_par (@R) (inferInstanceAs
          (@GateSystem (@R))) cert57 cert19 cert17 cert19 (@xarg1) (@xarg2) cert58 cert99 cert234 (((@xarg4)).1).2 cert291
          (((@xarg4)).1).2 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert15 cert15
          (cert229).1 (cert229).2 cert233) cert296) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert20
          (@xarg1) (@xarg2) cert48 cert288 cert292 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert33
          cert20 (@xarg1) (@xarg2) cert35 cert47 cert288 cert300 cert292 (@Wires.run_assoc (@R) (inferInstanceAs
          (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert19 cert16 (cert229).1 (((@xarg4)).1).2 cert287) (@Checks.ev_seq
          (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert37 cert20 (@xarg1) (@xarg2) cert43 cert46 cert300 cert303
          cert292 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert32 (@A) cert36 (@xarg1) (@xarg2)
          cert40 cert42 (cert229).1 cert299 (cert229).1 cert302 cert304 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem
          (@R))) (@xarg1) (@xarg2) cert19 cert16 (((@xarg4)).1).2 cert287)) (@Checks.ev_inv (@R) (inferInstanceAs
          (@GateSystem (@R))) cert20 cert37 (@xarg1) (@xarg2) cert45 cert292 cert303 (@Wires.run_assoc (@R)
          (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert16 cert19 (cert229).1 cert287
          (((@xarg4)).1).2)))))) cert314) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert89 cert112 cert92
          (@xarg1) (@xarg2) cert119 cert129 cert289 cert317 cert286 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
          (@R))) cert89 cert114 cert112 (@xarg1) (@xarg2) cert117 cert118 cert289 (@Wiring.pack (@R) (inferInstanceAs
          (@GateSystem (@R))) (@xarg1) cert226 cert113 cert65 cert318 cert243) cert317 (@Checks.ev_par (@R)
          (inferInstanceAs (@GateSystem (@R))) cert30 cert65 cert113 cert65 (@xarg1) (@xarg2) cert116 cert103 cert288
          cert243 cert318 cert243 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert113 cert30 (@xarg1)
          (@xarg2) cert115 cert318 cert288 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
          cert29 cert15 cert15 cert284 (cert229).2 cert233)) cert314) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem
          (@R))) (@xarg1) (@xarg2) cert65 cert15 cert65 cert285 cert233 cert243)) (@Checks.ev_par (@R) (inferInstanceAs
          (@GateSystem (@R))) cert65 cert111 cert65 cert30 (@xarg1) (@xarg2) cert103 cert128 cert285 cert316 cert285
          cert280 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert65 cert285) cert337)))
          (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92 (@xarg1) (@xarg2) cert110 cert281 cert286
          (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert30 cert65 cert30 (@xarg1) (@xarg2) cert108
          cert109 cert278 cert280 cert285 cert280 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert22
          cert65 (@xarg1) (@xarg2) cert106 cert107 cert278 cert278 cert285 (@Checks.ev_par (@R) (inferInstanceAs
          (@GateSystem (@R))) cert21 cert19 cert21 cert19 (@xarg1) (@xarg2) cert105 cert99 cert232 (((@xarg4)).1).2 cert232
          (((@xarg4)).1).2 cert341 cert296) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert65 cert22
          (@xarg1) (@xarg2) cert76 cert285 cert278 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert65 cert67
          cert22 (@xarg1) (@xarg2) cert68 cert75 cert285 cert344 cert278 (@Wires.run_assoc (@R) (inferInstanceAs
          (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert19 cert15 (cert229).1 (((@xarg4)).1).2 (cert229).2)
          (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert67 cert70 cert22 (@xarg1) (@xarg2) cert72 cert74
          cert344 cert347 cert278 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert66 (@A) cert69
          (@xarg1) (@xarg2) cert40 cert71 (cert229).1 cert343 (cert229).1 cert346 cert304 (@Wires.run_swap (@R)
          (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 cert15 (((@xarg4)).1).2 (cert229).2))
          (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert70 (@xarg1) (@xarg2) cert73 cert278 cert347
          (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert15 cert19 (cert229).1
          (cert229).2 (((@xarg4)).1).2)))))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
          cert30 cert280)))) (@_root_.Eq.symm (@xarg1 cert93) cert282 cert281 (@Checks.ev_seq (@R) (inferInstanceAs
          (@GateSystem (@R))) cert91 cert182 cert93 (@xarg1) (@xarg2) cert196 cert198 cert244 cert361 cert281
          (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert184 cert182 (@xarg1) (@xarg2) cert194
          cert195 cert244 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert183 cert65 cert362
          cert243) cert361 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert65 cert183 cert65 (@xarg1)
          (@xarg2) cert193 cert103 cert236 cert243 cert362 cert243 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
          (@R))) cert90 cert185 cert183 (@xarg1) (@xarg2) cert190 cert192 cert236 cert365 cert362 (@Checks.ev_seq (@R)
          (inferInstanceAs (@GateSystem (@R))) cert90 cert186 cert185 (@xarg1) (@xarg2) cert187 cert189 cert236
          (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert226 cert21 cert69 cert232 cert366) cert365
          (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 cert15 cert19 cert232
          cert233 (((@xarg4)).1).2) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert69 cert21 cert66
          (@xarg1) (@xarg2) cert105 cert188 cert232 cert366 cert232 cert364 cert341 (@Wires.run_swap (@R) (inferInstanceAs
          (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 cert19 cert233 (((@xarg4)).1).2))) (@Checks.ev_inv (@R)
          (inferInstanceAs (@GateSystem (@R))) cert183 cert185 (@xarg1) (@xarg2) cert191 cert362 cert365 (@Wires.run_assoc
          (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 cert19 cert15 cert232 (((@xarg4)).1).2
          cert233))) cert314) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert22 cert15
          cert65 cert278 cert233 cert243)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert111 cert22
          cert30 (@xarg1) (@xarg2) cert197 cert128 cert278 cert316 cert278 cert280 (@Wires.run_id (@R) (inferInstanceAs
          (@GateSystem (@R))) (@xarg1) (@xarg2) cert22 cert278) cert337))))))));
        cert386);
        let cert389 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert22 cert111 cert64 cert157);
        let cert390 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert22 cert15 cert64 cert53);
        let cert392 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert19 cert15 cert62 cert53);
        let cert393 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert21 cert66 cert59 cert392);
        let cert394 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert15 cert19 cert53 cert62);
        let cert410 := (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert92);
        let cert411 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert93 cert92 cert133 cert110);
        let cert412 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert92);
        let cert413 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert92 cert92 cert131 cert412);
        let cert414 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert93 cert92 cert132 cert110);
        (@IsoPair.dist_rev (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert22 (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert56 cert63 cert64 cert78 (inferInstanceAs (∀ (xarg1 : (@R)),
          (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@IsometricGates (@R) (inferInstanceAs (@GateSystem (@R)))
          (@X) (inferInstanceAs (∀ (xarg1 : (@R)), (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))))) (@IsoPair.out (@R) (inferInstanceAs (@GateSystem (@R))) cert20
          cert22 cert89 cert91 cert92 cert93 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
          cert56 cert63 cert78 cert64 cert94 cert96 cert97 cert98 cert104 cert110 cert130 cert133 (@IsoPair.start (@R)
          (inferInstanceAs (@GateSystem (@R))) cert30 cert90 cert20 cert65 (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert55 cert95 cert56 cert63 cert77 cert48 cert100 cert104
          (@_root_.Eq.refl (@X cert20) cert56) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert57 cert19
          cert17 cert19 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert58 cert99 cert60
          cert62 cert61 cert62 (@_root_.Eq.refl (@X cert17) cert61) cert142) (@_root_.Eq.refl (@GateSystem.Gate (@R)
          (inferInstanceAs (@GateSystem (@R))) cert91 cert89) cert104)) (@IsoPair.start (@R) (inferInstanceAs (@GateSystem
          (@R))) cert65 cert22 cert22 cert30 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
          cert77 cert64 cert78 cert64 cert55 cert76 cert106 cert110 (@_root_.Eq.refl (@X cert22) cert78) (@Checks.ev_par
          (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert21 cert19 (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert105 cert99 cert59 cert62 cert59 cert62 cert151 cert142)
          (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92) cert110))
          (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert89 cert112 cert92 (@X) (inferInstanceAs (@Wires
          (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert119 cert129 cert94 cert158 cert97 (@Checks.ev_seq (@R)
          (inferInstanceAs (@GateSystem (@R))) cert89 cert114 cert112 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
          (@GateSystem (@R))) (@X))) cert117 cert118 cert94 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
          cert28 cert113 cert65 cert159 cert77) cert158 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert30
          cert65 cert113 cert65 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert116
          cert103 cert55 cert77 cert159 cert77 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert113 cert30
          (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert115 cert159 cert55 cert163)
          cert165) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert65 cert15 cert65 cert77 cert53 cert77)) (@Checks.ev_par (@R)
          (inferInstanceAs (@GateSystem (@R))) cert65 cert111 cert65 cert30 (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert103 cert128 cert77 cert157 cert77 cert55 cert165 cert178))
          (@Checks.ev_via (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert93 (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert133 cert199 cert96 cert98 (@Coherent.ext (@R) (inferInstanceAs
          (@GateSystem (@R))) (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert91 cert93 cert133
          cert199 cert387) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert182 cert93 (@X)
          (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert196 cert198 cert96 cert389 cert98
          (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert184 cert182 (@X) (inferInstanceAs (@Wires
          (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert194 cert195 cert96 (@Wiring.pack (@R) (inferInstanceAs
          (@GateSystem (@R))) (@X) cert28 cert183 cert65 cert390 cert77) cert389 (@Checks.ev_par (@R) (inferInstanceAs
          (@GateSystem (@R))) cert90 cert65 cert183 cert65 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem
          (@R))) (@X))) cert193 cert103 cert95 cert77 cert390 cert77 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
          (@R))) cert90 cert185 cert183 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
          cert190 cert192 cert95 cert393 cert390 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert186
          cert185 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert187 cert189 cert95
          (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert21 cert69 cert59 cert394) cert393
          (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
          (@GateSystem (@R))) (@X))) cert21 cert15 cert19 cert59 cert53 cert62) (@Checks.ev_par (@R) (inferInstanceAs
          (@GateSystem (@R))) cert21 cert69 cert21 cert66 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem
          (@R))) (@X))) cert105 cert188 cert59 cert394 cert59 cert392 cert151 (@Wires.run_swap (@R) (inferInstanceAs
          (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert19
          cert53 cert62))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert183 cert185 (@X) (inferInstanceAs
          (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert191 cert390 cert393 (@Wires.run_assoc (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
          (@X))) cert21 cert19 cert15 cert59 cert62 cert53))) cert165) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem
          (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert22 cert15 cert65 cert64
          cert53 cert77)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert111 cert22 cert30 (@X)
          (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert197 cert128 cert64 cert157 cert64
          cert55 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert22 cert64) cert178))) (@_root_.Eq.symm cert410 cert411 cert131
          (@_root_.Eq.trans cert410 cert411 cert413 cert131 (@_root_.Eq.trans cert410 cert411 (@GateSystem.seq (@R)
          (inferInstanceAs (@GateSystem (@R))) cert91 cert92 cert92 cert131 cert414) cert413 (@seq_assoc (@R)
          (inferInstanceAs (@GateSystem (@R))) cert91 cert92 cert93 cert92 (inferInstanceAs (@Coherent (@R)
          (inferInstanceAs (@GateSystem (@R))))) cert131 cert132 cert110) (@Checks.seqcongr (@R) (inferInstanceAs
          (@GateSystem (@R))) cert91 cert92 cert92 cert131 cert131 cert414 cert412 (@_root_.Eq.refl cert410 cert131)
          (@inv_seq_self (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert92 (inferInstanceAs (@Coherent (@R)
          (inferInstanceAs (@GateSystem (@R))))) cert110))) (@seq_id (@R) (inferInstanceAs (@GateSystem (@R))) cert91
          cert92 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert131))))))
  have e₂ : dist z (run assocG (run wakeG (p.body ⊠ p.bg)) ⊠ q.bg) = delta p q := by
    unfold z delta wakeG; exact (
        let cert15 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
        let cert16 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert15);
        let cert17 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert16);
        let cert19 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
        let cert20 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert19);
        let cert21 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15);
        let cert22 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19);
        let cert28 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))));
        let cert29 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert19);
        let cert30 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert16);
        let cert32 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert16);
        let cert33 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert32);
        let cert35 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert19 cert16);
        let cert36 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert19);
        let cert37 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert36);
        let cert40 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
        let cert42 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert16);
        let cert43 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert32 (@A) cert36 cert40 cert42);
        let cert45 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert16 cert19);
        let cert46 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert37 cert45);
        let cert47 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert37 cert20 cert43 cert46);
        let cert48 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert33 cert20 cert35 cert47);
        let cert51 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
        let cert53 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
        let cert54 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert15 cert15 cert53 cert53);
        let cert55 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert29 cert16 cert51 cert54);
        let cert56 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert30 cert20 cert48 cert55);
        let cert57 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert15);
        let cert58 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 cert15);
        let cert59 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert15);
        let cert60 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert16 (@A) cert16 cert40 cert59);
        let cert61 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert57 cert17 cert58);
        let cert62 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert17 cert57 cert60 cert61);
        let cert63 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert57 cert17 cert57 cert58 cert62);
        let cert64 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
        let cert65 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert21 cert15 cert64 cert53);
        let cert66 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert57 cert57 cert63 cert65);
        let cert67 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert57 cert17 cert58 cert66);
        let cert68 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@q));
        let cert69 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert17 cert19 cert67 cert68);
        let cert70 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert21 cert19 cert64 cert68);
        let cert71 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert15);
        let cert72 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert15);
        let cert73 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert72);
        let cert74 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert19 cert15);
        let cert75 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert19);
        let cert76 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert75);
        let cert77 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert19 cert15);
        let cert78 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert72 (@A) cert75 cert40 cert77);
        let cert79 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 cert19);
        let cert80 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert76 cert79);
        let cert81 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert73 cert76 cert22 cert78 cert80);
        let cert82 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert73 cert22 cert74 cert81);
        let cert83 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert29 cert15 cert51 cert53);
        let cert84 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert71 cert22 cert82 cert83);
        let cert95 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert71);
        let cert96 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert57 cert19);
        let cert97 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert71);
        let cert98 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert30);
        let cert99 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert30);
        let cert100 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert30 cert71 cert55 cert83);
        let cert101 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert57 cert19 cert65 cert68);
        let cert102 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert96 cert71 cert101 cert83);
        let cert103 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert71 cert30 cert83 cert55);
        let cert104 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert22 cert30 cert70 cert55);
        let cert105 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert57 cert57 cert17 cert63 cert58);
        let cert106 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert19);
        let cert107 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert57 cert19 cert17 cert19 cert105
          cert106);
        let cert108 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert20 cert48);
        let cert109 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert20 cert30 cert107 cert108);
        let cert110 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert71);
        let cert111 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert71 cert30 cert71 cert109
          cert110);
        let cert112 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert21);
        let cert113 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert21 cert19 cert112
          cert106);
        let cert114 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert22 cert82);
        let cert115 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert22 cert71 cert113 cert114);
        let cert116 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert30);
        let cert117 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert30 cert71 cert30 cert115
          cert116);
        let cert118 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert71);
        let cert119 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert118);
        let cert120 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert15);
        let cert121 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert71);
        let cert122 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert29);
        let cert123 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert16 cert29 cert16 cert122
          cert59);
        let cert124 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert15 cert15);
        let cert125 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert30 cert124);
        let cert126 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert30 cert120 cert123 cert125);
        let cert127 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert71 cert120 cert71 cert126
          cert110);
        let cert128 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert15 cert71);
        let cert129 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert121 cert119 cert127 cert128);
        let cert130 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert29);
        let cert131 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert130 cert15);
        let cert132 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert29 cert15);
        let cert133 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert131 cert118 cert132);
        let cert134 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert29);
        let cert135 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert15);
        let cert136 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert130 cert15 cert71 cert15 cert134
          cert135);
        let cert137 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert131 cert120 cert30 cert136 cert124);
        let cert138 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert118 cert131 cert30 cert133 cert137);
        let cert139 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert118 cert71 cert30 cert110
          cert138);
        let cert140 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert119 cert98 cert129 cert139);
        let cert141 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert95 cert98 cert111 cert140);
        let cert142 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert99 cert98 cert117);
        let cert143 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert98 cert99 cert141 cert142);
        let cert154 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert19 cert68);
        let cert163 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert21 cert64);
        let cert169 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert15 cert71 cert53 cert83);
        let cert170 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert71 cert118 cert83 cert169);
        let cert171 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert71 cert15 cert83 cert53);
        let cert179 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert29 cert15 cert15 cert51 cert53 cert53);
        let cert182 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert71 cert83);
        let cert186 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert15 cert29 cert53 cert51);
        let cert187 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert130 cert15 cert186 cert53);
        let cert194 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert118 cert131 cert30 (@X)
          (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert133 cert137 cert169 cert187 cert55
          (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert131 cert118 (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert132 cert187 cert169 (@Wires.run_assoc (@R) (inferInstanceAs
          (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert29
          cert15 cert53 cert51 cert53)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert131 cert120 cert30
          (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert136 cert124 cert187 cert171
          cert55 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert130 cert15 cert71 cert15 (@X)
          (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert134 cert135 cert186 cert53 cert83
          cert53 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert29 cert53 cert51) (@Wires.run_id (@R) (inferInstanceAs
          (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15
          cert53)) cert179));
        let cert198 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert118);
        let cert199 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert15);
        let cert200 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert199 cert71);
        let cert201 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert72);
        let cert202 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert75);
        let cert203 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert15 cert19);
        let cert204 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert19);
        let cert205 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert75 cert21 cert72 cert112
          cert204);
        let cert206 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert202 cert201 cert203 cert205);
        let cert207 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert15);
        let cert208 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert199 cert201 cert207);
        let cert209 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert201 cert199 cert206 cert208);
        let cert210 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert71 cert199 cert71 cert209
          cert110);
        let cert211 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert15 cert71);
        let cert212 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert200 cert198 cert210 cert211);
        let cert213 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert22);
        let cert214 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert118 cert22 cert30 cert213
          cert138);
        let cert215 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert198 cert99 cert212 cert214);
        let cert419 := (@fun (xarg1 : (∀ (xarg1 : (@R)), (Sort 1))) => let cert232 := (@_root_.Prod (@xarg1 (@A)) (@xarg1
          cert15));
        let cert233 := (@_root_.Prod cert232 (@xarg1 cert15));
        let cert235 := (@_root_.Prod cert233 (@xarg1 cert19));
        let cert236 := (@_root_.Prod (@xarg1 (@A)) (@xarg1 cert19));
        let cert237 := (@_root_.Prod cert236 (@xarg1 cert15));
        let cert238 := (@_root_.Prod cert235 cert237);
        let cert273 := (@fun (xarg4 : (@xarg1 cert19)) => (@xarg4));
        let cert276 := (@fun (xarg4 : (@xarg1 cert15)) => (@xarg4));
        let cert277 := (@fun (xarg4 : (@xarg1 (@A))) => (@xarg4));
        let cert418 := (@fun (xarg2 : (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1))) => let cert242 :=
          (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
        (@fun (xarg3 : (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2))) => let cert279 :=
          (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@A));
        let cert280 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert15);
        let cert283 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert19);
        (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert99 (@xarg1) (@xarg2) (@xarg3) cert238 (@fun
          (xarg4 : cert238) => let cert245 := ((((@xarg4)).1).1).1;
        let cert248 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert15 (cert245).1
          (cert245).2);
        let cert249 := ((((@xarg4)).1).1).2;
        let cert250 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert21 cert15 cert248
          cert249);
        let cert252 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert57 cert19 cert250
          (((@xarg4)).1).2);
        let cert257 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert19
          ((((@xarg4)).2).1).1 ((((@xarg4)).2).1).2);
        let cert259 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert29 cert15 cert257
          (((@xarg4)).2).2);
        let cert260 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert96 cert71 cert252
          cert259);
        cert260) cert143 cert215 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert71 (@xarg1)
          (@xarg2) (@xarg3) cert235 cert237 (@fun (xarg4 : cert235) => let cert245 := ((((@xarg4)).1).1).1;
        let cert249 := ((((@xarg4)).1).1).2;
        (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert57 cert19 (@Wiring.pack (@R)
          (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert21 cert15 (@Wiring.pack (@R) (inferInstanceAs
          (@GateSystem (@R))) (@xarg1) cert242 (@A) cert15 cert245 cert249) (((@xarg4)).1).2) ((@xarg4)).2)) (@fun (xarg4 :
          cert237) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert29 cert15 (@Wiring.pack
          (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert19 (((@xarg4)).1).1 (((@xarg4)).1).2)
          ((@xarg4)).2)) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert57 cert19 (@xarg1) (@xarg2)
          (@xarg3) cert233 (@xarg1 cert19) (@fun (xarg4 : cert233) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem
          (@R))) (@xarg1) cert242 cert21 cert15 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242
          (@A) cert15 (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2)) cert273 (@Checks.richPair (@R) (inferInstanceAs
          (@GateSystem (@R))) cert21 cert15 (@xarg1) (@xarg2) (@xarg3) cert232 (@xarg1 cert15) (@fun (xarg4 : cert232) =>
          (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert15 ((@xarg4)).1 ((@xarg4)).2))
          cert276 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 (@xarg1) (@xarg2) (@xarg3)
          (@xarg1 (@A)) (@xarg1 cert15) cert277 cert276 cert279 cert280) cert280) cert283) (@Checks.richPair (@R)
          (inferInstanceAs (@GateSystem (@R))) cert29 cert15 (@xarg1) (@xarg2) (@xarg3) cert236 (@xarg1 cert15) (@fun
          (xarg4 : cert236) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert19
          ((@xarg4)).1 ((@xarg4)).2)) cert276 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert19
          (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert19) cert277 cert273 cert279 cert283) cert280)) (@fun (xarg4
          : cert238) => let cert245 := ((((@xarg4)).1).1).1;
        let cert248 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert15 (cert245).1
          (cert245).2);
        let cert249 := ((((@xarg4)).1).1).2;
        let cert250 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert21 cert15 cert248
          cert249);
        let cert252 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert57 cert19 cert250
          (((@xarg4)).1).2);
        let cert257 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert19
          ((((@xarg4)).2).1).1 ((((@xarg4)).2).1).2);
        let cert259 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert29 cert15 cert257
          (((@xarg4)).2).2);
        let cert260 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert96 cert71 cert252
          cert259);
        let cert294 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert21 cert19 cert248
          (((@xarg4)).1).2);
        let cert296 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert29 cert16 cert257
          (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert15 cert15 cert249 (((@xarg4)).2).2));
        let cert297 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert22 cert30 cert294
          cert296);
        let cert298 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert97 cert99 cert215
          cert260);
        let cert300 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert19 (cert245).1
          (((@xarg4)).1).2);
        let cert301 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert29 cert15 cert300
          (cert245).2);
        let cert302 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert71 cert30 cert301
          cert296);
        let cert303 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert15 cert15 cert249
          (cert245).2);
        let cert304 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert29 cert16 cert300
          cert303);
        let cert305 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert30 cert71 cert304
          cert259);
        let cert307 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert16 (cert245).1
          cert303);
        let cert308 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert17 cert19 cert307
          (((@xarg4)).1).2);
        let cert310 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert21 cert15 (@Wiring.pack
          (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert15 (cert245).1 cert249) (cert245).2);
        let cert311 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert15 cert15 (cert245).2
          cert249);
        let cert312 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert16 (cert245).1
          cert311);
        let cert316 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (cert245).1);
        let cert321 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert15 cert15
          (cert245).1 cert249 (cert245).2);
        let cert326 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 (((@xarg4)).1).2);
        let cert328 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert19 cert16
          (((@xarg4)).1).2 cert303);
        let cert329 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert32 (cert245).1
          cert328);
        let cert331 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert16 cert19 cert303
          (((@xarg4)).1).2);
        let cert332 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert36 (cert245).1
          cert331);
        let cert341 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert71 cert259);
        let cert343 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert15 cert71 cert249
          cert259);
        let cert344 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert71 cert118 cert301
          cert343);
        let cert345 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert71 cert15 cert301
          cert249);
        let cert347 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert29 cert16 cert300
          cert311);
        let cert358 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert15 cert29 cert249
          cert257);
        let cert359 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert130 cert15 cert358
          (((@xarg4)).2).2);
        let cert362 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert29 cert15 cert257
          cert249);
        let cert369 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert118 cert131 cert30 (@xarg1) (@xarg2)
          cert133 cert137 cert343 cert359 cert296 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert131 cert118
          (@xarg1) (@xarg2) cert132 cert359 cert343 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
          (@xarg2) cert15 cert29 cert15 cert249 cert257 (((@xarg4)).2).2)) (@Checks.ev_seq (@R) (inferInstanceAs
          (@GateSystem (@R))) cert131 cert120 cert30 (@xarg1) (@xarg2) cert136 cert124 cert359 (@Wiring.pack (@R)
          (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert71 cert15 cert362 (((@xarg4)).2).2) cert296
          (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert130 cert15 cert71 cert15 (@xarg1) (@xarg2) cert134
          cert135 cert358 (((@xarg4)).2).2 cert362 (((@xarg4)).2).2 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem
          (@R))) (@xarg1) (@xarg2) cert15 cert29 cert249 cert257) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R)))
          (@xarg1) (@xarg2) cert15 (((@xarg4)).2).2)) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
          (@xarg2) cert29 cert15 cert15 cert257 cert249 (((@xarg4)).2).2)));
        let cert373 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 cert248);
        let cert375 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert19 cert15
          (((@xarg4)).1).2 (cert245).2);
        let cert376 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert72 (cert245).1
          cert375);
        let cert378 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert15 cert19 (cert245).2
          (((@xarg4)).1).2);
        let cert379 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 (@A) cert75 (cert245).1
          cert378);
        let cert393 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert22 cert118 cert294
          cert343);
        let cert394 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert22 cert15 cert294
          cert249);
        let cert396 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert19 cert15
          (((@xarg4)).1).2 cert249);
        let cert397 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert21 cert72 cert248
          cert396);
        let cert398 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert15 cert19 cert249
          (((@xarg4)).1).2);
        (@_root_.Eq.trans (@xarg1 cert99) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert97
          cert99 cert143 cert260) cert297 cert298 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert98
          cert99 (@xarg1) (@xarg2) cert141 cert142 cert260 cert302 cert297 (@Checks.ev_seq (@R) (inferInstanceAs
          (@GateSystem (@R))) cert97 cert95 cert98 (@xarg1) (@xarg2) cert111 cert140 cert260 cert305 cert302
          (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert71 cert30 cert71 (@xarg1) (@xarg2) cert109
          cert110 cert252 cert259 cert304 cert259 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert20
          cert30 (@xarg1) (@xarg2) cert107 cert108 cert252 cert308 cert304 (@Checks.ev_par (@R) (inferInstanceAs
          (@GateSystem (@R))) cert57 cert19 cert17 cert19 (@xarg1) (@xarg2) cert105 cert106 cert250 (((@xarg4)).1).2
          cert307 (((@xarg4)).1).2 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert57 cert57 cert17 (@xarg1)
          (@xarg2) cert63 cert58 cert250 cert310 cert307 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert57
          cert17 cert57 (@xarg1) (@xarg2) cert58 cert62 cert250 cert312 cert310 (@Wires.run_assoc (@R) (inferInstanceAs
          (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert15 cert15 (cert245).1 (cert245).2 cert249) (@Checks.ev_seq (@R)
          (inferInstanceAs (@GateSystem (@R))) cert17 cert17 cert57 (@xarg1) (@xarg2) cert60 cert61 cert312 cert307 cert310
          (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert16 (@A) cert16 (@xarg1) (@xarg2) cert40 cert59
          (cert245).1 cert311 (cert245).1 cert303 cert316 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R)))
          (@xarg1) (@xarg2) cert15 cert15 (cert245).2 cert249)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R)))
          cert57 cert17 (@xarg1) (@xarg2) cert58 cert310 cert307 cert321))) cert321) cert326) (@Checks.ev_inv (@R)
          (inferInstanceAs (@GateSystem (@R))) cert30 cert20 (@xarg1) (@xarg2) cert48 cert304 cert308 (@Checks.ev_seq (@R)
          (inferInstanceAs (@GateSystem (@R))) cert30 cert33 cert20 (@xarg1) (@xarg2) cert35 cert47 cert304 cert329 cert308
          (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert19 cert16 (cert245).1
          (((@xarg4)).1).2 cert303) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert37 cert20 (@xarg1)
          (@xarg2) cert43 cert46 cert329 cert332 cert308 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A)
          cert32 (@A) cert36 (@xarg1) (@xarg2) cert40 cert42 (cert245).1 cert328 (cert245).1 cert331 cert316
          (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 cert16 (((@xarg4)).1).2
          cert303)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert37 (@xarg1) (@xarg2) cert45
          cert308 cert332 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert16 cert19
          (cert245).1 cert303 (((@xarg4)).1).2)))))) cert341) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
          cert95 cert119 cert98 (@xarg1) (@xarg2) cert129 cert139 cert305 cert344 cert302 (@Checks.ev_seq (@R)
          (inferInstanceAs (@GateSystem (@R))) cert95 cert121 cert119 (@xarg1) (@xarg2) cert127 cert128 cert305
          (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert120 cert71 cert345 cert259) cert344
          (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert71 cert120 cert71 (@xarg1) (@xarg2) cert126
          cert110 cert304 cert259 cert345 cert259 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert30
          cert120 (@xarg1) (@xarg2) cert123 cert125 cert304 cert347 cert345 (@Checks.ev_par (@R) (inferInstanceAs
          (@GateSystem (@R))) cert29 cert16 cert29 cert16 (@xarg1) (@xarg2) cert122 cert59 cert300 cert303 cert300 cert311
          (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert29 cert300) (@Wires.run_swap (@R)
          (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 cert15 cert249 (cert245).2)) (@Checks.ev_inv (@R)
          (inferInstanceAs (@GateSystem (@R))) cert120 cert30 (@xarg1) (@xarg2) cert124 cert345 cert347 (@Wires.run_assoc
          (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert29 cert15 cert15 cert300 (cert245).2 cert249)))
          cert341) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert71 cert15 cert71
          cert301 cert249 cert259)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert118 cert71 cert30
          (@xarg1) (@xarg2) cert110 cert138 cert301 cert343 cert301 cert296 (@Wires.run_id (@R) (inferInstanceAs
          (@GateSystem (@R))) (@xarg1) (@xarg2) cert71 cert301) cert369))) (@Checks.ev_inv (@R) (inferInstanceAs
          (@GateSystem (@R))) cert99 cert98 (@xarg1) (@xarg2) cert117 cert297 cert302 (@Checks.ev_par (@R) (inferInstanceAs
          (@GateSystem (@R))) cert22 cert30 cert71 cert30 (@xarg1) (@xarg2) cert115 cert116 cert294 cert296 cert301 cert296
          (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert22 cert71 (@xarg1) (@xarg2) cert113 cert114
          cert294 cert294 cert301 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert21 cert19
          (@xarg1) (@xarg2) cert112 cert106 cert248 (((@xarg4)).1).2 cert248 (((@xarg4)).1).2 cert373 cert326)
          (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert22 (@xarg1) (@xarg2) cert82 cert301 cert294
          (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert71 cert73 cert22 (@xarg1) (@xarg2) cert74 cert81
          cert301 cert376 cert294 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert19
          cert15 (cert245).1 (((@xarg4)).1).2 (cert245).2) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert73
          cert76 cert22 (@xarg1) (@xarg2) cert78 cert80 cert376 cert379 cert294 (@Checks.ev_par (@R) (inferInstanceAs
          (@GateSystem (@R))) (@A) cert72 (@A) cert75 (@xarg1) (@xarg2) cert40 cert77 (cert245).1 cert375 (cert245).1
          cert378 cert316 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert19 cert15
          (((@xarg4)).1).2 (cert245).2)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert76 (@xarg1)
          (@xarg2) cert79 cert294 cert379 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
          (@A) cert15 cert19 (cert245).1 (cert245).2 (((@xarg4)).1).2)))))) (@Wires.run_id (@R) (inferInstanceAs
          (@GateSystem (@R))) (@xarg1) (@xarg2) cert30 cert296)))) (@_root_.Eq.symm (@xarg1 cert99) cert298 cert297
          (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert198 cert99 (@xarg1) (@xarg2) cert212 cert214
          cert260 cert393 cert297 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert200 cert198 (@xarg1)
          (@xarg2) cert210 cert211 cert260 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert199
          cert71 cert394 cert259) cert393 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert71 cert199
          cert71 (@xarg1) (@xarg2) cert209 cert110 cert252 cert259 cert394 cert259 (@Checks.ev_seq (@R) (inferInstanceAs
          (@GateSystem (@R))) cert96 cert201 cert199 (@xarg1) (@xarg2) cert206 cert208 cert252 cert397 cert394
          (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert202 cert201 (@xarg1) (@xarg2) cert203
          cert205 cert252 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert242 cert21 cert75 cert248
          cert398) cert397 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 cert15
          cert19 cert248 cert249 (((@xarg4)).1).2) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert75
          cert21 cert72 (@xarg1) (@xarg2) cert112 cert204 cert248 cert398 cert248 cert396 cert373 (@Wires.run_swap (@R)
          (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 cert19 cert249 (((@xarg4)).1).2))) (@Checks.ev_inv
          (@R) (inferInstanceAs (@GateSystem (@R))) cert199 cert201 (@xarg1) (@xarg2) cert207 cert394 cert397
          (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 cert19 cert15 cert248
          (((@xarg4)).1).2 cert249))) cert341) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
          (@xarg2) cert22 cert15 cert71 cert294 cert249 cert259)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R)))
          cert22 cert118 cert22 cert30 (@xarg1) (@xarg2) cert213 cert138 cert294 cert343 cert294 cert296 (@Wires.run_id
          (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert22 cert294) cert369))))))));
        cert418);
        let cert421 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert22 cert118 cert70 cert169);
        let cert422 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert22 cert15 cert70 cert53);
        let cert424 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert19 cert15 cert68 cert53);
        let cert425 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert21 cert72 cert64 cert424);
        let cert426 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert15 cert19 cert53 cert68);
        let cert442 := (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert98);
        let cert443 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert99 cert98 cert143 cert117);
        let cert444 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert98);
        let cert445 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert98 cert98 cert141 cert444);
        let cert446 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert98 cert99 cert98 cert142 cert117);
        (@IsoPair.dist_rev (@R) (inferInstanceAs (@GateSystem (@R))) cert20 cert22 (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert56 cert69 cert70 cert84 (inferInstanceAs (∀ (xarg1 : (@R)),
          (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@IsometricGates (@R) (inferInstanceAs (@GateSystem (@R)))
          (@X) (inferInstanceAs (∀ (xarg1 : (@R)), (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))))) (@IsoPair.out (@R) (inferInstanceAs (@GateSystem (@R))) cert20
          cert22 cert95 cert97 cert98 cert99 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
          cert56 cert69 cert84 cert70 cert100 cert102 cert103 cert104 cert111 cert117 cert140 cert143 (@IsoPair.start (@R)
          (inferInstanceAs (@GateSystem (@R))) cert30 cert96 cert20 cert71 (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert55 cert101 cert56 cert69 cert83 cert48 cert107 cert111
          (@_root_.Eq.refl (@X cert20) cert56) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert57 cert19
          cert17 cert19 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert105 cert106
          cert65 cert68 cert67 cert68 (@Checks.ev_compile (@R) (inferInstanceAs (@GateSystem (@R))) cert57 cert57 cert17
          (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert63 cert65 cert66 cert58
          (@_root_.Eq.refl (@X cert57) cert66)) cert154) (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs
          (@GateSystem (@R))) cert97 cert95) cert111)) (@IsoPair.start (@R) (inferInstanceAs (@GateSystem (@R))) cert71
          cert22 cert22 cert30 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert83 cert70
          cert84 cert70 cert55 cert82 cert113 cert117 (@_root_.Eq.refl (@X cert22) cert84) (@Checks.ev_par (@R)
          (inferInstanceAs (@GateSystem (@R))) cert21 cert19 cert21 cert19 (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert112 cert106 cert64 cert68 cert64 cert68 cert163 cert154)
          (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert99 cert98) cert117))
          (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert95 cert119 cert98 (@X) (inferInstanceAs (@Wires
          (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert129 cert139 cert100 cert170 cert103 (@Checks.ev_seq (@R)
          (inferInstanceAs (@GateSystem (@R))) cert95 cert121 cert119 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
          (@GateSystem (@R))) (@X))) cert127 cert128 cert100 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
          cert28 cert120 cert71 cert171 cert83) cert170 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert30
          cert71 cert120 cert71 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert126
          cert110 cert55 cert83 cert171 cert83 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert30 cert30
          cert120 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert123 cert125 cert55
          cert55 cert171 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert16 cert29 cert16 (@X)
          (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert122 cert59 cert51 cert54 cert51
          cert54 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert29 cert51) (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem
          (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert15 cert53
          cert53)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert120 cert30 (@X) (inferInstanceAs (@Wires
          (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert124 cert171 cert55 cert179)) cert182) (@Wires.run_assoc (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
          (@X))) cert71 cert15 cert71 cert83 cert53 cert83)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R)))
          cert71 cert118 cert71 cert30 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
          cert110 cert138 cert83 cert169 cert83 cert55 cert182 cert194)) (@Checks.ev_via (@R) (inferInstanceAs (@GateSystem
          (@R))) cert97 cert99 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert143
          cert215 cert102 cert104 (@Coherent.ext (@R) (inferInstanceAs (@GateSystem (@R))) (inferInstanceAs (@Coherent (@R)
          (inferInstanceAs (@GateSystem (@R))))) cert97 cert99 cert143 cert215 cert419) (@Checks.ev_seq (@R)
          (inferInstanceAs (@GateSystem (@R))) cert97 cert198 cert99 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
          (@GateSystem (@R))) (@X))) cert212 cert214 cert102 cert421 cert104 (@Checks.ev_seq (@R) (inferInstanceAs
          (@GateSystem (@R))) cert97 cert200 cert198 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem
          (@R))) (@X))) cert210 cert211 cert102 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert28 cert199
          cert71 cert422 cert83) cert421 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert71 cert199
          cert71 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert209 cert110 cert101
          cert83 cert422 cert83 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert201 cert199 (@X)
          (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert206 cert208 cert101 cert425 cert422
          (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert202 cert201 (@X) (inferInstanceAs (@Wires
          (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert203 cert205 cert101 (@Wiring.pack (@R) (inferInstanceAs
          (@GateSystem (@R))) (@X) cert28 cert21 cert75 cert64 cert426) cert425 (@Wires.run_assoc (@R) (inferInstanceAs
          (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert21 cert15
          cert19 cert64 cert53 cert68) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert75 cert21
          cert72 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert112 cert204 cert64
          cert426 cert64 cert424 cert163 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs
          (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert19 cert53 cert68))) (@Checks.ev_inv (@R)
          (inferInstanceAs (@GateSystem (@R))) cert199 cert201 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
          (@GateSystem (@R))) (@X))) cert207 cert422 cert425 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R)))
          (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert21 cert19 cert15 cert64 cert68
          cert53))) cert182) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert22 cert15 cert71 cert70 cert53 cert83)) (@Checks.ev_par (@R)
          (inferInstanceAs (@GateSystem (@R))) cert22 cert118 cert22 cert30 (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert213 cert138 cert70 cert169 cert70 cert55 (@Wires.run_id (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
          (@X))) cert22 cert70) cert194))) (@_root_.Eq.symm cert442 cert443 cert141 (@_root_.Eq.trans cert442 cert443
          cert445 cert141 (@_root_.Eq.trans cert442 cert443 (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R)))
          cert97 cert98 cert98 cert141 cert446) cert445 (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert98
          cert99 cert98 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert141 cert142 cert117)
          (@Checks.seqcongr (@R) (inferInstanceAs (@GateSystem (@R))) cert97 cert98 cert98 cert141 cert141 cert446 cert444
          (@_root_.Eq.refl cert442 cert141) (@inv_seq_self (@R) (inferInstanceAs (@GateSystem (@R))) cert99 cert98
          (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert117))) (@seq_id (@R) (inferInstanceAs
          (@GateSystem (@R))) cert97 cert98 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R)))))
          cert141))))))
  rw [e₁, e₂, coe_halfTime]
  unfold delta
  ring

theorem delta_step_le (p q : Particle X A) :
    delta p.step q ≤ delta p q := by
  refine le_of_sq_le_sq ((delta_step_sq ..).trans (sub_le_self _ ?_)) (delta_nonneg ..)
  positivity

theorem imp_step (p : Particle X A) :
    delta p.step p.step ^ 2 ≤ (1 / 2) * delta p p ^ 2 := by
  refine (delta_step_sq ..).trans ?_
  rw [delta_comm p p.step]
  linear_combination delta_step_sq p p

def series (p : Particle X A) : ℕ → Particle X A
  | 0 => p
  | n+1 => (series p n).step

theorem delta_series_anti (p q : Particle X A) :
    Antitone (fun n => delta (p.series n) q) :=
  antitone_nat_of_succ_le (fun _ => delta_step_le ..)

theorem delta_series_le (p q : Particle X A) (n : ℕ) :
    delta (p.series n) q ≤ delta p q :=
  delta_series_anti p q (Nat.zero_le n)

/-- Mutual discrepancies controlled by the sum of impurities. -/
theorem delta_series (p : Particle X A) (m n : ℕ) :
    delta (p.series m) (p.series n) ≤
      delta (p.series m) (p.series m) + delta (p.series n) (p.series n) := by
  rcases le_total m n with h | h
  · rw [delta_comm]
    exact le_add_of_le_of_nonneg (delta_series_anti _ _ h) (delta_nonneg ..)
  · exact le_add_of_nonneg_of_le (delta_nonneg ..) (delta_series_anti _ _ h)

theorem tendsto_imp (p : Particle X A) :
    Tendsto (fun n => delta (p.series n) (p.series n)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const (delta p p ^ 2) |>.sqrt
  rw [zero_mul, Real.sqrt_zero] at h
  refine squeeze_zero (fun _ => delta_nonneg ..) ?_ h
  intro n
  apply Real.le_sqrt_of_sq_le
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series, pow_succ' _ n, mul_assoc]
    exact (imp_step ..).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- A state locally shadowing all the purification steps. -/
def Resolves (p : Particle X A) (x : X A) : Prop :=
  ∀ n, delta (atom x) (p.series n) ≤ delta (p.series n) (p.series n)

theorem Resolves.tendsto {p : Particle X A} {x : X A} (h : Resolves p x) :
    Tendsto (fun n => delta (atom x) (p.series n)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => delta_nonneg ..) h p.tendsto_imp

variable [CompleteSpace (X A)]

theorem resolves_of_approx
    (hs : ∀ (p : Particle X A), ∀ {ε : ℝ}, 0 < ε → ∃ x, delta (atom x) p ≤ delta p p + ε)
    (p : Particle X A) : ∃ x, Resolves p x := by
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose y hy using fun n => hs (p.series n) (hr n)
  have hi := p.tendsto_imp
  have ht : Tendsto (fun n => delta (atom (y n)) (p.series n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => delta_nonneg ..) hy (by simpa only [add_zero] using hi.add hr')
  have hc : CauchySeq y := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hlim := ht.add hi
    rw [add_zero] at hlim
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← delta_atom_atom]
    refine (delta_triangle _ (p.series m) _).trans_lt ?_
    rw [delta_comm (p.series m)]
    have h₁ : _ < ε / 2 := hN m hm
    have h₂ : _ < ε / 2 := hN n hn
    linear_combination h₁ + h₂ + delta_triangle (atom (y n)) (p.series n) (p.series m) +
      delta_series p n m
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  have hz : Tendsto (fun n => delta (atom x) (p.series n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => delta_nonneg ..) (fun n => delta_triangle _ (atom (y n)) _) ?_
    simp_rw [delta_atom_atom, dist_comm x]
    simpa only [add_zero] using (tendsto_iff_dist_tendsto_zero.mp hx).add ht
  refine ⟨x, fun n => ?_⟩
  rw [← zero_add (delta (p.series n) (p.series n))]
  refine ge_of_tendsto (hz.add_const _) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (delta_triangle ..).trans (add_le_add le_rfl (delta_series_anti _ _ hm))

theorem exists_resolves [Saturated X] (p : Particle X A) : ∃ x, Resolves p x := by
  apply resolves_of_approx _ p
  intro q ε hε
  obtain ⟨x,hx⟩ := saturated_iff.mp (inferInstance : Saturated X) q
  exact ⟨x, le_add_of_le_of_nonneg hx hε.le⟩

end Particle

/-! ## Saturation is inherited by the core -/

variable {X} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [∀ A, Space (X A)]

theorem tendsto_amp_pairing (x y : X A) :
    Tendsto (fun n => dist (amp x n) (amp y n) / 2 ^ n) atTop (𝓝 √(pairing x y x y)) :=
  (tendsto_sq_amp x y).sqrt.congr (fun _ => Real.sqrt_sq (by positivity))

theorem pairing_triangle (x y z : X A) :
    √(pairing x z x z) ≤ √(pairing x y x y) + √(pairing y z y z) := by
  refine le_of_tendsto_of_tendsto' (tendsto_amp_pairing ..)
    ((tendsto_amp_pairing ..).add (tendsto_amp_pairing ..)) ?_
  intro n
  rw [← add_div]
  gcongr
  exact dist_triangle ..

theorem pairing_spectator (x y : X A) (b : X B) :
    pairing (x ⊠ b) (y ⊠ b) (x ⊠ b) (y ⊠ b) = pairing x y x y := by
  rw [pairing_pack, (Balanced.refl b).pairing_zero, pairing_pack', pairing_symm _ _ b,
    (Balanced.refl b).pairing_zero, add_zero, add_zero]

namespace Particle

variable [Anchor X]

def Centered (p : Particle X A) : Prop :=
  Balanced (basePt p.bath) p.bg ∧ Balanced (basePt _) p.body

private theorem via_gate {y : X A} (h : Balanced (basePt _) y) (g : A ⇝ B) :
    Balanced (basePt _) (run g y) :=
  (Anchor.run_balanced g).trans (h.run g)

theorem Centered.step {p : Particle X A} (h : p.Centered) : p.step.Centered := by
  have hp : Balanced (basePt _) (p.body ⊠ p.bg) := by
    rw [Anchor.base_pair]; exact h.2.pack h.1
  dsimp +instances only [Centered, Particle.step]
  constructor
  · rw [Anchor.base_pair]; exact h.1.pack h.1
  · apply via_gate
    simpa only [chord_same] using hp.chord (via_gate hp wakeG) halfTime

theorem Centered.series {p : Particle X A} (h : p.Centered) (n : ℕ) : (p.series n).Centered := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step

variable [Coherent R]

theorem Centered.pairing {p : Particle X A} (h : p.Centered) (x : X A) :
    √(pairing (basePt A) x (basePt A) x) ≤ delta (atom x) p := by
  have hb : Balanced (basePt A ⊠ p.bg) p.body := by
    refine Balanced.trans ?_ h.2
    rw [Anchor.base_pair]
    exact (Balanced.refl _).pack h.1.symm
  rw [← pairing_spectator _ _ p.bg, delta_atom]
  refine (pairing_triangle _ p.body _).trans ?_
  rw [(balanced_iff ..).mp hb, Real.sqrt_zero, zero_add, dist_comm]
  apply Real.sqrt_le_iff.mpr
  rw [sq]
  exact ⟨dist_nonneg, pairing_le ..⟩

theorem Centered.balanced {p : Particle X A} (h : p.Centered) {x : X A} (hx : Resolves p x) :
    Balanced (basePt _) x := by
  rw [balanced_iff]
  have hz := ge_of_tendsto' hx.tendsto (fun n => (h.series n).pairing x)
  exact le_antisymm (by simpa using (Real.sqrt_le_iff.mp hz).2) (pairing_nonneg ..)

end Particle

variable [Coherent R]

instance [Anchor X] [∀ A, CompleteSpace (X A)] [Saturated X] :
    Saturated (CoreState X) where
  split {A B} y b := by
    let p : Particle X A := ⟨B,b.val,y.val⟩
    have hp : p.Centered := ⟨b.balanced,y.balanced⟩
    obtain ⟨x,hx⟩ := p.exists_resolves
    refine ⟨⟨x, hp.balanced hx⟩, ?_⟩
    have hi : Particle.delta (Particle.atom x) p ≤ p.delta p := hx 0
    rw [Particle.delta_atom, dist_comm] at hi
    exact hi

/-! ## Splitting -/

namespace Particle

def Extracts (p : Particle X A) (x : X A) : Prop :=
  ∃ b, p.body = x ⊠ b

omit [Coherent R] in
theorem Extracts.step {p : Particle X A} {x : X A}
    (h : p.Extracts x) : p.step.Extracts x := by
  obtain ⟨b,hb⟩ := h
  dsimp +instances only [Extracts, Particle.step]
  rw [hb, (isometry_run _).map_chord]
  refine ⟨chord (b ⊠ p.bg) (p.bg ⊠ b) halfTime, ?_⟩
  rw [pack_chord_left]
  simp [wakeG, run_seq]

theorem step_tens (p : Particle X A) (q : Particle X B) :
    (p.step.tens q.step).body = run (idG ⨷ weaveG) (p.tens q).step.body := by
  dsimp +instances only [step, tens, weaveG, wakeG]
  simp only [(isometry_run _).map_chord, ← chord_pack']
  exact congrArg₂ (fun x y => chord x y halfTime) (by exact (
      let cert15 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert16 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15);
      let cert17 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert15);
      let cert21 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q));
      let cert22 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert21);
      let cert23 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert21);
      let cert24 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert23);
      let cert25 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert22);
      let cert26 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert21);
      let cert27 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert26);
      let cert28 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B));
      let cert29 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert15);
      let cert30 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert21);
      let cert31 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert30);
      let cert32 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert31);
      let cert37 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert29);
      let cert38 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert30);
      let cert39 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert37 cert38);
      let cert42 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 cert15);
      let cert43 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert21 cert21);
      let cert44 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert23 cert37 cert38 cert42 cert43);
      let cert45 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert37 (@B));
      let cert46 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert45 cert30);
      let cert48 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert37 (@B) cert30);
      let cert49 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert46 cert39 cert48);
      let cert50 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert29);
      let cert51 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert50 cert30);
      let cert52 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 (@B));
      let cert53 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert52);
      let cert54 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert29 (@B));
      let cert55 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert29);
      let cert56 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert55);
      let cert58 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
      let cert60 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert29 (@B));
      let cert61 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert52 (@A) cert55 cert58 cert60);
      let cert62 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) cert29);
      let cert63 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert50 cert56 cert62);
      let cert64 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert53 cert56 cert50 cert61 cert63);
      let cert65 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert45 cert53 cert50 cert54 cert64);
      let cert66 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert30);
      let cert67 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert45 cert30 cert50 cert30 cert65 cert66);
      let cert68 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert29 cert30);
      let cert69 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert46 cert51 cert32 cert67 cert68);
      let cert70 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert46 cert32 cert49 cert69);
      let cert71 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert39 cert32 cert44 cert70);
      let cert72 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert26 cert26);
      let cert73 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert72);
      let cert74 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert26);
      let cert75 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert74 cert26);
      let cert76 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 (@B));
      let cert77 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert76 cert21);
      let cert78 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 (@B) cert21);
      let cert79 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert77 cert25 cert78);
      let cert80 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert15);
      let cert81 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert80 cert21);
      let cert82 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 (@B));
      let cert83 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert82);
      let cert84 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 (@B));
      let cert85 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert15);
      let cert86 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert85);
      let cert87 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 (@B));
      let cert88 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert82 (@A) cert85 cert58 cert87);
      let cert89 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) cert15);
      let cert90 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert80 cert86 cert89);
      let cert91 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert83 cert86 cert80 cert88 cert90);
      let cert92 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert76 cert83 cert80 cert84 cert91);
      let cert93 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert21);
      let cert94 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert76 cert21 cert80 cert21 cert92 cert93);
      let cert95 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert15 cert21);
      let cert96 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert77 cert81 cert74 cert94 cert95);
      let cert97 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert77 cert74 cert79 cert96);
      let cert98 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert15);
      let cert99 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert21 cert15 cert21 cert98 cert93);
      let cert100 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert26 cert74 cert26 cert97
        cert99);
      let cert101 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert26 cert26);
      let cert102 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert75 cert73 cert100 cert101);
      let cert103 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert28);
      let cert104 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert26 cert15);
      let cert105 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert104 cert21);
      let cert106 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert26 cert15 cert21);
      let cert107 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert105 cert72 cert106);
      let cert108 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert21);
      let cert109 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert108 cert21);
      let cert110 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert15);
      let cert111 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert110);
      let cert112 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert21 cert15);
      let cert113 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert26);
      let cert114 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert15);
      let cert115 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert110 cert15 cert26 cert98
        cert114);
      let cert116 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert15 cert21);
      let cert117 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert108 cert113 cert116);
      let cert118 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert111 cert113 cert108 cert115 cert117);
      let cert119 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert104 cert111 cert108 cert112 cert118);
      let cert120 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert104 cert21 cert108 cert21 cert119
        cert93);
      let cert121 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert21 cert21);
      let cert122 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert105 cert109 cert31 cert120 cert121);
      let cert123 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert72 cert105 cert31 cert107 cert122);
      let cert124 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert72 cert28 cert31 cert103
        cert123);
      let cert125 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert73 cert32 cert102 cert124);
      let cert126 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert32);
      let cert127 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32 cert32 cert71 cert126);
      let cert128 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert32 cert125);
      let cert129 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32 cert27 cert127 cert128);
      let cert132 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))));
      let cert134 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert136 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert137 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert16 cert15 cert134 cert136);
      let cert138 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q));
      let cert139 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q));
      let cert140 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert22 cert21 cert138 cert139);
      let cert141 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert17 cert23 cert137 cert140);
      let cert142 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert16 cert22 cert134 cert138);
      let cert143 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert15 cert21 cert136 cert139);
      let cert144 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert25 cert26 cert142 cert143);
      let cert146 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert17 cert37 cert42 cert137);
      let cert147 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert23 cert38 cert43 cert140);
      let cert148 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert37 cert38 cert146 cert147);
      let cert150 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert25 cert74 cert97 cert142);
      let cert151 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert74 cert26 cert150 cert143);
      let cert152 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert75 cert73 cert101 cert151);
      let cert167 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert21 cert139);
      let cert178 := (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32);
      let cert179 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert27 cert32 cert129 cert125);
      let cert181 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32 cert32 cert127 cert126);
      let cert182 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert27 cert32 cert128 cert125);
      let cert199 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert26);
      let cert200 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert199);
      let cert201 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert23);
      let cert202 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert201);
      let cert203 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert15 cert23);
      let cert204 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert16);
      let cert205 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert22);
      let cert206 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert205 cert21);
      let cert207 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert22 cert21);
      let cert208 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert206 cert201 cert207);
      let cert209 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert15);
      let cert210 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert209 cert21);
      let cert211 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert22);
      let cert212 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert205 cert21 cert209 cert21 cert211
        cert93);
      let cert213 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert15 cert21);
      let cert214 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert206 cert210 cert199 cert212 cert213);
      let cert215 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert201 cert206 cert199 cert208 cert214);
      let cert216 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert201 cert16 cert199 cert204
        cert215);
      let cert217 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert202 cert200 cert203 cert216);
      let cert218 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert22 cert26);
      let cert219 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert200 cert218);
      let cert220 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert200 cert27 cert217 cert219);
      let cert425 := (@fun (xarg1 : (∀ (xarg1 : (@R)), (Sort 1))) => let cert235 := (@_root_.Prod (@xarg1 (@A)) (@xarg1
        cert15));
      let cert236 := (@_root_.Prod cert235 (@xarg1 cert15));
      let cert239 := (@_root_.Prod (@xarg1 (@B)) (@xarg1 cert21));
      let cert240 := (@_root_.Prod cert239 (@xarg1 cert21));
      let cert241 := (@_root_.Prod cert236 cert240);
      let cert271 := (@fun (xarg4 : (@xarg1 cert15)) => (@xarg4));
      let cert280 := (@fun (xarg4 : (@xarg1 cert21)) => (@xarg4));
      let cert424 := (@fun (xarg2 : (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1))) => let cert245 :=
        (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
      (@fun (xarg3 : (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2))) => let cert275 :=
        (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert15);
      let cert283 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert21);
      (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert27 (@xarg1) (@xarg2) (@xarg3) cert241 (@fun
        (xarg4 : cert241) => let cert248 := ((((@xarg4)).1).1).1;
      let cert249 := ((((@xarg4)).1).1).2;
      let cert250 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 (@A) cert15 cert248
        cert249);
      let cert252 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert16 cert15 cert250
        (((@xarg4)).1).2);
      let cert255 := ((((@xarg4)).2).1).1;
      let cert256 := ((((@xarg4)).2).1).2;
      let cert257 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 (@B) cert21 cert255
        cert256);
      let cert259 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert22 cert21 cert257
        (((@xarg4)).2).2);
      let cert260 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert17 cert23 cert252
        cert259);
      cert260) cert129 cert220 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert23 (@xarg1)
        (@xarg2) (@xarg3) cert236 cert240 (@fun (xarg4 : cert236) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) cert245 cert16 cert15 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245
        (@A) cert15 (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2)) (@fun (xarg4 : cert240) => (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert22 cert21 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert245 (@B) cert21 (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2))
        (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert15 (@xarg1) (@xarg2) (@xarg3) cert235
        (@xarg1 cert15) (@fun (xarg4 : cert235) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        cert245 (@A) cert15 ((@xarg4)).1 ((@xarg4)).2)) cert271 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem
        (@R))) (@A) cert15 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert15) (@fun (xarg4 : (@xarg1 (@A))) =>
        (@xarg4)) cert271 (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@A))
        cert275) cert275) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert21 (@xarg1) (@xarg2)
        (@xarg3) cert239 (@xarg1 cert21) (@fun (xarg4 : cert239) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) cert245 (@B) cert21 ((@xarg4)).1 ((@xarg4)).2)) cert280 (@Checks.richPair (@R) (inferInstanceAs
        (@GateSystem (@R))) (@B) cert21 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@B)) (@xarg1 cert21) (@fun (xarg4 : (@xarg1
        (@B))) => (@xarg4)) cert280 (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        (@xarg3) (@B)) cert283) cert283)) (@fun (xarg4 : cert241) => let cert248 := ((((@xarg4)).1).1).1;
      let cert249 := ((((@xarg4)).1).1).2;
      let cert250 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 (@A) cert15 cert248
        cert249);
      let cert252 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert16 cert15 cert250
        (((@xarg4)).1).2);
      let cert255 := ((((@xarg4)).2).1).1;
      let cert256 := ((((@xarg4)).2).1).2;
      let cert257 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 (@B) cert21 cert255
        cert256);
      let cert259 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert22 cert21 cert257
        (((@xarg4)).2).2);
      let cert260 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert17 cert23 cert252
        cert259);
      let cert290 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert16 cert22 cert250
        cert257);
      let cert291 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert15 cert21
        (((@xarg4)).1).2 (((@xarg4)).2).2);
      let cert292 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert25 cert26 cert290
        cert291);
      let cert293 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert24 cert27 cert220
        cert260);
      let cert295 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 (@A) (@B) cert248 cert255);
      let cert296 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert15 cert15 cert249
        (((@xarg4)).1).2);
      let cert297 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert21 cert21 cert256
        (((@xarg4)).2).2);
      let cert298 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert29 cert30 cert296
        cert297);
      let cert299 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert28 cert31 cert295
        cert298);
      let cert300 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 (@A) cert29 cert248
        cert296);
      let cert301 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 (@B) cert30 cert255
        cert297);
      let cert302 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert37 cert38 cert300
        cert301);
      let cert308 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert37 (@B) cert300
        cert255);
      let cert309 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert45 cert30 cert308
        cert297);
      let cert313 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert28 cert29 cert295
        cert296);
      let cert315 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert29 (@B) cert296
        cert255);
      let cert316 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 (@A) cert52 cert248
        cert315);
      let cert318 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 (@B) cert29 cert255
        cert296);
      let cert319 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 (@A) cert55 cert248
        cert318);
      let cert321 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert248);
      let cert337 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert15 cert21 cert249
        cert256);
      let cert338 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert26 cert26 cert337
        cert291);
      let cert339 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert28 cert72 cert295
        cert338);
      let cert340 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert28 cert26 cert295
        cert337);
      let cert342 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert16 (@B) cert250
        cert255);
      let cert343 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert76 cert21 cert342
        cert256);
      let cert346 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert28 cert15 cert295
        cert249);
      let cert348 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert15 (@B) cert249
        cert255);
      let cert349 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 (@A) cert82 cert248
        cert348);
      let cert351 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 (@B) cert15 cert255
        cert249);
      let cert352 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 (@A) cert85 cert248
        cert351);
      let cert365 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 (((@xarg4)).2).2);
      let cert371 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert26 cert15 cert337
        (((@xarg4)).1).2);
      let cert372 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert104 cert21 cert371
        (((@xarg4)).2).2);
      let cert375 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert29 cert21 cert296
        cert256);
      let cert377 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert21 cert15 cert256
        (((@xarg4)).1).2);
      let cert378 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert15 cert110 cert249
        cert377);
      let cert380 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert15 cert21
        (((@xarg4)).1).2 cert256);
      let cert381 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert15 cert26 cert249
        cert380);
      let cert397 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert22 cert26 cert257
        cert291);
      let cert398 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert16 cert199 cert250
        cert397);
      let cert399 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert15 cert23
        (((@xarg4)).1).2 cert259);
      let cert403 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert15 cert22
        (((@xarg4)).1).2 cert257);
      let cert404 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert205 cert21 cert403
        (((@xarg4)).2).2);
      let cert407 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert22 cert15 cert257
        (((@xarg4)).1).2);
      (@_root_.Eq.trans (@xarg1 cert27) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert24
        cert27 cert129 cert260) cert292 cert293 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32
        cert27 (@xarg1) (@xarg2) cert127 cert128 cert260 cert299 cert292 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert24 cert32 cert32 (@xarg1) (@xarg2) cert71 cert126 cert260 cert299 cert299 (@Checks.ev_seq
        (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert39 cert32 (@xarg1) (@xarg2) cert44 cert70 cert260 cert302
        cert299 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert23 cert37 cert38 (@xarg1) (@xarg2)
        cert42 cert43 cert252 cert259 cert300 cert301 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) (@A) cert15 cert15 cert248 cert249 (((@xarg4)).1).2) (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) cert21 cert21 cert255 cert256 (((@xarg4)).2).2)) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert39 cert46 cert32 (@xarg1) (@xarg2) cert49 cert69 cert302 cert309 cert299
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert46 cert39 (@xarg1) (@xarg2) cert48 cert309 cert302
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert37 (@B) cert30 cert300 cert255
        cert297)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert46 cert51 cert32 (@xarg1) (@xarg2) cert67
        cert68 cert309 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert50 cert30 cert313
        cert297) cert299 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert45 cert30 cert50 cert30 (@xarg1)
        (@xarg2) cert65 cert66 cert308 cert297 cert313 cert297 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
        cert45 cert53 cert50 (@xarg1) (@xarg2) cert54 cert64 cert308 cert316 cert313 (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert29 (@B) cert248 cert296 cert255) (@Checks.ev_seq
        (@R) (inferInstanceAs (@GateSystem (@R))) cert53 cert56 cert50 (@xarg1) (@xarg2) cert61 cert63 cert316 cert319
        cert313 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert52 (@A) cert55 (@xarg1) (@xarg2)
        cert58 cert60 cert248 cert315 cert248 cert318 cert321 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert29 (@B) cert296 cert255)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert50
        cert56 (@xarg1) (@xarg2) cert62 cert313 cert319 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) (@A) (@B) cert29 cert248 cert255 cert296)))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) (@xarg2) cert30 cert297)) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert28 cert29 cert30 cert295 cert296 cert297)))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) (@xarg2) cert32 cert299)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert32
        (@xarg1) (@xarg2) cert125 cert292 cert299 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert73
        cert32 (@xarg1) (@xarg2) cert102 cert124 cert292 cert339 cert299 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert27 cert75 cert73 (@xarg1) (@xarg2) cert100 cert101 cert292 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert74 cert26 cert340 cert291) cert339 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert25 cert26 cert74 cert26 (@xarg1) (@xarg2) cert97 cert99 cert290 cert291
        cert340 cert291 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert77 cert74 (@xarg1) (@xarg2)
        cert79 cert96 cert290 cert343 cert340 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert77 cert25
        (@xarg1) (@xarg2) cert78 cert343 cert290 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert16 (@B) cert21 cert250 cert255 cert256)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
        cert77 cert81 cert74 (@xarg1) (@xarg2) cert94 cert95 cert343 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) cert245 cert80 cert21 cert346 cert256) cert340 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
        (@R))) cert76 cert21 cert80 cert21 (@xarg1) (@xarg2) cert92 cert93 cert342 cert256 cert346 cert256
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert76 cert83 cert80 (@xarg1) (@xarg2) cert84 cert91
        cert342 cert349 cert346 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert15
        (@B) cert248 cert249 cert255) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert83 cert86 cert80
        (@xarg1) (@xarg2) cert88 cert90 cert349 cert352 cert346 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R)))
        (@A) cert82 (@A) cert85 (@xarg1) (@xarg2) cert58 cert87 cert248 cert348 cert248 cert351 cert321 (@Wires.run_swap
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 (@B) cert249 cert255)) (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert80 cert86 (@xarg1) (@xarg2) cert89 cert346 cert352 (@Wires.run_assoc
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (@B) cert15 cert248 cert255 cert249))))
        (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 cert256)) (@Wires.run_assoc
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert28 cert15 cert21 cert295 cert249 cert256)))
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert21 cert15 cert21 (@xarg1) (@xarg2) cert98
        cert93 (((@xarg4)).1).2 (((@xarg4)).2).2 (((@xarg4)).1).2 (((@xarg4)).2).2 (@Wires.run_id (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 (((@xarg4)).1).2) cert365)) (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert28 cert26 cert26 cert295 cert337 cert291)) (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert28 cert72 cert28 cert31 (@xarg1) (@xarg2) cert103 cert123 cert295
        cert338 cert295 cert298 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert28
        cert295) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert72 cert105 cert31 (@xarg1) (@xarg2)
        cert107 cert122 cert338 cert372 cert298 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert105 cert72
        (@xarg1) (@xarg2) cert106 cert372 cert338 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert26 cert15 cert21 cert337 (((@xarg4)).1).2 (((@xarg4)).2).2)) (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert105 cert109 cert31 (@xarg1) (@xarg2) cert120 cert121 cert372 (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert108 cert21 cert375 (((@xarg4)).2).2) cert298
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert104 cert21 cert108 cert21 (@xarg1) (@xarg2) cert119
        cert93 cert371 (((@xarg4)).2).2 cert375 (((@xarg4)).2).2 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
        (@R))) cert104 cert111 cert108 (@xarg1) (@xarg2) cert112 cert118 cert371 cert378 cert375 (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 cert21 cert15 cert249 cert256 (((@xarg4)).1).2)
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert111 cert113 cert108 (@xarg1) (@xarg2) cert115
        cert117 cert378 cert381 cert375 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert110 cert15
        cert26 (@xarg1) (@xarg2) cert98 cert114 cert249 cert377 cert249 cert380 (@Wires.run_id (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 cert249) (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert21 cert15 cert256 (((@xarg4)).1).2)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem
        (@R))) cert108 cert113 (@xarg1) (@xarg2) cert116 cert375 cert381 (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 cert15 cert21 cert249 (((@xarg4)).1).2 cert256)))) cert365)
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert29 cert21 cert21 cert296
        cert256 (((@xarg4)).2).2))))))) (@_root_.Eq.symm (@xarg1 cert27) cert293 cert292 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert24 cert200 cert27 (@xarg1) (@xarg2) cert217 cert219 cert260 cert398
        cert292 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert202 cert200 (@xarg1) (@xarg2)
        cert203 cert216 cert260 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert245 cert16 cert201
        cert250 cert399) cert398 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16
        cert15 cert23 cert250 (((@xarg4)).1).2 cert259) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert16
        cert201 cert16 cert199 (@xarg1) (@xarg2) cert204 cert215 cert250 cert399 cert250 cert397 (@Wires.run_id (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert250) (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert201 cert206 cert199 (@xarg1) (@xarg2) cert208 cert214 cert399 cert404 cert397
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert206 cert201 (@xarg1) (@xarg2) cert207 cert404
        cert399 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 cert22 cert21
        (((@xarg4)).1).2 cert257 (((@xarg4)).2).2)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert206
        cert210 cert199 (@xarg1) (@xarg2) cert212 cert213 cert404 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) cert245 cert209 cert21 cert407 (((@xarg4)).2).2) cert397 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert205 cert21 cert209 cert21 (@xarg1) (@xarg2) cert211 cert93 cert403 (((@xarg4)).2).2
        cert407 (((@xarg4)).2).2 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15
        cert22 (((@xarg4)).1).2 cert257) cert365) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert22 cert15 cert21 cert257 (((@xarg4)).1).2 (((@xarg4)).2).2))))) (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert27 cert200 (@xarg1) (@xarg2) cert218 cert292 cert398 (@Wires.run_assoc
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert22 cert26 cert250 cert257 cert291)))))))));
      cert424);
      let cert428 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert22 cert26 cert138 cert143);
      let cert429 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert16 cert199 cert134 cert428);
      let cert430 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert15 cert23 cert136 cert140);
      let cert435 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert15 cert22 cert136 cert138);
      let cert436 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert205 cert21 cert435 cert139);
      let cert440 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert22 cert15 cert138 cert136);
      (@Checks.finished_state (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert27 cert32 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert71 cert125 cert129 cert141 cert144 (@Wiring.run (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert39 cert32 cert70 cert148) (@Wiring.run (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert73 cert32 cert124 cert152) (@Checks.ev_compile (@R)
        (inferInstanceAs (@GateSystem (@R))) cert24 cert39 cert32 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert44 cert141 cert148 cert70 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
        (@R))) cert17 cert23 cert37 cert38 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert42 cert43 cert137 cert140 cert146 cert147 (@_root_.Eq.refl (@X cert37) cert146) (@_root_.Eq.refl (@X cert38)
        cert147))) (@Checks.ev_compile (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert73 cert32 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert102 cert144 cert152 cert124
        (@Checks.ev_compile (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert75 cert73 (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert100 cert144 cert151 cert101 (@Checks.ev_par (@R)
        (inferInstanceAs (@GateSystem (@R))) cert25 cert26 cert74 cert26 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert97 cert99 cert142 cert143 cert150 cert143 (@_root_.Eq.refl (@X
        cert74) cert150) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert21 cert15 cert21 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert98 cert93 cert136 cert139 cert136
        cert139 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert136) cert167)))) (@Checks.abraid (@R) (inferInstanceAs
        (@GateSystem (@R))) cert24 cert27 cert32 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R)))))
        cert71 cert125 cert129 (@_root_.Eq.symm cert178 cert179 cert127 (@_root_.Eq.trans cert178 cert179 cert181 cert127
        (@_root_.Eq.trans cert178 cert179 (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32 cert32
        cert127 cert182) cert181 (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32 cert27 cert32
        (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert127 cert128 cert125)
        (@Checks.seqcongr (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32 cert32 cert127 cert127 cert182 cert126
        (@_root_.Eq.refl cert178 cert127) (@inv_seq_self (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert32
        (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert125))) (@seq_id (@R) (inferInstanceAs
        (@GateSystem (@R))) cert24 cert32 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R)))))
        cert127)))) (@Checks.ev_via (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert27 (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert129 cert220 cert141 cert144 (@Coherent.ext (@R)
        (inferInstanceAs (@GateSystem (@R))) (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R)))))
        cert24 cert27 cert129 cert220 cert425) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert200
        cert27 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert217 cert219 cert141
        cert429 cert144 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert202 cert200 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert203 cert216 cert141 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert132 cert16 cert201 cert134 cert430) cert429 (@Wires.run_assoc
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert16 cert15 cert23 cert134 cert136 cert140) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R)))
        cert16 cert201 cert16 cert199 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert204 cert215 cert134 cert430 cert134 cert428 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert16 cert134) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert201 cert206 cert199 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert208 cert214 cert430 cert436 cert428 (@Checks.ev_inv (@R) (inferInstanceAs
        (@GateSystem (@R))) cert206 cert201 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert207 cert436 cert430 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert22 cert21 cert136 cert138 cert139))
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert206 cert210 cert199 (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert212 cert213 cert436 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) cert132 cert209 cert21 cert440 cert139) cert428 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert205 cert21 cert209 cert21 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert211 cert93 cert435 cert139 cert440 cert139 (@Wires.run_swap (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert22
        cert136 cert138) cert167) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert22 cert15 cert21 cert138 cert136 cert139)))))
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert200 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert218 cert144 cert429 (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert16 cert22
        cert26 cert134 cert138 cert143))))))) (by exact (
      let cert15 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert16 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15);
      let cert17 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert15);
      let cert21 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q));
      let cert22 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert21);
      let cert23 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert21);
      let cert24 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert23);
      let cert25 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert22);
      let cert26 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert21);
      let cert27 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert26);
      let cert28 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B));
      let cert29 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert15);
      let cert30 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert21);
      let cert31 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert30);
      let cert32 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert31);
      let cert37 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert29);
      let cert38 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert30);
      let cert39 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert37 cert38);
      let cert42 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 cert15);
      let cert44 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
      let cert46 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert15);
      let cert47 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert29 (@A) cert29 cert44 cert46);
      let cert49 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert37 cert42);
      let cert50 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert37 cert37 cert17 cert47 cert49);
      let cert51 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert37 cert17 cert42 cert50);
      let cert52 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert17 cert37 cert51 cert42);
      let cert53 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert21 cert21);
      let cert54 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@B));
      let cert55 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert21);
      let cert56 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert30 (@B) cert30 cert54 cert55);
      let cert57 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert38 cert53);
      let cert58 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert38 cert38 cert23 cert56 cert57);
      let cert59 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert38 cert23 cert53 cert58);
      let cert60 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert23 cert38 cert59 cert53);
      let cert61 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert23 cert37 cert38 cert52 cert60);
      let cert62 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert37 (@B));
      let cert63 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert62 cert30);
      let cert64 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert37 (@B) cert30);
      let cert65 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert63 cert39 cert64);
      let cert66 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert29);
      let cert67 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert66 cert30);
      let cert68 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 (@B));
      let cert69 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert68);
      let cert70 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert29 (@B));
      let cert71 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert29);
      let cert72 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert71);
      let cert73 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert29 (@B));
      let cert74 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert68 (@A) cert71 cert44 cert73);
      let cert75 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) cert29);
      let cert76 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert66 cert72 cert75);
      let cert77 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert69 cert72 cert66 cert74 cert76);
      let cert78 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert62 cert69 cert66 cert70 cert77);
      let cert79 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert30);
      let cert80 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert62 cert30 cert66 cert30 cert78 cert79);
      let cert81 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert29 cert30);
      let cert82 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert63 cert67 cert32 cert80 cert81);
      let cert83 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert39 cert63 cert32 cert65 cert82);
      let cert84 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert39 cert32 cert61 cert83);
      let cert85 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert26 cert26);
      let cert86 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert85);
      let cert87 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert26);
      let cert88 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert87 cert26);
      let cert89 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 (@B));
      let cert90 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert89 cert21);
      let cert91 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 (@B) cert21);
      let cert92 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert25 cert91);
      let cert93 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert15);
      let cert94 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert21);
      let cert95 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 (@B));
      let cert96 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert95);
      let cert97 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert15 (@B));
      let cert98 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert15);
      let cert99 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert98);
      let cert100 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 (@B));
      let cert101 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert95 (@A) cert98 cert44 cert100);
      let cert102 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) cert15);
      let cert103 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert93 cert99 cert102);
      let cert104 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert99 cert93 cert101 cert103);
      let cert105 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert89 cert96 cert93 cert97 cert104);
      let cert106 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert21);
      let cert107 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert89 cert21 cert93 cert21 cert105
        cert106);
      let cert108 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert15 cert21);
      let cert109 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert94 cert87 cert107 cert108);
      let cert110 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert90 cert87 cert92 cert109);
      let cert111 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert15);
      let cert112 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert21 cert15 cert21 cert111
        cert106);
      let cert113 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert26 cert87 cert26 cert110
        cert112);
      let cert114 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert26 cert26);
      let cert115 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert28);
      let cert116 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert26 cert26);
      let cert117 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert85 cert28 cert85 cert115
        cert116);
      let cert118 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert88 cert86 cert114);
      let cert119 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert86 cert86 cert88 cert117 cert118);
      let cert120 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert88 cert86 cert88 cert114 cert119);
      let cert121 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert88 cert88 cert113 cert120);
      let cert122 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert88 cert86 cert121 cert114);
      let cert123 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert26 cert15);
      let cert124 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert123 cert21);
      let cert125 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert26 cert15 cert21);
      let cert126 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert124 cert85 cert125);
      let cert127 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert21);
      let cert128 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert127 cert21);
      let cert129 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert15);
      let cert130 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert129);
      let cert131 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert21 cert15);
      let cert132 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert26);
      let cert133 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert21 cert15);
      let cert134 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert129 cert15 cert26 cert111
        cert133);
      let cert135 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert15 cert21);
      let cert136 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert127 cert132 cert135);
      let cert137 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert130 cert132 cert127 cert134 cert136);
      let cert138 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert123 cert130 cert127 cert131 cert137);
      let cert139 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert123 cert21 cert127 cert21 cert138
        cert106);
      let cert140 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert29 cert21 cert21);
      let cert141 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert124 cert128 cert31 cert139 cert140);
      let cert142 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert85 cert124 cert31 cert126 cert141);
      let cert143 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert85 cert28 cert31 cert115
        cert142);
      let cert144 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert86 cert32 cert122 cert143);
      let cert145 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert32);
      let cert146 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32 cert32 cert84 cert145);
      let cert147 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert32 cert144);
      let cert148 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32 cert27 cert146 cert147);
      let cert151 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))));
      let cert153 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert155 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
      let cert156 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert16 cert15 cert153 cert155);
      let cert157 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q));
      let cert158 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q));
      let cert159 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert22 cert21 cert157 cert158);
      let cert160 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert17 cert23 cert156 cert159);
      let cert161 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert16 cert22 cert153 cert157);
      let cert162 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert15 cert21 cert155 cert158);
      let cert163 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert25 cert26 cert161 cert162);
      let cert165 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert17 cert17 cert51 cert156);
      let cert166 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert17 cert37 cert42 cert165);
      let cert167 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert23 cert23 cert59 cert159);
      let cert168 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert23 cert38 cert53 cert167);
      let cert169 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert37 cert38 cert166 cert168);
      let cert171 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert25 cert87 cert110 cert161);
      let cert172 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert87 cert26 cert171 cert162);
      let cert173 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert88 cert88 cert120 cert172);
      let cert174 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert88 cert86 cert114 cert173);
      let cert191 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert21 cert158);
      let cert203 := (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32);
      let cert204 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert27 cert32 cert148 cert144);
      let cert206 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32 cert32 cert146 cert145);
      let cert207 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert32 cert27 cert32 cert147 cert144);
      let cert224 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert26);
      let cert225 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert224);
      let cert226 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert23);
      let cert227 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert226);
      let cert228 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert15 cert23);
      let cert229 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert16);
      let cert230 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert22);
      let cert231 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert230 cert21);
      let cert232 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert22 cert21);
      let cert233 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert231 cert226 cert232);
      let cert234 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert15);
      let cert235 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert234 cert21);
      let cert236 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert22);
      let cert237 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert230 cert21 cert234 cert21 cert236
        cert106);
      let cert238 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert15 cert21);
      let cert239 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert231 cert235 cert224 cert237 cert238);
      let cert240 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert226 cert231 cert224 cert233 cert239);
      let cert241 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert226 cert16 cert224 cert229
        cert240);
      let cert242 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert227 cert225 cert228 cert241);
      let cert243 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert22 cert26);
      let cert244 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert225 cert243);
      let cert245 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert225 cert27 cert242 cert244);
      let cert483 := (@fun (xarg1 : (∀ (xarg1 : (@R)), (Sort 1))) => let cert260 := (@_root_.Prod (@xarg1 (@A)) (@xarg1
        cert15));
      let cert261 := (@_root_.Prod cert260 (@xarg1 cert15));
      let cert264 := (@_root_.Prod (@xarg1 (@B)) (@xarg1 cert21));
      let cert265 := (@_root_.Prod cert264 (@xarg1 cert21));
      let cert266 := (@_root_.Prod cert261 cert265);
      let cert296 := (@fun (xarg4 : (@xarg1 cert15)) => (@xarg4));
      let cert305 := (@fun (xarg4 : (@xarg1 cert21)) => (@xarg4));
      let cert482 := (@fun (xarg2 : (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1))) => let cert270 :=
        (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
      (@fun (xarg3 : (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2))) => let cert300 :=
        (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert15);
      let cert308 := (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert21);
      (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert27 (@xarg1) (@xarg2) (@xarg3) cert266 (@fun
        (xarg4 : cert266) => let cert273 := ((((@xarg4)).1).1).1;
      let cert274 := ((((@xarg4)).1).1).2;
      let cert275 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert15 cert273
        cert274);
      let cert277 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert16 cert15 cert275
        (((@xarg4)).1).2);
      let cert280 := ((((@xarg4)).2).1).1;
      let cert281 := ((((@xarg4)).2).1).2;
      let cert282 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@B) cert21 cert280
        cert281);
      let cert284 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert22 cert21 cert282
        (((@xarg4)).2).2);
      let cert285 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert17 cert23 cert277
        cert284);
      cert285) cert148 cert245 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert23 (@xarg1)
        (@xarg2) (@xarg3) cert261 cert265 (@fun (xarg4 : cert261) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) cert270 cert16 cert15 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270
        (@A) cert15 (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2)) (@fun (xarg4 : cert265) => (@Wiring.pack (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert22 cert21 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) cert270 (@B) cert21 (((@xarg4)).1).1 (((@xarg4)).1).2) ((@xarg4)).2))
        (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert15 (@xarg1) (@xarg2) (@xarg3) cert260
        (@xarg1 cert15) (@fun (xarg4 : cert260) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        cert270 (@A) cert15 ((@xarg4)).1 ((@xarg4)).2)) cert296 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem
        (@R))) (@A) cert15 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert15) (@fun (xarg4 : (@xarg1 (@A))) =>
        (@xarg4)) cert296 (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@A))
        cert300) cert300) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert21 (@xarg1) (@xarg2)
        (@xarg3) cert264 (@xarg1 cert21) (@fun (xarg4 : cert264) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) cert270 (@B) cert21 ((@xarg4)).1 ((@xarg4)).2)) cert305 (@Checks.richPair (@R) (inferInstanceAs
        (@GateSystem (@R))) (@B) cert21 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@B)) (@xarg1 cert21) (@fun (xarg4 : (@xarg1
        (@B))) => (@xarg4)) cert305 (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        (@xarg3) (@B)) cert308) cert308)) (@fun (xarg4 : cert266) => let cert273 := ((((@xarg4)).1).1).1;
      let cert274 := ((((@xarg4)).1).1).2;
      let cert275 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert15 cert273
        cert274);
      let cert277 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert16 cert15 cert275
        (((@xarg4)).1).2);
      let cert280 := ((((@xarg4)).2).1).1;
      let cert281 := ((((@xarg4)).2).1).2;
      let cert282 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@B) cert21 cert280
        cert281);
      let cert284 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert22 cert21 cert282
        (((@xarg4)).2).2);
      let cert285 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert17 cert23 cert277
        cert284);
      let cert315 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert16 cert22 cert275
        cert282);
      let cert316 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert15 cert21
        (((@xarg4)).1).2 (((@xarg4)).2).2);
      let cert317 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert25 cert26 cert315
        cert316);
      let cert318 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert24 cert27 cert245
        cert285);
      let cert320 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) (@B) cert273 cert280);
      let cert321 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert15 cert15
        (((@xarg4)).1).2 cert274);
      let cert322 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert21 cert21
        (((@xarg4)).2).2 cert281);
      let cert323 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert29 cert30 cert321
        cert322);
      let cert324 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert28 cert31 cert320
        cert323);
      let cert325 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert29 cert273
        cert321);
      let cert326 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@B) cert30 cert280
        cert322);
      let cert327 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert37 cert38 cert325
        cert326);
      let cert330 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert16 cert15 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert15 cert273 (((@xarg4)).1).2) cert274);
      let cert331 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert15 cert15 cert274
        (((@xarg4)).1).2);
      let cert332 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert29 cert273
        cert331);
      let cert336 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert273);
      let cert341 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert15 cert15
        cert273 (((@xarg4)).1).2 cert274);
      let cert347 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert22 cert21 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@B) cert21 cert280 (((@xarg4)).2).2) cert281);
      let cert348 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert21 cert21 cert281
        (((@xarg4)).2).2);
      let cert349 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@B) cert30 cert280
        cert348);
      let cert354 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) cert21 cert21
        cert280 (((@xarg4)).2).2 cert281);
      let cert360 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert37 (@B) cert325
        cert280);
      let cert361 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert62 cert30 cert360
        cert322);
      let cert364 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert28 cert29 cert320
        cert321);
      let cert366 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert29 (@B) cert321
        cert280);
      let cert367 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert68 cert273
        cert366);
      let cert369 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@B) cert29 cert280
        cert321);
      let cert370 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert71 cert273
        cert369);
      let cert385 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert15 cert21 cert274
        cert281);
      let cert386 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert26 cert26 cert316
        cert385);
      let cert387 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert28 cert85 cert320
        cert386);
      let cert389 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert87 cert26 (@Wiring.pack
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert28 cert26 cert320 cert316) cert385);
      let cert390 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert28 cert26 cert320
        cert385);
      let cert391 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert87 cert26 cert390
        cert316);
      let cert392 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert16 (@B) cert275
        cert280);
      let cert393 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert89 cert21 cert392
        cert281);
      let cert396 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert28 cert15 cert320
        cert274);
      let cert398 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert15 (@B) cert274
        cert280);
      let cert399 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert95 cert273
        cert398);
      let cert401 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@B) cert15 cert280
        cert274);
      let cert402 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 (@A) cert98 cert273
        cert401);
      let cert409 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 cert281);
      let cert414 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 (((@xarg4)).1).2);
      let cert415 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 (((@xarg4)).2).2);
      let cert418 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert26 cert26 cert385
        cert316);
      let cert419 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert28 cert85 cert320
        cert418);
      let cert421 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert28 cert320);
      let cert424 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert28 cert26 cert26
        cert320 cert316 cert385);
      let cert430 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert26 cert15 cert316
        cert274);
      let cert431 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert123 cert21 cert430
        cert281);
      let cert434 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert29 cert21 cert321
        (((@xarg4)).2).2);
      let cert436 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert21 cert15
        (((@xarg4)).2).2 cert274);
      let cert437 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert15 cert129
        (((@xarg4)).1).2 cert436);
      let cert439 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert15 cert21 cert274
        (((@xarg4)).2).2);
      let cert440 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert15 cert26
        (((@xarg4)).1).2 cert439);
      let cert455 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert22 cert26 cert282
        cert316);
      let cert456 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert16 cert224 cert275
        cert455);
      let cert457 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert15 cert23
        (((@xarg4)).1).2 cert284);
      let cert461 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert15 cert22
        (((@xarg4)).1).2 cert282);
      let cert462 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert230 cert21 cert461
        (((@xarg4)).2).2);
      let cert465 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert22 cert15 cert282
        (((@xarg4)).1).2);
      (@_root_.Eq.trans (@xarg1 cert27) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert24
        cert27 cert148 cert285) cert317 cert318 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert32
        cert27 (@xarg1) (@xarg2) cert146 cert147 cert285 cert324 cert317 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert24 cert32 cert32 (@xarg1) (@xarg2) cert84 cert145 cert285 cert324 cert324 (@Checks.ev_seq
        (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert39 cert32 (@xarg1) (@xarg2) cert61 cert83 cert285 cert327
        cert324 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert23 cert37 cert38 (@xarg1) (@xarg2)
        cert52 cert60 cert277 cert284 cert325 cert326 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert17
        cert17 cert37 (@xarg1) (@xarg2) cert51 cert42 cert277 cert330 cert325 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert17 cert37 cert17 (@xarg1) (@xarg2) cert42 cert50 cert277 cert332 cert330
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert15 cert15 cert273 cert274
        (((@xarg4)).1).2) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert37 cert37 cert17 (@xarg1)
        (@xarg2) cert47 cert49 cert332 cert325 cert330 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A)
        cert29 (@A) cert29 (@xarg1) (@xarg2) cert44 cert46 cert273 cert331 cert273 cert321 cert336 (@Wires.run_swap (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 cert15 cert274 (((@xarg4)).1).2)) (@Checks.ev_inv
        (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert37 (@xarg1) (@xarg2) cert42 cert330 cert325 cert341)))
        cert341) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert23 cert38 (@xarg1) (@xarg2) cert59
        cert53 cert284 cert347 cert326 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert38 cert23
        (@xarg1) (@xarg2) cert53 cert58 cert284 cert349 cert347 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem
        (@R))) (@xarg1) (@xarg2) (@B) cert21 cert21 cert280 cert281 (((@xarg4)).2).2) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert38 cert38 cert23 (@xarg1) (@xarg2) cert56 cert57 cert349 cert326 cert347
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert30 (@B) cert30 (@xarg1) (@xarg2) cert54 cert55
        cert280 cert348 cert280 cert322 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@B)
        cert280) (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert21 cert21 cert281
        (((@xarg4)).2).2)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert38 (@xarg1) (@xarg2)
        cert53 cert347 cert326 cert354))) cert354)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert39
        cert63 cert32 (@xarg1) (@xarg2) cert65 cert82 cert327 cert361 cert324 (@Checks.ev_inv (@R) (inferInstanceAs
        (@GateSystem (@R))) cert63 cert39 (@xarg1) (@xarg2) cert64 cert361 cert327 (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert37 (@B) cert30 cert325 cert280 cert322))
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert63 cert67 cert32 (@xarg1) (@xarg2) cert80 cert81
        cert361 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert66 cert30 cert364 cert322)
        cert324 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert62 cert30 cert66 cert30 (@xarg1) (@xarg2)
        cert78 cert79 cert360 cert322 cert364 cert322 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert62
        cert69 cert66 (@xarg1) (@xarg2) cert70 cert77 cert360 cert367 cert364 (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert29 (@B) cert273 cert321 cert280) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert69 cert72 cert66 (@xarg1) (@xarg2) cert74 cert76 cert367 cert370 cert364
        (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert68 (@A) cert71 (@xarg1) (@xarg2) cert44 cert73
        cert273 cert366 cert273 cert369 cert336 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert29 (@B) cert321 cert280)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert66 cert72
        (@xarg1) (@xarg2) cert75 cert364 cert370 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) (@A) (@B) cert29 cert273 cert280 cert321)))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert30 cert322)) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        cert28 cert29 cert30 cert320 cert321 cert322)))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert32 cert324)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert32
        (@xarg1) (@xarg2) cert144 cert317 cert324 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert86
        cert32 (@xarg1) (@xarg2) cert122 cert143 cert317 cert387 cert324 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert27 cert88 cert86 (@xarg1) (@xarg2) cert121 cert114 cert317 cert389 cert387
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert88 cert88 (@xarg1) (@xarg2) cert113 cert120
        cert317 cert391 cert389 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert26 cert87 cert26
        (@xarg1) (@xarg2) cert110 cert112 cert315 cert316 cert390 cert316 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert25 cert90 cert87 (@xarg1) (@xarg2) cert92 cert109 cert315 cert393 cert390 (@Checks.ev_inv
        (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert25 (@xarg1) (@xarg2) cert91 cert393 cert315
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 (@B) cert21 cert275 cert280
        cert281)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert90 cert94 cert87 (@xarg1) (@xarg2)
        cert107 cert108 cert393 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert93 cert21
        cert396 cert281) cert390 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert89 cert21 cert93 cert21
        (@xarg1) (@xarg2) cert105 cert106 cert392 cert281 cert396 cert281 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert89 cert96 cert93 (@xarg1) (@xarg2) cert97 cert104 cert392 cert399 cert396
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert15 (@B) cert273 cert274
        cert280) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert96 cert99 cert93 (@xarg1) (@xarg2) cert101
        cert103 cert399 cert402 cert396 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert95 (@A) cert98
        (@xarg1) (@xarg2) cert44 cert100 cert273 cert398 cert273 cert401 cert336 (@Wires.run_swap (@R) (inferInstanceAs
        (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 (@B) cert274 cert280)) (@Checks.ev_inv (@R) (inferInstanceAs
        (@GateSystem (@R))) cert93 cert99 (@xarg1) (@xarg2) cert102 cert396 cert402 (@Wires.run_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (@B) cert15 cert273 cert280 cert274)))) cert409)
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert28 cert15 cert21 cert320
        cert274 cert281))) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert15 cert21 cert15 cert21 (@xarg1)
        (@xarg2) cert111 cert106 (((@xarg4)).1).2 (((@xarg4)).2).2 (((@xarg4)).1).2 (((@xarg4)).2).2 cert414 cert415))
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert88 cert86 cert88 (@xarg1) (@xarg2) cert114 cert119
        cert391 cert419 cert389 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert28
        cert26 cert26 cert320 cert385 cert316) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert86 cert86
        cert88 (@xarg1) (@xarg2) cert117 cert118 cert419 cert387 cert389 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert28 cert85 cert28 cert85 (@xarg1) (@xarg2) cert115 cert116 cert320 cert418 cert320 cert386
        cert421 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert26 cert26 cert385
        cert316)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert88 cert86 (@xarg1) (@xarg2) cert114
        cert389 cert387 cert424)))) cert424) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert28 cert85
        cert28 cert31 (@xarg1) (@xarg2) cert115 cert142 cert320 cert386 cert320 cert323 cert421 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert85 cert124 cert31 (@xarg1) (@xarg2) cert126 cert141 cert386 cert431
        cert323 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert124 cert85 (@xarg1) (@xarg2) cert125
        cert431 cert386 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert26 cert15
        cert21 cert316 cert274 cert281)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert124 cert128 cert31
        (@xarg1) (@xarg2) cert139 cert140 cert431 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        cert270 cert127 cert21 cert434 cert281) cert323 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert123
        cert21 cert127 cert21 (@xarg1) (@xarg2) cert138 cert106 cert430 cert281 cert434 cert281 (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert123 cert130 cert127 (@xarg1) (@xarg2) cert131 cert137 cert430 cert437
        cert434 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 cert21 cert15
        (((@xarg4)).1).2 (((@xarg4)).2).2 cert274) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert130
        cert132 cert127 (@xarg1) (@xarg2) cert134 cert136 cert437 cert440 cert434 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert15 cert129 cert15 cert26 (@xarg1) (@xarg2) cert111 cert133 (((@xarg4)).1).2 cert436
        (((@xarg4)).1).2 cert439 cert414 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
        cert21 cert15 (((@xarg4)).2).2 cert274)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert127
        cert132 (@xarg1) (@xarg2) cert135 cert434 cert440 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) (@xarg2) cert15 cert15 cert21 (((@xarg4)).1).2 cert274 (((@xarg4)).2).2)))) cert409) (@Wires.run_assoc
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert29 cert21 cert21 cert321 (((@xarg4)).2).2
        cert281))))))) (@_root_.Eq.symm (@xarg1 cert27) cert318 cert317 (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert24 cert225 cert27 (@xarg1) (@xarg2) cert242 cert244 cert285 cert456 cert317
        (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert227 cert225 (@xarg1) (@xarg2) cert228
        cert241 cert285 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert270 cert16 cert226 cert275
        cert457) cert456 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert15
        cert23 cert275 (((@xarg4)).1).2 cert284) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert226
        cert16 cert224 (@xarg1) (@xarg2) cert229 cert240 cert275 cert457 cert275 cert455 (@Wires.run_id (@R)
        (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert275) (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert226 cert231 cert224 (@xarg1) (@xarg2) cert233 cert239 cert457 cert462 cert455
        (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert231 cert226 (@xarg1) (@xarg2) cert232 cert462
        cert457 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15 cert22 cert21
        (((@xarg4)).1).2 cert282 (((@xarg4)).2).2)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert231
        cert235 cert224 (@xarg1) (@xarg2) cert237 cert238 cert462 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
        (@xarg1) cert270 cert234 cert21 cert465 (((@xarg4)).2).2) cert455 (@Checks.ev_par (@R) (inferInstanceAs
        (@GateSystem (@R))) cert230 cert21 cert234 cert21 (@xarg1) (@xarg2) cert236 cert106 cert461 (((@xarg4)).2).2
        cert465 (((@xarg4)).2).2 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert15
        cert22 (((@xarg4)).1).2 cert282) cert415) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
        (@xarg2) cert22 cert15 cert21 cert282 (((@xarg4)).1).2 (((@xarg4)).2).2))))) (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert27 cert225 (@xarg1) (@xarg2) cert243 cert317 cert456 (@Wires.run_assoc
        (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert16 cert22 cert26 cert275 cert282 cert316)))))))));
      cert482);
      let cert486 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert22 cert26 cert157 cert162);
      let cert487 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert16 cert224 cert153 cert486);
      let cert488 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert15 cert23 cert155 cert159);
      let cert493 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert15 cert22 cert155 cert157);
      let cert494 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert230 cert21 cert493 cert158);
      let cert498 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert22 cert15 cert157 cert155);
      (@Checks.finished_state (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert27 cert32 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert84 cert144 cert148 cert160 cert163 (@Wiring.run (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert39 cert32 cert83 cert169) (@Wiring.run (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X) cert151 cert86 cert32 cert143 cert174) (@Checks.ev_compile (@R)
        (inferInstanceAs (@GateSystem (@R))) cert24 cert39 cert32 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert61 cert160 cert169 cert83 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
        (@R))) cert17 cert23 cert37 cert38 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert52 cert60 cert156 cert159 cert166 cert168 (@Checks.ev_compile (@R) (inferInstanceAs (@GateSystem (@R)))
        cert17 cert17 cert37 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert51
        cert156 cert165 cert42 (@_root_.Eq.refl (@X cert17) cert165)) (@Checks.ev_compile (@R) (inferInstanceAs
        (@GateSystem (@R))) cert23 cert23 cert38 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X))) cert59 cert159 cert167 cert53 (@_root_.Eq.refl (@X cert23) cert167)))) (@Checks.ev_compile (@R)
        (inferInstanceAs (@GateSystem (@R))) cert27 cert86 cert32 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert122 cert163 cert174 cert143 (@Checks.ev_compile (@R) (inferInstanceAs (@GateSystem
        (@R))) cert27 cert88 cert86 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
        cert121 cert163 cert173 cert114 (@Checks.ev_compile (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert88
        cert88 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert113 cert163 cert172
        cert120 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert26 cert87 cert26 (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert110 cert112 cert161 cert162 cert171
        cert162 (@_root_.Eq.refl (@X cert87) cert171) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert15
        cert21 cert15 cert21 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert111
        cert106 cert155 cert158 cert155 cert158 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert155) cert191)))))
        (@Checks.abraid (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert27 cert32 (inferInstanceAs (@Coherent (@R)
        (inferInstanceAs (@GateSystem (@R))))) cert84 cert144 cert148 (@_root_.Eq.symm cert203 cert204 cert146
        (@_root_.Eq.trans cert203 cert204 cert206 cert146 (@_root_.Eq.trans cert203 cert204 (@GateSystem.seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert24 cert32 cert32 cert146 cert207) cert206 (@seq_assoc (@R)
        (inferInstanceAs (@GateSystem (@R))) cert24 cert32 cert27 cert32 (inferInstanceAs (@Coherent (@R)
        (inferInstanceAs (@GateSystem (@R))))) cert146 cert147 cert144) (@Checks.seqcongr (@R) (inferInstanceAs
        (@GateSystem (@R))) cert24 cert32 cert32 cert146 cert146 cert207 cert145 (@_root_.Eq.refl cert203 cert146)
        (@inv_seq_self (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert32 (inferInstanceAs (@Coherent (@R)
        (inferInstanceAs (@GateSystem (@R))))) cert144))) (@seq_id (@R) (inferInstanceAs (@GateSystem (@R))) cert24
        cert32 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert146)))) (@Checks.ev_via (@R)
        (inferInstanceAs (@GateSystem (@R))) cert24 cert27 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert148 cert245 cert160 cert163 (@Coherent.ext (@R) (inferInstanceAs (@GateSystem
        (@R))) (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert24 cert27 cert148 cert245
        cert483) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert225 cert27 (@X) (inferInstanceAs
        (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert242 cert244 cert160 cert487 cert163 (@Checks.ev_seq
        (@R) (inferInstanceAs (@GateSystem (@R))) cert24 cert227 cert225 (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert228 cert241 cert160 (@Wiring.pack (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) cert151 cert16 cert226 cert153 cert488) cert487 (@Wires.run_assoc (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert16 cert15
        cert23 cert153 cert155 cert159) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert16 cert226 cert16
        cert224 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert229 cert240 cert153
        cert488 cert153 cert486 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires
        (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert16 cert153) (@Checks.ev_seq (@R) (inferInstanceAs
        (@GateSystem (@R))) cert226 cert231 cert224 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem
        (@R))) (@X))) cert233 cert239 cert488 cert494 cert486 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R)))
        cert231 cert226 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert232 cert494
        cert488 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
        (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert22 cert21 cert155 cert157 cert158)) (@Checks.ev_seq (@R)
        (inferInstanceAs (@GateSystem (@R))) cert231 cert235 cert224 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert237 cert238 cert494 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
        cert151 cert234 cert21 cert498 cert158) cert486 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert230
        cert21 cert234 cert21 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert236
        cert106 cert493 cert158 cert498 cert158 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
        (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert15 cert22 cert155 cert157) cert191)
        (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert22 cert15 cert21 cert157 cert155 cert158))))) (@Checks.ev_inv (@R)
        (inferInstanceAs (@GateSystem (@R))) cert27 cert225 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
        (@GateSystem (@R))) (@X))) cert243 cert163 cert487 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R)))
        (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert16 cert22 cert26 cert153
        cert157 cert162)))))))

theorem Extracts.series_tens {p : Particle X A} {q : Particle X B} {x : X (A ◇ B)}
    (h : (p.tens q).Extracts x) (n : ℕ) : ((p.series n).tens (q.series n)).Extracts x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih.step
    rw [series, series, Extracts, step_tens, hb, run_par, run_id]
    exact ⟨_,rfl⟩

omit [∀ A, Space (X A)] in
theorem Extracts.bound [Nice X] {p : Particle X A} {q : Particle X B}
    {x : X (A ◇ B)} (h : (p.tens q).Extracts x) (a : X A) (b : X B) :
    dist (a ⊠ b) x ≤ delta (atom a) p + delta (atom b) q := by
  obtain ⟨c,hc⟩ := h
  calc
    _ ≤ dist ((a ⊠ b) ⊠ p.bg ⊠ q.bg) (x ⊠ c) := by
      refine le_of_sq_le_sq ?_ dist_nonneg
      rw [sq_pack]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ = dist ((a ⊠ p.bg) ⊠ b ⊠ q.bg) (p.body ⊠ q.body) := by
      rw [← hc]
      dsimp +instances only [tens, weaveG, wakeG]
      exact (
          let cert9 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B));
          let cert17 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
          let cert20 := (@Particle.bath (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q));
          let cert21 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert20);
          let cert22 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert21);
          let cert23 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert17);
          let cert24 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert20);
          let cert25 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert24);
          let cert31 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))));
          let cert36 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 (@A) (@B) (@a) (@b));
          let cert38 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
          let cert39 := (@Particle.bg (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q));
          let cert40 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert17 cert20 cert38 cert39);
          let cert41 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert9 cert21 cert36 cert40);
          let cert44 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert23 (@B));
          let cert45 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert20);
          let cert48 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert23 (@B) cert20);
          let cert49 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert45 cert25 cert48);
          let cert50 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert17);
          let cert51 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert50 cert20);
          let cert53 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 (@B));
          let cert54 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert53);
          let cert55 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert17 (@B));
          let cert56 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert17);
          let cert57 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert56);
          let cert59 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
          let cert61 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) cert17 (@B));
          let cert62 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert53 (@A) cert56 cert59 cert61);
          let cert63 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) cert17);
          let cert64 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert50 cert57 cert63);
          let cert65 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert54 cert57 cert50 cert62 cert64);
          let cert66 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert54 cert50 cert55 cert65);
          let cert67 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert20);
          let cert68 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert20 cert50 cert20 cert66 cert67);
          let cert69 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert17 cert20);
          let cert70 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert45 cert51 cert22 cert68 cert69);
          let cert71 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert45 cert22 cert49 cert70);
          let cert73 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@A) (@p));
          let cert74 := (@Particle.body (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (@B) (@q));
          let cert75 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert23 cert24 cert73 cert74);
          let cert76 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert25 cert22 cert71 cert75);
          let cert77 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 (@A) cert17 (@a) cert38);
          let cert78 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 (@B) cert20 (@b) cert39);
          let cert79 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert23 cert24 cert77 cert78);
          let cert90 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert25);
          let cert91 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert25);
          let cert92 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert22);
          let cert94 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert25 cert25 cert75 cert79);
          let cert96 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert25 cert22 cert75 cert41);
          let cert97 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@B));
          let cert98 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) (@A) (@B) cert59 cert97);
          let cert99 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert17);
          let cert100 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert20 cert17 cert20 cert99
            cert67);
          let cert101 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert21 cert9 cert21 cert98 cert100);
          let cert102 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert22 cert101);
          let cert103 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert22 cert22 cert71 cert102);
          let cert104 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert25);
          let cert105 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert25 cert22 cert25 cert103
            cert104);
          let cert106 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert23);
          let cert107 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert24);
          let cert108 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert24 cert23 cert24 cert106
            cert107);
          let cert109 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert17 (@A) cert17 cert59 cert99);
          let cert110 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert20 (@B) cert20 cert97 cert67);
          let cert111 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert24 cert23 cert24 cert109
            cert110);
          let cert112 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert25 cert111);
          let cert113 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert25 cert25 cert108 cert112);
          let cert114 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert22);
          let cert115 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert22 cert25 cert22 cert113
            cert114);
          let cert116 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert24);
          let cert117 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert116);
          let cert118 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert21);
          let cert119 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert118);
          let cert120 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) cert21);
          let cert121 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert56 cert20);
          let cert122 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert17 cert20);
          let cert123 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert121 cert118 cert122);
          let cert124 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert53 cert20);
          let cert125 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert17);
          let cert126 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert56 cert20 cert53 cert20 cert125
            cert67);
          let cert127 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert17 (@B) cert20);
          let cert128 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert121 cert124 cert116 cert126 cert127);
          let cert129 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert118 cert121 cert116 cert123 cert128);
          let cert130 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert118 (@A) cert116 cert59 cert129);
          let cert131 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert119 cert117 cert120 cert130);
          let cert132 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert17 cert24);
          let cert133 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert117 cert132);
          let cert134 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert117 cert25 cert131 cert133);
          let cert135 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert124 cert116 cert127);
          let cert136 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert53 cert20 cert56 cert20 cert61
            cert67);
          let cert137 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert124 cert121 cert118 cert136 cert122);
          let cert138 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert116 cert124 cert118 cert135 cert137);
          let cert139 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert116 (@A) cert118 cert59 cert138);
          let cert140 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert117 cert119 cert132 cert139);
          let cert141 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert119 cert120);
          let cert142 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert119 cert22 cert140 cert141);
          let cert143 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert25 cert25 cert22 cert134
            cert142);
          let cert144 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert90 cert92 cert105 cert143);
          let cert145 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert92 cert115);
          let cert146 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert92 cert92 cert144 cert145);
          let cert150 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))) (@A) (@a));
          let cert151 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))) (@B) (@b));
          let cert153 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))) cert17 cert38);
          let cert154 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))) cert20 cert39);
          let cert175 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert17 cert24 cert38 cert78);
          let cert176 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 (@A) cert116 (@a) cert175);
          let cert177 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 (@B) cert21 (@b) cert40);
          let cert178 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 (@A) cert118 (@a) cert177);
          let cert180 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))) (@A) (@B) cert21 (@a) (@b) cert40);
          let cert181 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 (@B) cert17 (@b) cert38);
          let cert182 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert56 cert20 cert181 cert39);
          let cert184 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))) (@B) cert17 cert20 (@b) cert38 cert39);
          let cert186 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert17 (@B) cert38 (@b));
          let cert187 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert53 cert20 cert186 cert39);
          let cert191 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))) cert17 (@B) cert20 cert38 (@b) cert39);
          let cert196 := (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))) (@A) cert17 cert24 (@a) cert38 cert78);
          let cert207 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert119 cert22 (@X)
            (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert140 cert141 cert79 cert178 cert41
            (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert117 cert119 (@X) (inferInstanceAs (@Wires
            (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert132 cert139 cert79 cert176 cert178 cert196 (@Checks.ev_par
            (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert116 (@A) cert118 (@X) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))) cert59 cert138 (@a) cert175 (@a) cert177 cert150 (@Checks.ev_seq (@R)
            (inferInstanceAs (@GateSystem (@R))) cert116 cert124 cert118 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
            (@GateSystem (@R))) (@X))) cert135 cert137 cert175 cert187 cert177 (@Checks.ev_inv (@R) (inferInstanceAs
            (@GateSystem (@R))) cert124 cert116 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
            (@X))) cert127 cert187 cert175 cert191) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert124 cert121
            cert118 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert136 cert122 cert187
            cert182 cert177 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert53 cert20 cert56 cert20 (@X)
            (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert61 cert67 cert186 cert39 cert181
            cert39 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))) cert17 (@B) cert38 (@b)) cert154) cert184)))) (@Checks.ev_inv (@R)
            (inferInstanceAs (@GateSystem (@R))) cert22 cert119 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
            (@GateSystem (@R))) (@X))) cert120 cert41 cert178 cert180));
          let cert210 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert25 cert25 cert22 cert104
            cert142);
          let cert397 := (@fun (xarg1 : (∀ (xarg1 : (@R)), (Sort 1))) => let cert227 := (@_root_.Prod (@xarg1 (@A)) (@xarg1
            cert17));
          let cert230 := (@_root_.Prod (@xarg1 (@B)) (@xarg1 cert20));
          let cert231 := (@_root_.Prod cert227 cert230);
          let cert232 := (@_root_.Prod cert231 cert231);
          let cert396 := (@fun (xarg2 : (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1))) => let cert236 :=
            (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
          let cert263 := (@fun (xarg4 : cert231) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236
            cert23 cert24 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@A) cert17
            (((@xarg4)).1).1 (((@xarg4)).1).2) (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@B)
            cert20 (((@xarg4)).2).1 (((@xarg4)).2).2)));
          (@fun (xarg3 : (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2))) => let cert279 :=
            (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert24 (@xarg1) (@xarg2) (@xarg3) cert227
            cert230 (@fun (xarg4 : cert227) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@A)
            cert17 ((@xarg4)).1 ((@xarg4)).2)) (@fun (xarg4 : cert230) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem
            (@R))) (@xarg1) cert236 (@B) cert20 ((@xarg4)).1 ((@xarg4)).2)) (@Checks.richPair (@R) (inferInstanceAs
            (@GateSystem (@R))) (@A) cert17 (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A)) (@xarg1 cert17) (@fun (xarg4 : (@xarg1
            (@A))) => (@xarg4)) (@fun (xarg4 : (@xarg1 cert17)) => (@xarg4)) (@Checks.richLeaf (@R) (inferInstanceAs
            (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@A)) (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R)))
            (@xarg1) (@xarg2) (@xarg3) cert17)) (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert20
            (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@B)) (@xarg1 cert20) (@fun (xarg4 : (@xarg1 (@B))) => (@xarg4)) (@fun (xarg4
            : (@xarg1 cert20)) => (@xarg4)) (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
            (@xarg3) (@B)) (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) cert20)));
          (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert92 (@xarg1) (@xarg2) (@xarg3) cert232 (@fun
            (xarg4 : cert232) => let cert239 := ((((@xarg4)).1).1).1;
          let cert240 := ((((@xarg4)).1).1).2;
          let cert241 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@A) cert17 cert239
            cert240);
          let cert243 := ((((@xarg4)).1).2).1;
          let cert244 := ((((@xarg4)).1).2).2;
          let cert245 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@B) cert20 cert243
            cert244);
          let cert246 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert23 cert24 cert241
            cert245);
          let cert249 := ((((@xarg4)).2).1).1;
          let cert250 := ((((@xarg4)).2).1).2;
          let cert253 := ((((@xarg4)).2).2).1;
          let cert254 := ((((@xarg4)).2).2).2;
          let cert255 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@B) cert20 cert253
            cert254);
          let cert256 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert23 cert24 (@Wiring.pack
            (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@A) cert17 cert249 cert250) cert255);
          let cert257 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert25 cert25 cert246
            cert256);
          cert257) cert146 cert210 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert25 (@xarg1)
            (@xarg2) (@xarg3) cert231 cert231 cert263 cert263 cert279 cert279) (@fun (xarg4 : cert232) => let cert239 :=
            ((((@xarg4)).1).1).1;
          let cert240 := ((((@xarg4)).1).1).2;
          let cert241 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@A) cert17 cert239
            cert240);
          let cert243 := ((((@xarg4)).1).2).1;
          let cert244 := ((((@xarg4)).1).2).2;
          let cert245 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@B) cert20 cert243
            cert244);
          let cert246 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert23 cert24 cert241
            cert245);
          let cert249 := ((((@xarg4)).2).1).1;
          let cert250 := ((((@xarg4)).2).1).2;
          let cert253 := ((((@xarg4)).2).2).1;
          let cert254 := ((((@xarg4)).2).2).2;
          let cert255 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@B) cert20 cert253
            cert254);
          let cert256 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert23 cert24 (@Wiring.pack
            (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@A) cert17 cert249 cert250) cert255);
          let cert257 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert25 cert25 cert246
            cert256);
          let cert286 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert17 cert20 cert250
            cert254);
          let cert287 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert9 cert21 (@Wiring.pack
            (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@A) (@B) cert249 cert253) cert286);
          let cert288 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert25 cert22 cert246
            cert287);
          let cert289 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert91 cert92 cert210
            cert257);
          let cert291 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@A) (@B) cert239 cert243);
          let cert292 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert17 cert20 cert240
            cert244);
          let cert293 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert9 cert21 cert291
            cert292);
          let cert296 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert23 (@B) cert241
            cert243);
          let cert297 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert44 cert20 cert296
            cert244);
          let cert302 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert9 cert17 cert291
            cert240);
          let cert304 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert17 (@B) cert240
            cert243);
          let cert305 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@A) cert53 cert239
            cert304);
          let cert307 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@B) cert17 cert243
            cert240);
          let cert308 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@A) cert56 cert239
            cert307);
          let cert310 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert239);
          let cert318 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert20 cert244);
          let cert323 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) cert243);
          let cert325 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert17 cert240);
          let cert332 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert17 cert24 cert240
            cert245);
          let cert333 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@A) cert116 cert239
            cert332);
          let cert334 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@B) cert21 cert243
            cert292);
          let cert337 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert56 cert20 cert307
            cert244);
          let cert351 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@B) cert21 cert253
            cert286);
          let cert352 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@A) cert118 cert249
            cert351);
          let cert353 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert17 cert24 cert250
            cert255);
          let cert357 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert17 (@B) cert250
            cert253);
          let cert358 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert53 cert20 cert357
            cert254);
          let cert361 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@B) cert17 cert253
            cert250);
          let cert373 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert119 cert22 (@xarg1) (@xarg2)
            cert140 cert141 cert256 cert352 cert287 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert117
            cert119 (@xarg1) (@xarg2) cert132 cert139 cert256 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R)))
            (@xarg1) cert236 (@A) cert116 cert249 cert353) cert352 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem
            (@R))) (@xarg1) (@xarg2) (@A) cert17 cert24 cert249 cert250 cert255) (@Checks.ev_par (@R) (inferInstanceAs
            (@GateSystem (@R))) (@A) cert116 (@A) cert118 (@xarg1) (@xarg2) cert59 cert138 cert249 cert353 cert249 cert351
            (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert249) (@Checks.ev_seq (@R)
            (inferInstanceAs (@GateSystem (@R))) cert116 cert124 cert118 (@xarg1) (@xarg2) cert135 cert137 cert353 cert358
            cert351 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert124 cert116 (@xarg1) (@xarg2) cert127
            cert358 cert353 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert17 (@B) cert20
            cert250 cert253 cert254)) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert124 cert121 cert118
            (@xarg1) (@xarg2) cert136 cert122 cert358 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
            cert236 cert56 cert20 cert361 cert254) cert351 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert53
            cert20 cert56 cert20 (@xarg1) (@xarg2) cert61 cert67 cert357 cert254 cert361 cert254 (@Wires.run_swap (@R)
            (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert17 (@B) cert250 cert253) (@Wires.run_id (@R)
            (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert20 cert254)) (@Wires.run_assoc (@R) (inferInstanceAs
            (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) cert17 cert20 cert253 cert250 cert254))))) (@Checks.ev_inv (@R)
            (inferInstanceAs (@GateSystem (@R))) cert22 cert119 (@xarg1) (@xarg2) cert120 cert287 cert352 (@Wires.run_assoc
            (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (@B) cert21 cert249 cert253 cert286)));
          (@_root_.Eq.trans (@xarg1 cert92) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert91
            cert92 cert146 cert257) cert288 cert289 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert92
            cert92 (@xarg1) (@xarg2) cert144 cert145 cert257 cert288 cert288 (@Checks.ev_seq (@R) (inferInstanceAs
            (@GateSystem (@R))) cert91 cert90 cert92 (@xarg1) (@xarg2) cert105 cert143 cert257 (@Wiring.pack (@R)
            (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert22 cert25 cert293 cert256) cert288 (@Checks.ev_par (@R)
            (inferInstanceAs (@GateSystem (@R))) cert25 cert25 cert22 cert25 (@xarg1) (@xarg2) cert103 cert104 cert246
            cert256 cert293 cert256 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert22 cert22 (@xarg1)
            (@xarg2) cert71 cert102 cert246 cert293 cert293 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert25
            cert45 cert22 (@xarg1) (@xarg2) cert49 cert70 cert246 cert297 cert293 (@Checks.ev_inv (@R) (inferInstanceAs
            (@GateSystem (@R))) cert45 cert25 (@xarg1) (@xarg2) cert48 cert297 cert246 (@Wires.run_assoc (@R)
            (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert23 (@B) cert20 cert241 cert243 cert244))
            (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert45 cert51 cert22 (@xarg1) (@xarg2) cert68 cert69
            cert297 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert50 cert20 cert302 cert244)
            cert293 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert44 cert20 cert50 cert20 (@xarg1) (@xarg2)
            cert66 cert67 cert296 cert244 cert302 cert244 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert44
            cert54 cert50 (@xarg1) (@xarg2) cert55 cert65 cert296 cert305 cert302 (@Wires.run_assoc (@R) (inferInstanceAs
            (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert17 (@B) cert239 cert240 cert243) (@Checks.ev_seq (@R)
            (inferInstanceAs (@GateSystem (@R))) cert54 cert57 cert50 (@xarg1) (@xarg2) cert62 cert64 cert305 cert308 cert302
            (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert53 (@A) cert56 (@xarg1) (@xarg2) cert59 cert61
            cert239 cert304 cert239 cert307 cert310 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
            (@xarg2) cert17 (@B) cert240 cert243)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert50 cert57
            (@xarg1) (@xarg2) cert63 cert302 cert308 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
            (@xarg2) (@A) (@B) cert17 cert239 cert243 cert240)))) cert318) (@Wires.run_assoc (@R) (inferInstanceAs
            (@GateSystem (@R))) (@xarg1) (@xarg2) cert9 cert17 cert20 cert291 cert240 cert244))) (@Checks.ev_inv (@R)
            (inferInstanceAs (@GateSystem (@R))) cert22 cert22 (@xarg1) (@xarg2) cert101 cert293 cert293 (@Checks.ev_par (@R)
            (inferInstanceAs (@GateSystem (@R))) cert9 cert21 cert9 cert21 (@xarg1) (@xarg2) cert98 cert100 cert291 cert292
            cert291 cert292 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) (@A) (@B) (@xarg1) (@xarg2)
            cert59 cert97 cert239 cert243 cert239 cert243 cert310 cert323) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
            (@R))) cert17 cert20 cert17 cert20 (@xarg1) (@xarg2) cert99 cert67 cert240 cert244 cert240 cert244 cert325
            cert318)))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert25 cert256))
            (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert25 cert25 cert22 (@xarg1) (@xarg2) cert134
            cert142 cert293 cert256 cert246 cert287 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert117
            cert25 (@xarg1) (@xarg2) cert131 cert133 cert293 cert333 cert246 (@Checks.ev_seq (@R) (inferInstanceAs
            (@GateSystem (@R))) cert22 cert119 cert117 (@xarg1) (@xarg2) cert120 cert130 cert293 (@Wiring.pack (@R)
            (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 (@A) cert118 cert239 cert334) cert333 (@Wires.run_assoc
            (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (@B) cert21 cert239 cert243 cert292)
            (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert118 (@A) cert116 (@xarg1) (@xarg2) cert59
            cert129 cert239 cert334 cert239 cert332 cert310 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert118
            cert121 cert116 (@xarg1) (@xarg2) cert123 cert128 cert334 cert337 cert332 (@Checks.ev_inv (@R) (inferInstanceAs
            (@GateSystem (@R))) cert121 cert118 (@xarg1) (@xarg2) cert122 cert337 cert334 (@Wires.run_assoc (@R)
            (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) cert17 cert20 cert243 cert240 cert244))
            (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert121 cert124 cert116 (@xarg1) (@xarg2) cert126
            cert127 cert337 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert236 cert53 cert20 cert304
            cert244) cert332 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert56 cert20 cert53 cert20 (@xarg1)
            (@xarg2) cert125 cert67 cert307 cert244 cert304 cert244 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem
            (@R))) (@xarg1) (@xarg2) (@B) cert17 cert243 cert240) cert318) (@Wires.run_assoc (@R) (inferInstanceAs
            (@GateSystem (@R))) (@xarg1) (@xarg2) cert17 (@B) cert20 cert240 cert243 cert244))))) (@Checks.ev_inv (@R)
            (inferInstanceAs (@GateSystem (@R))) cert25 cert117 (@xarg1) (@xarg2) cert132 cert246 cert333 (@Wires.run_assoc
            (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) cert17 cert24 cert239 cert240 cert245)))
            cert373)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert92 (@xarg1) (@xarg2) cert115
            cert288 cert288 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert22 cert25 cert22 (@xarg1)
            (@xarg2) cert113 cert114 cert246 cert287 cert246 cert287 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
            (@R))) cert25 cert25 cert25 (@xarg1) (@xarg2) cert108 cert112 cert246 cert246 cert246 (@Checks.ev_par (@R)
            (inferInstanceAs (@GateSystem (@R))) cert23 cert24 cert23 cert24 (@xarg1) (@xarg2) cert106 cert107 cert241
            cert245 cert241 cert245 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert23
            cert241) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert24 cert245))
            (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert25 cert25 (@xarg1) (@xarg2) cert111 cert246 cert246
            (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert24 cert23 cert24 (@xarg1) (@xarg2) cert109
            cert110 cert241 cert245 cert241 cert245 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert17
            (@A) cert17 (@xarg1) (@xarg2) cert59 cert99 cert239 cert240 cert239 cert240 cert310 cert325) (@Checks.ev_par (@R)
            (inferInstanceAs (@GateSystem (@R))) (@B) cert20 (@B) cert20 (@xarg1) (@xarg2) cert97 cert67 cert243 cert244
            cert243 cert244 cert323 cert318)))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2)
            cert22 cert287)))) (@_root_.Eq.symm (@xarg1 cert92) cert289 cert288 (@Checks.ev_par (@R) (inferInstanceAs
            (@GateSystem (@R))) cert25 cert25 cert25 cert22 (@xarg1) (@xarg2) cert104 cert142 cert246 cert256 cert246 cert287
            (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert25 cert246) cert373)))))));
          cert396);
          let cert402 := (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert92);
          let cert403 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert92 cert92 cert146 cert115);
          let cert404 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert92);
          let cert405 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert92 cert92 cert144 cert404);
          let cert406 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert92 cert92 cert145 cert115);
          (@IsoPair.dist_eq (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert25 (@X) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))) cert41 cert76 cert79 cert75 (inferInstanceAs (∀ (xarg1 : (@R)),
            (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@IsometricGates (@R) (inferInstanceAs (@GateSystem (@R)))
            (@X) (inferInstanceAs (∀ (xarg1 : (@R)), (@_root_.MetricSpace (@X (@xarg1))))) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))))) (@IsoPair.out (@R) (inferInstanceAs (@GateSystem (@R))) cert22
            cert25 cert90 cert91 cert92 cert92 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
            cert41 cert76 cert79 cert75 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert22 cert25
            cert41 cert79) cert94 (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert31 cert25 cert22 cert79
            cert41) cert96 cert105 cert115 cert143 cert146 (@IsoPair.start (@R) (inferInstanceAs (@GateSystem (@R))) cert22
            cert25 cert22 cert25 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert41 cert75
            cert41 cert76 cert79 cert101 cert71 cert105 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert9
            cert21 cert9 cert21 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert98 cert100
            cert36 cert40 cert36 cert40 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) (@A) (@B) (@X)
            (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert59 cert97 (@a) (@b) (@a) (@b)
            cert150 cert151) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert17 cert20 cert17 cert20 (@X)
            (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert99 cert67 cert38 cert39 cert38
            cert39 cert153 cert154)) (@_root_.Eq.refl (@X cert22) cert76) (@_root_.Eq.refl (@GateSystem.Gate (@R)
            (inferInstanceAs (@GateSystem (@R))) cert91 cert90) cert105)) (@IsoPair.start (@R) (inferInstanceAs (@GateSystem
            (@R))) cert25 cert25 cert25 cert22 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
            cert79 cert75 cert79 cert75 cert41 cert111 cert108 cert115 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
            (@R))) cert23 cert24 cert23 cert24 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
            cert109 cert110 cert77 cert78 cert77 cert78 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert17
            (@A) cert17 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert59 cert99 (@a)
            cert38 (@a) cert38 cert150 cert153) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@B) cert20 (@B)
            cert20 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert97 cert67 (@b) cert39
            (@b) cert39 cert151 cert154)) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert23 cert24 cert23
            cert24 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert106 cert107 cert73
            cert74 cert73 cert74 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))) cert23 cert73) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem
            (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert24 cert74))
            (@_root_.Eq.refl (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert92) cert115))
            (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert25 cert25 cert22 (@X) (inferInstanceAs
            (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert134 cert142 cert41 cert79 cert79 cert41
            (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert22 cert117 cert25 (@X) (inferInstanceAs (@Wires
            (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert131 cert133 cert41 cert176 cert79 (@Checks.ev_seq (@R)
            (inferInstanceAs (@GateSystem (@R))) cert22 cert119 cert117 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs
            (@GateSystem (@R))) (@X))) cert120 cert130 cert41 cert178 cert176 cert180 (@Checks.ev_par (@R) (inferInstanceAs
            (@GateSystem (@R))) (@A) cert118 (@A) cert116 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem
            (@R))) (@X))) cert59 cert129 (@a) cert177 (@a) cert175 cert150 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
            (@R))) cert118 cert121 cert116 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
            cert123 cert128 cert177 cert182 cert175 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert121 cert118
            (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert122 cert182 cert177 cert184)
            (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert121 cert124 cert116 (@X) (inferInstanceAs (@Wires
            (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert126 cert127 cert182 cert187 cert175 (@Checks.ev_par (@R)
            (inferInstanceAs (@GateSystem (@R))) cert56 cert20 cert53 cert20 (@X) (inferInstanceAs (@Wires (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X))) cert125 cert67 cert181 cert39 cert186 cert39 (@Wires.run_swap (@R)
            (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
            (@X))) (@B) cert17 (@b) cert38) cert154) cert191)))) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R)))
            cert25 cert117 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert132 cert79
            cert176 cert196)) cert207) (@Checks.ev_via (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert92 (@X)
            (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert146 cert210 cert94 cert96
            (@Coherent.ext (@R) (inferInstanceAs (@GateSystem (@R))) (inferInstanceAs (@Coherent (@R) (inferInstanceAs
            (@GateSystem (@R))))) cert91 cert92 cert146 cert210 cert397) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem
            (@R))) cert25 cert25 cert25 cert22 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X)))
            cert104 cert142 cert75 cert79 cert75 cert41 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X)
            (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert25 cert75) cert207))
            (@_root_.Eq.symm cert402 cert403 cert144 (@_root_.Eq.trans cert402 cert403 cert405 cert144 (@_root_.Eq.trans
            cert402 cert403 (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert92 cert92 cert144 cert406)
            cert405 (@seq_assoc (@R) (inferInstanceAs (@GateSystem (@R))) cert91 cert92 cert92 cert92 (inferInstanceAs
            (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert144 cert145 cert115) (@Checks.seqcongr (@R)
            (inferInstanceAs (@GateSystem (@R))) cert91 cert92 cert92 cert144 cert144 cert406 cert404 (@_root_.Eq.refl
            cert402 cert144) (@inv_seq_self (@R) (inferInstanceAs (@GateSystem (@R))) cert92 cert92 (inferInstanceAs
            (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert115))) (@seq_id (@R) (inferInstanceAs (@GateSystem
            (@R))) cert91 cert92 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert144))))))
    _ ≤ _ := by rw [delta_atom, delta_atom]; exact dist_pack_le ..

end Particle

variable [Nice X] [Saturated X] [CompleteSpace (X A)] [CompleteSpace (X B)]

theorem Saturated.split_of_extracts (p : Particle X A) (q : Particle X B)
    (x : X (A ◇ B)) (h : (p.tens q).Extracts x) :
    ∃ a b, x = a ⊠ b := by
  obtain ⟨a,ha⟩ := p.exists_resolves
  obtain ⟨b,hb⟩ := q.exists_resolves
  have hm := ge_of_tendsto' (ha.tendsto.add hb.tendsto)
    (fun n => (h.series_tens n).bound a b)
  rw [add_zero, dist_le_zero] at hm
  exact ⟨a,b,hm.symm⟩

/-- Two-copy criterion for exact splitting. -/
theorem Saturated.split_of_cross (x : X (A ◇ B)) [Nonempty (X A)] [Nonempty (X B)]
    (h : run crossG (x ⊠ x) = x ⊠ x) :
    ∃ a b, x = a ⊠ b := by
  refine split_of_extracts ⟨B, Classical.ofNonempty, x⟩
    ⟨A, Classical.ofNonempty, run swapG x⟩ x ⟨run swapG x, ?_⟩
  change run weaveG (x ⊠ run swapG x) = x ⊠ run swapG x
  calc
    _ = run (idG ⨷ swapG) (run crossG (x ⊠ x)) := by unfold crossG weaveG wakeG; exact (
        let cert9 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B));
        let cert10 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert9);
        let cert11 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) (@A));
        let cert12 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert11);
        let cert22 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert9);
        let cert24 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B));
        let cert25 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert9 cert9 cert11 cert22 cert24);
        let cert26 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert9 (@B));
        let cert27 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) cert26 (@A));
        let cert30 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) cert9 (@B) (@A));
        let cert31 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert12 cert30);
        let cert32 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@B) (@B));
        let cert33 := (@GateSystem.pair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert32);
        let cert34 := (@GateSystem.assocG (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) (@B));
        let cert35 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) (@A));
        let cert36 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) (@B));
        let cert37 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) (@A) cert32 (@A) cert32 cert35 cert36);
        let cert38 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert26 cert33 cert34);
        let cert39 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert33 cert26 cert37 cert38);
        let cert40 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert26 cert33 cert26 cert34 cert39);
        let cert41 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert26 (@A) cert26 (@A) cert40 cert35);
        let cert42 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert27 cert12 cert41 cert30);
        let cert43 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert12 cert27 cert12 cert31 cert42);
        let cert44 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert12 cert12 cert25 cert43);
        let cert45 := (@GateSystem.swapG (@R) (inferInstanceAs (@GateSystem (@R))) (@B) (@A));
        let cert46 := (@GateSystem.par (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert11 cert9 cert9 cert22 cert45);
        let cert47 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert12 cert12 cert10 cert43 cert46);
        let cert48 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert12 cert10 cert25 cert47);
        let cert49 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert10 cert12 cert48 cert25);
        let cert50 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert12);
        let cert51 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert12 cert12 cert44 cert50);
        let cert52 := (@GateSystem.invG (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert12 cert49);
        let cert53 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert12 cert10 cert51 cert52);
        let cert56 := (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))));
        let cert59 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert56 cert9 cert9 (@x) (@x));
        let cert61 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert56 cert9 cert11 cert24 (@x));
        let cert62 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert56 cert9 cert11 (@x) cert61);
        let cert64 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@X) cert56 cert10 cert10 cert48 cert59);
        let cert84 := (@GateSystem.Gate (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert12);
        let cert85 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert10 cert12 cert53 cert49);
        let cert87 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert12 cert12 cert51 cert50);
        let cert88 := (@GateSystem.seq (@R) (inferInstanceAs (@GateSystem (@R))) cert12 cert10 cert12 cert52 cert49);
        let cert105 := (@GateSystem.idG (@R) (inferInstanceAs (@GateSystem (@R))) cert10);
        let cert209 := (@fun (xarg1 : (∀ (xarg1 : (@R)), (Sort 1))) => let cert120 := (@_root_.Prod (@xarg1 (@A)) (@xarg1
          (@B)));
        let cert121 := (@_root_.Prod cert120 cert120);
        let cert208 := (@fun (xarg2 : (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1))) => let cert125 :=
          (@Wires.toWiring (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2));
        let cert138 := (@fun (xarg4 : cert120) => (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125
          (@A) (@B) ((@xarg4)).1 ((@xarg4)).2));
        (@fun (xarg3 : (@Token (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2))) => let cert144 :=
          (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) (@A) (@B) (@xarg1) (@xarg2) (@xarg3) (@xarg1 (@A))
          (@xarg1 (@B)) (@fun (xarg4 : (@xarg1 (@A))) => (@xarg4)) (@fun (xarg4 : (@xarg1 (@B))) => (@xarg4))
          (@Checks.richLeaf (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@A)) (@Checks.richLeaf
          (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@xarg3) (@B)));
        (@Checks.richRun (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert10 (@xarg1) (@xarg2) (@xarg3) cert121 (@fun
          (xarg4 : cert121) => let cert129 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 (@A)
          (@B) (((@xarg4)).1).1 (((@xarg4)).1).2);
        let cert133 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 (@A) (@B) (((@xarg4)).2).1
          (((@xarg4)).2).2);
        let cert134 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 cert9 cert9 cert129
          cert133);
        cert134) cert53 cert105 (@Checks.richPair (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert9 (@xarg1) (@xarg2)
          (@xarg3) cert120 cert120 cert138 cert138 cert144 cert144) (@fun (xarg4 : cert121) => let cert129 := (@Wiring.pack
          (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 (@A) (@B) (((@xarg4)).1).1 (((@xarg4)).1).2);
        let cert133 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 (@A) (@B) (((@xarg4)).2).1
          (((@xarg4)).2).2);
        let cert134 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 cert9 cert9 cert129
          cert133);
        let cert149 := (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 cert10 cert10 cert105
          cert134);
        let cert151 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 (@A) (@B) (((@xarg4)).1).1
          (((@xarg4)).2).2);
        let cert152 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 (@B) (@A) (((@xarg4)).1).2
          (((@xarg4)).2).1);
        let cert153 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 cert9 cert11 cert151
          cert152);
        let cert154 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 (@B) (@A) (((@xarg4)).2).2
          (((@xarg4)).2).1);
        let cert155 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 cert9 cert11 cert129
          cert154);
        let cert161 := (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert9 cert9 cert11 (@xarg1) (@xarg2)
          cert22 cert24 cert129 cert133 cert129 cert154 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
          (@xarg2) cert9 cert129) (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (@B)
          (((@xarg4)).2).1 (((@xarg4)).2).2));
        let cert162 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 cert9 (@B) cert129
          (((@xarg4)).2).2);
        let cert163 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 cert26 (@A) cert162
          (((@xarg4)).2).1);
        let cert168 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 cert9 (@B) cert151
          (((@xarg4)).1).2);
        let cert170 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 (@B) (@B) (((@xarg4)).1).2
          (((@xarg4)).2).2);
        let cert171 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 (@A) cert32
          (((@xarg4)).1).1 cert170);
        let cert173 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 (@B) (@B) (((@xarg4)).2).2
          (((@xarg4)).1).2);
        let cert174 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 (@A) cert32
          (((@xarg4)).1).1 cert173);
        let cert186 := (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert12 cert27 cert12 (@xarg1) (@xarg2)
          cert31 cert42 cert155 cert163 cert153 (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert27 cert12
          (@xarg1) (@xarg2) cert30 cert163 cert155 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1)
          (@xarg2) cert9 (@B) (@A) cert129 (((@xarg4)).2).2 (((@xarg4)).2).1)) (@Checks.ev_seq (@R) (inferInstanceAs
          (@GateSystem (@R))) cert27 cert27 cert12 (@xarg1) (@xarg2) cert41 cert30 cert163 (@Wiring.pack (@R)
          (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 cert26 (@A) cert168 (((@xarg4)).2).1) cert153
          (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert26 (@A) cert26 (@A) (@xarg1) (@xarg2) cert40 cert35
          cert162 (((@xarg4)).2).1 cert168 (((@xarg4)).2).1 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
          cert26 cert33 cert26 (@xarg1) (@xarg2) cert34 cert39 cert162 cert171 cert168 (@Wires.run_assoc (@R)
          (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (@B) (@B) (((@xarg4)).1).1 (((@xarg4)).1).2
          (((@xarg4)).2).2) (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert33 cert33 cert26 (@xarg1)
          (@xarg2) cert37 cert38 cert171 cert174 cert168 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) (@A)
          cert32 (@A) cert32 (@xarg1) (@xarg2) cert35 cert36 (((@xarg4)).1).1 cert170 (((@xarg4)).1).1 cert173
          (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (((@xarg4)).1).1)
          (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) (@B) (((@xarg4)).1).2
          (((@xarg4)).2).2)) (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert26 cert33 (@xarg1) (@xarg2)
          cert34 cert168 cert174 (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (@B)
          (@B) (((@xarg4)).1).1 (((@xarg4)).2).2 (((@xarg4)).1).2)))) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem
          (@R))) (@xarg1) (@xarg2) (@A) (((@xarg4)).2).1)) (@Wires.run_assoc (@R) (inferInstanceAs (@GateSystem (@R)))
          (@xarg1) (@xarg2) cert9 (@B) (@A) cert151 (((@xarg4)).1).2 (((@xarg4)).2).1)));
        let cert190 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 (@A) (@B) (((@xarg4)).2).1
          (((@xarg4)).1).2);
        let cert191 := (@Wiring.pack (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 cert9 cert9 cert151
          cert190);
        let cert192 := (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert9 cert151);
        (@_root_.Eq.trans (@xarg1 cert10) (@Wiring.run (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) cert125 cert10
          cert10 cert53 cert134) cert134 cert149 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert12
          cert10 (@xarg1) (@xarg2) cert51 cert52 cert134 cert153 cert134 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem
          (@R))) cert10 cert12 cert12 (@xarg1) (@xarg2) cert44 cert50 cert134 cert153 cert153 (@Checks.ev_seq (@R)
          (inferInstanceAs (@GateSystem (@R))) cert10 cert12 cert12 (@xarg1) (@xarg2) cert25 cert43 cert134 cert155 cert153
          cert161 cert186) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) cert12 cert153))
          (@Checks.ev_inv (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert12 (@xarg1) (@xarg2) cert49 cert134 cert153
          (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert10 cert12 (@xarg1) (@xarg2) cert48 cert25
          cert134 cert191 cert153 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert12 cert10 (@xarg1)
          (@xarg2) cert25 cert47 cert134 cert155 cert191 cert161 (@Checks.ev_seq (@R) (inferInstanceAs (@GateSystem (@R)))
          cert12 cert12 cert10 (@xarg1) (@xarg2) cert43 cert46 cert155 cert153 cert191 cert186 (@Checks.ev_par (@R)
          (inferInstanceAs (@GateSystem (@R))) cert9 cert11 cert9 cert9 (@xarg1) (@xarg2) cert22 cert45 cert151 cert152
          cert151 cert190 cert192 (@Wires.run_swap (@R) (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@B) (@A)
          (((@xarg4)).1).2 (((@xarg4)).2).1)))) (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert9 cert9
          cert11 (@xarg1) (@xarg2) cert22 cert24 cert151 cert190 cert151 cert152 cert192 (@Wires.run_swap (@R)
          (inferInstanceAs (@GateSystem (@R))) (@xarg1) (@xarg2) (@A) (@B) (((@xarg4)).2).1 (((@xarg4)).1).2)))))
          (@_root_.Eq.symm (@xarg1 cert10) cert149 cert134 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R)))
          (@xarg1) (@xarg2) cert10 cert134)))))));
        cert208);
        (@Checks.finished_state (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert10 cert12 (@X) (inferInstanceAs
          (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert44 cert49 cert53 cert59 cert59 (@Wiring.run (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X) cert56 cert12 cert12 cert43 cert62) (@Wiring.run (@R) (inferInstanceAs
          (@GateSystem (@R))) (@X) cert56 cert10 cert12 cert25 cert64) (@Checks.ev_compile (@R) (inferInstanceAs
          (@GateSystem (@R))) cert10 cert12 cert12 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R)))
          (@X))) cert25 cert59 cert62 cert43 (@Checks.ev_par (@R) (inferInstanceAs (@GateSystem (@R))) cert9 cert9 cert9
          cert11 (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert22 cert24 (@x) (@x)
          (@x) cert61 (@Wires.run_id (@R) (inferInstanceAs (@GateSystem (@R))) (@X) (inferInstanceAs (@Wires (@R)
          (inferInstanceAs (@GateSystem (@R))) (@X))) cert9 (@x)) (@_root_.Eq.refl (@X cert11) cert61)))
          (@Checks.ev_compile (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert10 cert12 (@X) (inferInstanceAs (@Wires
          (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert48 cert59 cert64 cert25 (@_root_.Eq.refl (@X cert10)
          cert64)) (@Checks.abraid (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert10 cert12 (inferInstanceAs
          (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert44 cert49 cert53 (@_root_.Eq.symm cert84 cert85 cert51
          (@_root_.Eq.trans cert84 cert85 cert87 cert51 (@_root_.Eq.trans cert84 cert85 (@GateSystem.seq (@R)
          (inferInstanceAs (@GateSystem (@R))) cert10 cert12 cert12 cert51 cert88) cert87 (@seq_assoc (@R) (inferInstanceAs
          (@GateSystem (@R))) cert10 cert12 cert10 cert12 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem
          (@R))))) cert51 cert52 cert49) (@Checks.seqcongr (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert12 cert12
          cert51 cert51 cert88 cert50 (@_root_.Eq.refl cert84 cert51) (@inv_seq_self (@R) (inferInstanceAs (@GateSystem
          (@R))) cert10 cert12 (inferInstanceAs (@Coherent (@R) (inferInstanceAs (@GateSystem (@R))))) cert49))) (@seq_id
          (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert12 (inferInstanceAs (@Coherent (@R) (inferInstanceAs
          (@GateSystem (@R))))) cert51)))) (@Checks.ev_via (@R) (inferInstanceAs (@GateSystem (@R))) cert10 cert10 (@X)
          (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert53 cert105 cert59 cert59
          (@Coherent.ext (@R) (inferInstanceAs (@GateSystem (@R))) (inferInstanceAs (@Coherent (@R) (inferInstanceAs
          (@GateSystem (@R))))) cert10 cert10 cert53 cert105 cert209) (@Wires.run_id (@R) (inferInstanceAs (@GateSystem
          (@R))) (@X) (inferInstanceAs (@Wires (@R) (inferInstanceAs (@GateSystem (@R))) (@X))) cert10 cert59))))
    _ = _ := by rw [h, run_par, run_id]

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
