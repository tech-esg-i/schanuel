module

-- MathDB adaptation. The mathematical lemmas are retained without the upstream proof automation.

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Trace
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric

/-!
# Isomorphism of pairs

The ordered pair (x,y) determines an arrow-like invariant under
simultaneous addition of a spectator and application of a gate.
We can compare pairs modulo these transformations (`IsoPair`);
distance is invariant under the `IsometricGates` laws.

The offline `dist_circuit` tactic proves isomorphism of pairs or equality
of distances using circuit coherence (as in `circuit`). Roughly:

* For two state expressions x,y on the same register, draw the circuit
  of y forwards and the circuit of x backwards, connecting the common
  register. This is a circuit from the pure inputs of y to those of x.
  Reduce it (cancel inverse gates, commuting disjoint gates as needed).
* For x',y' do likewise. Test that the two circuits, as graphs with
  labeled vertices & ports (including input state expressions, outputs),
  are isomorphic. (We add spectators to account for mismatched
  irrelevant parts.) Then certify: there is a permutation/reassociation
  connecting the two circuits, with the outputs identified.
* This means we have related the following two pairs by a common gate:
  (a) running x in reverse on both x (which returns x's inputs) and y;
  (b) running x' in reverse on x' and y'.

The tactic is not complete (e.g. complications around 0-wire registers).

-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

universe u v
section
variable {R : Type u} [GateSystem R] {A B C D E F : R}
variable {X : R → Type v} [Wires X]

/-- Stable isomorphism of ordered pairs of states. -/
inductive IsoPair : {A B : R} → X A → X A → X B → X B → Prop
  | gate {A B : R} (g : A ⇝ B) (x y : X A) : IsoPair x y (run g x) (run g y)
  | stabilize {A B : R} (x y : X A) (z : X B) : IsoPair x y (x ⊠ z) (y ⊠ z)
  | symm {A B : R} {x y : X A} {x' y' : X B} :
      IsoPair x y x' y' → IsoPair x' y' x y
  | trans {A B C : R} {x y : X A} {x' y' : X B} {x'' y'' : X C} :
      IsoPair x y x' y' → IsoPair x' y' x'' y'' → IsoPair x y x'' y''

namespace IsoPair

variable {x y : X A} {s t : X B}

theorem refl (x y : X A) : IsoPair x y x y := by
  simpa only [run_id] using gate idG x y

theorem dist_eq [∀ A, MetricSpace (X A)] [IsometricGates X] (h : IsoPair x y s t) :
    dist x y = dist s t := by
  induction h with
  | gate => rw [dist_run]
  | stabilize => rw [dist_pack_right]
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem dist_rev [∀ A, MetricSpace (X A)] [IsometricGates X] (h : IsoPair x y t s) :
    dist x y = dist s t :=
  h.dist_eq.trans (dist_comm _ _)

theorem eq_if (h : IsoPair x y s t) [∀ A, MetricSpace (X A)] [IsometricGates X] :
    (x = y) ↔ s = t := by
  rw [← dist_eq_zero, h.dist_eq, dist_eq_zero]

theorem start (x : X A) (y : X B) (u v : X C) (z : X D)
    (g : A ⇝ C) (h : B ⇝ C) (k : B ◇ D ⇝ A ◇ D)
    (pu : run g x = u) (pv : run h y = v)
    (e : (h ⨟ invG g) ⨷ idG = k) :
    IsoPair u v (x ⊠ z) (run k (y ⊠ z)) := by
  rw [← e, run_par, run_seq, run_id, pv]
  refine (gate (invG g) u v).trans ?_
  rw [← pu, run_inv]
  exact stabilize ..

theorem out
    (u v : X A) (u' v' : X B)
    (x : X C) (y : X D) (x' : X E) (y' : X F)
    (g : D ⇝ C) (h : F ⇝ E)
    (p : C ⇝ E) (q : D ⇝ F)
    (l : IsoPair u v x (run g y))
    (r : IsoPair u' v' x' (run h y'))
    (ip : run p x = x') (iq : run q y = y')
    (eq : g ⨟ p = q ⨟ h) :
    IsoPair u v u' v' := by
  refine l.trans ((gate p ..).trans ?_)
  rw [ip, ← run_seq, eq, run_seq, iq]
  exact r.symm

end IsoPair
end

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
