module

-- MathDB adaptation. The mathematical lemmas are retained without the upstream proof automation.
public import Mathlib.Order.Filter.Basic

/-! Filter lemmas for explicit generic point proofs. -/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

public section

open Filter

universe u

namespace Internal

@[expose] section

/-- Data in a single slot, or the combined data of a tree of slots. -/
structure Event {α : Type u} (l : Filter α) where
  predicate : α → Prop
  proof : l.Eventually predicate

variable {α : Type u} {l : Filter α}

abbrev Event.merge (left right : Event l) : Event l where
  predicate i := left.predicate i ∧ right.predicate i
  proof := left.proof.and right.proof

abbrev Event.empty : Event l where
  predicate _ := True
  proof := Eventually.of_forall (fun _ => True.intro)

/-- This one-field wrapper is the marker in the tactic's local context. -/
structure At (events : Event l) (i : α) : Prop where
  holds : events.predicate i

/-- The entry point rule. -/
theorem enter {p : α → Prop} (events : Event l)
    (proof : ∀ i, At events i → p i) : l.Eventually p :=
  events.proof.mono fun i hi => proof i ⟨hi⟩

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal

end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
