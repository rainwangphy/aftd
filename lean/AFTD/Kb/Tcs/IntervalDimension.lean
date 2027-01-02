import AFTD.Prelude
import AFTD.Kb.Tcs.IsIntervalRealizer

/-!
# interval_dimension

Topic: combinatorics   Node: 5bc6766cf253

Provenance: formalization of a published result. Source: scout/2612-49318-poset-dimension-characterizes-bounded-expansion.md:413

The interval dimension of a relation r on α is the infimum in ℕ of the set of natural numbers d such that there exists a family of d interval orders whose intersection is r.
-/

/-- The interval dimension of a relation is the minimum size of an interval realizer. -/
noncomputable def interval_dimension {α : Type*} (r : α → α → Prop) : ℕ :=
  sInf {d : ℕ | ∃ R : Fin d → PartialOrder α, is_interval_realizer r R}
