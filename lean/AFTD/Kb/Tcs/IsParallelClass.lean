import AFTD.Prelude

/-!
# is_parallel_class

Topic: combinatorics   Node: a41e786e47a9

Provenance: formalization of a published result. Source: scout/2612-40199-a-lower-bound-for-the-existence-of-oa-3-5-v.md:153-154

A parallel class in a transversal design on Fin k × α is a set of blocks P ⊆ (Fin k → α) partitioning the point set: for each group i and each point x in that group, exactly one block in P contains (i, x).
-/

/-- A parallel class of blocks partitioning the point set Fin k × α. -/
def is_parallel_class {k : ℕ} {α : Type*} (P : Set (Fin k → α)) : Prop :=
  ∀ (i : Fin k) (x : α), ∃! r, r ∈ P ∧ r i = x
