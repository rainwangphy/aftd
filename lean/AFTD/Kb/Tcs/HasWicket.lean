import AFTD.Prelude
import AFTD.Kb.Tcs.IsWicket

/-!
# has_wicket

Topic: combinatorics   Node: 398fbb84ea1d

Provenance: formalization of a published result. Source: arXiv:2612.50041 Definition 1.3

A hypergraph with edge set H : Set (Finset V) contains a wicket if there exist column edges C : Fin 2 -> Finset V in H and row edges R : Fin 3 -> Finset V in H such that is_wicket C R holds.
-/

/-- A hypergraph contains a wicket if it contains five edges forming a wicket. -/
def has_wicket {V : Type*} [DecidableEq V] (H : Set (Finset V)) : Prop := ∃ (C : Fin 2 → Finset V) (R : Fin 3 → Finset V),
    (∀ j, C j ∈ H) ∧ (∀ i, R i ∈ H) ∧ is_wicket C R
