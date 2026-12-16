import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedHasWalkLen

/-!
# directed_has_walk_between

Topic: graphs   Node: f89e21ae2ded

Provenance: helper lemma. step towards directed_cycle_length_bound_from_min_indegree

There is a directed walk from u to v in G of some positive length l ≤ j.
-/

/-- There is a directed walk from u to v of some positive length l ≤ j. -/
def directed_has_walk_between {V : Type*} (G : Digraph V) (j : ℕ) (u v : V) : Prop := ∃ l ∈ Finset.Icc 1 j, directed_has_walk_len G l u v
