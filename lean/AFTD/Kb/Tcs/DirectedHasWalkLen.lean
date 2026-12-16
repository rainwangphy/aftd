import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedWalkSeq

/-!
# directed_has_walk_len

Topic: graphs   Node: 8b82ff3f99b4

Provenance: helper lemma. step towards directed_cycle_length_bound_from_min_indegree

There is a directed walk of exact length l from u to v in G.
-/

/-- There is a directed walk of length exactly l from u to v in G. -/
def directed_has_walk_len {V : Type*} (G : Digraph V) (l : ℕ) (u v : V) : Prop := ∃ f : Fin (l + 1) → V, directed_walk_seq G l f ∧ f 0 = u ∧ f (Fin.last l) = v
