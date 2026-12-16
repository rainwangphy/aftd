import AFTD.Prelude

/-!
# directed_walk_seq

Topic: graphs   Node: 09b9d132b57b

Provenance: helper lemma. step towards directed_cycle_length_bound_from_min_indegree

A function f : Fin (l + 1) → V is a directed walk of length l in the digraph G when every two consecutive indexed vertices are joined by an arc of G.
-/

/-- f : Fin (l + 1) → V is a directed walk of length l in G: consecutive indexed vertices are joined by an arc. -/
def directed_walk_seq {V : Type*} (G : Digraph V) (l : ℕ) (f : Fin (l + 1) → V) : Prop := ∀ i : Fin l, G.Adj (f i.castSucc) (f i.succ)
