import AFTD.Prelude

/-!
# is_directed_cycle

Topic: graphs   Node: 7765f2cdbec3

Provenance: helper lemma. step towards directed_cycle_length_bound_from_min_indegree

f : Fin L → V is a directed cycle of length L in G when f is injective and each vertex of the cyclic sequence has an arc to the next one, indices taken modulo L.
-/

/-- f : Fin L → V is a directed cycle of length L in G: injective, and arcs go from each vertex to its cyclic successor. -/
def is_directed_cycle {V : Type*} (G : Digraph V) (L : ℕ) (f : Fin L → V) : Prop := Function.Injective f ∧ ∀ i : Fin L,
    G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by have := i.isLt; omega)⟩)
