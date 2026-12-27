import AFTD.Prelude

/-!
# cycle_matching_graph

Topic: graphs   Node: 67e2fd372064

Provenance: helper lemma. step towards oriented_diameter_hamiltonian_subcubic_le

The graph on `Fin n` consisting of the Hamiltonian cycle edges (i, i+1) together with the chord edges of a symmetric relation M.
-/

/-- Cycle plus chord relation: the graph on Fin n with adjacency i~j iff j = i+1 or M i j. -/
def cycle_matching_graph (n : ℕ) [NeZero n] (M : Fin n → Fin n → Prop) : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun i j : Fin n => j = i + 1 ∨ M i j)
