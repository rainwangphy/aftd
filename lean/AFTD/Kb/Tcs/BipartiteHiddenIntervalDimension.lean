import AFTD.Prelude
import AFTD.Kb.Tcs.IntervalDimension
import AFTD.Kb.Tcs.BipartitePosetLe

/-!
# bipartite_hidden_interval_dimension

Topic: combinatorics   Node: 20495dc5afbf

Provenance: formalization of a published result. Source: scout/2612-49318-poset-dimension-characterizes-bounded-expansion.md:429

For a simple graph G on a finite vertex type V and subsets A, B of V, bipartite_hidden_interval_dimension G A B is the maximum over all spanning subgraphs H of G of the interval dimension of the height-two partial order on V associated with H and bipartition (A, B).
-/

/-- The hidden interval dimension of a bipartite graph is the maximum interval dimension of its height-2 subgraphs. -/
noncomputable def bipartite_hidden_interval_dimension {V : Type*} [Fintype V]
    (G : SimpleGraph V) (A B : Set V) : ℕ := by
  classical
  exact Finset.univ.sup (fun H : {H : SimpleGraph V // H ≤ G} => interval_dimension (bipartite_poset_le H.1 A B))
