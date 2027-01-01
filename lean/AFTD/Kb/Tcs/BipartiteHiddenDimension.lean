import AFTD.Prelude
import AFTD.Kb.Tcs.BipartitePosetLe
import AFTD.Kb.Tcs.PosetDimension

/-!
# bipartite_hidden_dimension

Topic: combinatorics   Node: 2a69a60fb338

Provenance: formalization of a published result. Source: arXiv:2612.49318, Section 1

For a simple graph G on a finite vertex type V and subsets A, B of V, bipartite_hidden_dimension G A B is the maximum over all spanning subgraphs H of G of the Dushnik-Miller dimension of the height-two partial order on V associated with H and bipartition (A, B).
-/

/-- The hidden dimension of a bipartite graph G with bipartition (A, B) is the maximum poset dimension over all spanning subgraphs of G. -/
noncomputable def bipartite_hidden_dimension {V : Type*} [Fintype V]
    (G : SimpleGraph V) (A B : Set V) : ℕ := by
  classical
  exact Finset.univ.sup (fun H : {H : SimpleGraph V // H ≤ G} => poset_dimension (bipartite_poset_le H.1 A B))
