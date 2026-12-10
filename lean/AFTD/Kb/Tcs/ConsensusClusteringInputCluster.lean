import AFTD.Prelude

/-!
# consensus_clustering_input_cluster

Topic: approximation   Node: 618b11b0cba0

Provenance: formalization of a published result. Source: arXiv:2612.11343 Section 1

For types V and L where V is a finite type with decidable equality and L has decidable equality, a family of k cluster-labeling functions P : Fin k → V → L, an index i : Fin k, and a cluster label c : L, consensus_clustering_input_cluster P i c is the finite set (Finset V) of vertices v : V such that P i v = c.
-/

/-- The input cluster of partition i with label c is the set of vertices v with P_i(v) = c. -/
def consensus_clustering_input_cluster {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] {k : ℕ}
    (P : Fin k → V → L) (i : Fin k) (c : L) : Finset V := Finset.univ.filter fun v => P i v = c
