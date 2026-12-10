import AFTD.Prelude

/-!
# consensus_clustering_atom_max_cluster_size

Topic: approximation   Node: c7bacd6f0b38

Provenance: formalization of a published result. Source: arXiv:2612.11343 Section 3.1

For a family of k partitions P and a label list l, s_l is the maximum over all i in [k] of the size of the input cluster with label l_i in partition P_i.
-/

/-- The maximum size s_l of an input cluster containing atom set A_l across all k partitions. -/
def consensus_clustering_atom_max_cluster_size {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] {k : ℕ}
    (P : Fin k → V → L) (l : Fin k → L) : ℕ := Finset.univ.sup fun i : Fin k => (Finset.univ.filter fun v => P i v = l i).card
