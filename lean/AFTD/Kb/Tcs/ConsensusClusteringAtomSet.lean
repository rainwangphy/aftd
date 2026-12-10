import AFTD.Prelude

/-!
# consensus_clustering_atom_set

Topic: approximation   Node: 0540d254aa23

Provenance: formalization of a published result. Source: arXiv:2612.11343 Section 3.1

For types V and L where V is a finite type with decidable equality and L has decidable equality, a family of k cluster-labeling functions P : Fin k → V → L, and a label tuple l : Fin k → L, consensus_clustering_atom_set P l is the finite set (Finset V) of all vertices v : V such that P i v = l i for every index i : Fin k.
-/

/-- The atom set A_l consists of all vertices v having label list l across all k partitions. -/
def consensus_clustering_atom_set {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] {k : ℕ}
    (P : Fin k → V → L) (l : Fin k → L) : Finset V := Finset.univ.filter fun v => ∀ i : Fin k, P i v = l i
