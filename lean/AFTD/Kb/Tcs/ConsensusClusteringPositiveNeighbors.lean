import AFTD.Prelude

/-!
# consensus_clustering_positive_neighbors

Topic: approximation   Node: 844676b588dd

Provenance: formalization of a published result. Source: arXiv:2612.11343 Section 3.1

For types V and L where V is a finite type with decidable equality and L has decidable equality, a family of k functions P : Fin k → V → L, and a target label profile l : Fin k → L, consensus_clustering_positive_neighbors P l is the Finset V of all vertices v : V such that (¬ ∀ i : Fin k, P i v = l i) and k < 2 * (Finset.univ.filter (fun i : Fin k => P i v = l i)).card.
-/

/-- The positive neighbors of A_l are vertices outside A_l co-clustered with A_l in strictly more than k / 2 partitions. -/
def consensus_clustering_positive_neighbors {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] {k : ℕ}
    (P : Fin k → V → L) (l : Fin k → L) : Finset V := Finset.univ.filter fun v =>
    (¬ ∀ i : Fin k, P i v = l i) ∧
      k < 2 * (Finset.univ.filter fun i : Fin k => P i v = l i).card
