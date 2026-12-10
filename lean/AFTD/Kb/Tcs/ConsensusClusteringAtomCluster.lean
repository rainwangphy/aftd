import AFTD.Prelude

/-!
# consensus_clustering_atom_cluster

Topic: approximation   Node: b4fb5acc7380

Provenance: formalization of a published result. Source: arXiv:2612.11343 Section 3.1

For types V and L where V is a finite type with decidable equality and L has decidable equality, a natural number k, an ensemble of partitions P : Fin k → V → L, and a label tuple l : Fin k → L, consensus_clustering_atom_cluster P l is the Finset V formed by the union of the atom set {v : V | ∀ i : Fin k, P i v = l i} and the positive neighbors {v : V | (¬ ∀ i : Fin k, P i v = l i) ∧ k < 2 * (Finset.univ.filter (fun i : Fin k => P i v = l i)).card}.
-/

/-- The atom cluster S_l consists of A_l and its positive neighbors. -/
def consensus_clustering_atom_cluster {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] {k : ℕ}
    (P : Fin k → V → L) (l : Fin k → L) : Finset V := (Finset.univ.filter fun v => ∀ i : Fin k, P i v = l i) ∪
   (Finset.univ.filter fun v =>
     (¬ ∀ i : Fin k, P i v = l i) ∧
       k < 2 * (Finset.univ.filter fun i : Fin k => P i v = l i).card)
