import AFTD.Prelude
import AFTD.Kb.Tcs.ConsensusClusteringCost
import AFTD.Kb.Tcs.ConsensusClusteringOptCost

/-!
# is_alpha_approximate_clustering

Topic: approximation   Node: a0ee884fff33

Provenance: formalization of a published result. Source: arXiv:2612.11343 Section 2

A clustering C : V → L of an active vertex set s : Finset V is an α-approximate consensus clustering with respect to input partitions P : Fin m → V → L_in if its cost consensus_clustering_cost P s C is at most α times the optimal cost consensus_clustering_opt_cost P s.
-/

/-- Predicate that a clustering C of s achieves approximation ratio at most α. -/
def is_alpha_approximate_clustering {V L L_in : Type*} [DecidableEq V] [DecidableEq L] [DecidableEq L_in] {m : ℕ}
    (α : ℝ) (P : Fin m → V → L_in) (s : Finset V) (C : V → L) : Prop :=
  consensus_clustering_cost P s C ≤ α * consensus_clustering_opt_cost P s
