import AFTD.Prelude
import AFTD.Kb.Tcs.ConsensusClusteringCost

/-!
# consensus_clustering_opt_cost

Topic: approximation   Node: 4dc3670f2d45

Provenance: formalization of a published result. Source: arXiv:2612.11343 Section 2

The optimal consensus clustering cost OPT on an active vertex set s : Finset V with respect to an ensemble of m input partitions P : Fin m → V → L_in is the infimum of consensus_clustering_cost P s C over all clusterings C : V → ℕ.
-/

/-- Optimal consensus clustering cost on an active vertex set s. -/
noncomputable def consensus_clustering_opt_cost {V L_in : Type*} [DecidableEq V] [DecidableEq L_in] {m : ℕ}
    (P : Fin m → V → L_in) (s : Finset V) : ℝ :=
  sInf {consensus_clustering_cost P s C | (C : V → ℕ)}
