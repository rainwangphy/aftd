import AFTD.Prelude

/-!
# consensus_clustering_cost

Topic: approximation   Node: a403b91565a2

Provenance: formalization of a published result. Source: arXiv:2612.11343 Section 2

The consensus clustering cost of a clustering C : V → L on an active vertex set s : Finset V with respect to an ensemble of m input partitions P : Fin m → V → L_in is the average number of pairwise disagreements with the input partitions on s, defined as (1 / (2 * m)) * ∑ p ∈ s.offDiag, ∑ i : Fin m, (if (C p.1 = C p.2) = (P i p.1 = P i p.2) then 0 else 1).
-/

/-- Consensus clustering cost measuring average pairwise disagreements with input partitions on s. -/
noncomputable def consensus_clustering_cost {V L L_in : Type*} [DecidableEq V] [DecidableEq L] [DecidableEq L_in] {m : ℕ}
    (P : Fin m → V → L_in) (s : Finset V) (C : V → L) : ℝ :=
  (1 / (2 * m : ℝ)) * ∑ p ∈ s.offDiag, ∑ i : Fin m, if (C p.1 = C p.2) = (P i p.1 = P i p.2) then (0 : ℝ) else 1
