import AFTD.Prelude
import AFTD.Kb.Tcs.PruningListSize

/-!
# pruning_list_retained

Topic: graphs   Node: 41240c8bb435

Provenance: original. Related work: OP-3543, a question posed here: arXiv:2612.16448 (Extremal Trees for Degree-Eccentricity Indices), Lemma 3.1, Proposition 4.6 and Theorem 4.9 solve the maximum of the inverse connective eccentricity index over trees of given order and maximum degree by changing the diameter; Remark 4.8 leaves the prescribed-diameter comparison outside the argument. This is the retention rule of the list construction, in terms of the helper pruning_list_size.

For natural numbers D, Δ, K, s (in this order), the proposition Δ - 2 ≤ s ∧ s ≤ K ∧ s ≤ (D - 1) * (Δ - 2) ∧ ∑ i ∈ Finset.range s, pruning_list_size D Δ K s i = K. In words: s is an admissible number of attached roots (between c = Δ - 2 and min(K, (D - 1)c)) and after the greedy pruning pass the branches have K vertices in all, so that the pruned tree has order exactly D + 1 + K and is retained in the list.
-/

/-- The pruned tree with s attached roots has order D + 1 + K, so it is a member of the conjecture's list. -/
def pruning_list_retained (D Δ K s : ℕ) : Prop := Δ - 2 ≤ s ∧ s ≤ K ∧ s ≤ (D - 1) * (Δ - 2) ∧ ∑ i ∈ Finset.range s, pruning_list_size D Δ K s i = K
