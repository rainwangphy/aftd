import AFTD.Prelude
import AFTD.Kb.Tcs.PermutationOrders
import AFTD.Kb.Tcs.PermutationOrderProb

/-!
# permutation_order_renyi_entropy

Topic: information   Node: 52c8c952d07b

Provenance: formalization of a published result. Source: arXiv:2605.15063

For a real parameter q and natural number n, permutation_order_renyi_entropy q n is the order-q Rényi entropy of the permutation order distribution in S_n, defined as Real.log (∑ m ∈ permutation_orders n, (permutation_order_prob n m) ^ q) / (1 - q).
-/

/-- The order-q Rényi entropy of the permutation order distribution in S_n for parameter q. -/
noncomputable def permutation_order_renyi_entropy (q : ℝ) (n : ℕ) : ℝ := Real.log (∑ m ∈ permutation_orders n, (permutation_order_prob n m) ^ q) / (1 - q)
