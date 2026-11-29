import AFTD.Prelude

/-!
# perm_computable_order

Topic: combinatorics   Node: 5b8620d761a1

Provenance: helper lemma. step towards op_2274_odd_even_permutation_mean_order_conjecture

The computable order of a permutation of Fin n: the least k+1 (with k < n!) such that σ^(k+1) = 1, or 1 if no such k exists. Since n! annihilates every permutation and n! is nonzero, this always returns the true element order.
-/

/-- Computable mirror of `orderOf` for permutations of `Fin n`: least `k + 1 ≤ n!` with `σ ^ (k+1) = 1`. -/
def perm_computable_order (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ := let s := (Finset.range n.factorial).filter (fun k => σ ^ (k+1) = 1)
  if h : s.Nonempty then s.min' h + 1 else 1
