import AFTD.Prelude

/-!
# greedy_pruned_roots

Topic: graphs   Node: 5990235686c4

Provenance: helper lemma. Helper serving OP-3543: the pruning pass of the conjecture's list construction.

greedy_pruned_roots n desc L N, with n : ℕ, desc : ℕ → ℕ, L : List ℕ, N : ℕ, is the list of natural numbers defined by recursion on L: for L = [] it is []; for L = i :: rest it is i :: greedy_pruned_roots n desc rest (N - desc i) if n + desc i ≤ N, and greedy_pruned_roots n desc rest N otherwise. In words: visit the roots in the order L with a current vertex count N; root i is pruned (its desc i proper descendants are deleted) exactly when that leaves at least n vertices.
-/

/-- Greedy pruning: the roots, in visiting order, whose descendants are deleted while at least n vertices remain. -/
def greedy_pruned_roots (n : ℕ) (desc : ℕ → ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | i :: rest, N => if n + desc i ≤ N then i :: greedy_pruned_roots n desc rest (N - desc i) else greedy_pruned_roots n desc rest N
