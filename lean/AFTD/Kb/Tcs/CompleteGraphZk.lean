import AFTD.Prelude

/-!
# complete_graph_zk

Topic: graphs   Node: 7a09f13b2516

Provenance: formalization of a published result. Source: arXiv:2612.44632

The value Z_k(n) of the k-page crossing number of the complete graph K_n is defined as half the sum of (j - 1) * (n - 1 - j) * (n - k * j) for j from 1 to ⌊n/k⌋.
-/

/-- The expression Z_k(n) for the k-page crossing number of the complete graph K_n. -/
def complete_graph_zk (k n : ℕ) : ℕ := (∑ j ∈ Finset.Icc 1 (n / k), (j - 1) * (n - 1 - j) * (n - k * j)) / 2
