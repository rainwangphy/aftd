import AFTD.Prelude

/-!
# two_direct_edge_weighted_sparsity_iff_two_copy_sparsity

Topic: graphs   Node: 6a3b7b78e386

Provenance: helper lemma.

For at most two direct edges, the weighted terminal sparsity inequality is exactly the ordinary strict sparsity inequality obtained by replacing each direct edge with two shared leaves.
-/

theorem two_direct_edge_weighted_sparsity_iff_two_copy_sparsity (r e k : ℕ) (few : e ≤ 2) : 3 * r + 7 * e < 15 * k ↔ r + 2 * e < 5 * k := by omega
