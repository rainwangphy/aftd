import AFTD.Prelude
import AFTD.Kb.Tcs.PathAdjMatrix

/-!
# are_compatible_permutations

Topic: combinatorics   Node: a974838e73b6

Provenance: formalization of a published result. Source: arXiv:2611.40762 Definition 2.5

Two permutations π and σ of Fin n are compatible, denoted are_compatible_permutations π σ, if their path adjacency matrix sum path_adj_matrix π + path_adj_matrix σ has rank n over ZMod 2 when n is even, or rank n - 1 when n is odd.
-/

/-- Two permutations are compatible if their path adjacency matrix sum has rank n (for even n) or n - 1 (for odd n) over ZMod 2. -/
def are_compatible_permutations {n : ℕ} (π σ : Equiv.Perm (Fin n)) : Prop := if Even n then (path_adj_matrix π + path_adj_matrix σ).rank = n
  else (path_adj_matrix π + path_adj_matrix σ).rank = n - 1
