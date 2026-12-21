import AFTD.Prelude
import AFTD.Kb.Tcs.Op3880IsMatching

/-!
# op3880_is_valid_net

Topic: combinatorics   Node: cb31d88247a6

Provenance: helper lemma. step towards op3880_checkerboard_parallel_swap_optimal_all_depths

A network is valid of depth at most L if its list of layers has length at most L and every layer is a matching of the path on n vertices.
-/

/-- Predicate that a network has depth at most L and every layer is a path matching. -/
def op3880_is_valid_net (n L : ℕ) (net : List (Finset ℕ)) : Prop := net.length ≤ L ∧ ∀ M ∈ net, op3880_is_matching n M
