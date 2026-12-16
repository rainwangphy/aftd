import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber

/-!
# tree_odd_cycle_ramsey_threshold

Topic: graphs   Node: 5f60e0a67fdb

Provenance: formalization of a published result. Source: arXiv:2612.19879 Section 1

For an integer m, the tree odd cycle Ramsey threshold tree_odd_cycle_ramsey_threshold m is the infimum in ℕ of all integers N such that for all n ≥ N and every tree T on Fin n, the Ramsey number simple_graph_ramsey_number T (SimpleGraph.cycleGraph m) equals 2 * n - 1.
-/

/-- The least integer N such that R(T, C_m) = 2n - 1 for all n ≥ N and all trees T of order n. -/
noncomputable def tree_odd_cycle_ramsey_threshold (m : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ n ≥ N, ∀ (T : SimpleGraph (Fin n)), T.IsTree →
    simple_graph_ramsey_number T (SimpleGraph.cycleGraph m) = 2 * n - 1}
