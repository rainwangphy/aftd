import AFTD.Prelude
import AFTD.Kb.Tcs.MstComparisonTreeCorrect
import AFTD.Kb.Tcs.ComparisonDecisionTreeDepth
import AFTD.Kb.Tcs.ComparisonDecisionTree

/-!
# mst_optimal_comparison_depth

Topic: algorithms   Node: 0b89a92c5d28

Provenance: formalization of a published result. Source: arXiv:2611.40522, Section 1 (Model and Results), Corollary 4 and Theorem 5. OP-2680.

For a finite connected simple graph with a fixed bijection labelling its edges, the optimal comparison depth is the infimum in the natural numbers of the depths of its correct deterministic comparison trees. The same formula defines the function on every labelled finite simple graph.
-/

noncomputable def mst_optimal_comparison_depth {n m : ℕ} (G : SimpleGraph (Fin n))
    (edges : Fin m ≃ G.edgeSet) : ℕ := sInf {d | ∃ t : ComparisonDecisionTree m (SimpleGraph (Fin n)),
      mst_comparison_tree_correct G edges t ∧ comparison_decision_tree_depth t = d}
