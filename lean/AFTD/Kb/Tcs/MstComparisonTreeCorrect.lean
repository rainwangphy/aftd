import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonDecisionTreeEval
import AFTD.Kb.Tcs.MstWeight
import AFTD.Kb.Tcs.ComparisonDecisionTree

/-!
# mst_comparison_tree_correct

Topic: algorithms   Node: b38db9b75b0a

Provenance: formalization of a published result. Source: arXiv:2611.40522, Section 1 (Model and Results), Corollary 4 and Theorem 5. OP-2680.

A decision tree for a labelled finite simple graph is correct if, under every real edge weighting distinct on its edges, comparing the indexed weights leads to a spanning tree of minimum total weight in the graph.
-/

noncomputable def mst_comparison_tree_correct {n m : ℕ} (G : SimpleGraph (Fin n))
    (edges : Fin m ≃ G.edgeSet) (t : ComparisonDecisionTree m (SimpleGraph (Fin n))) : Prop := open scoped Classical in
  ∀ w : Sym2 (Fin n) → ℝ, Function.Injective (fun i => w (edges i).val) →
    let T := comparison_decision_tree_eval (fun i => w (edges i).val) t
    T ≤ G ∧ T.IsTree ∧ (∑ e ∈ T.edgeFinset, w e) = mst_weight G w
