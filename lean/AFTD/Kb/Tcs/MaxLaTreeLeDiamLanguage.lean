import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphOfEdgeList
import AFTD.Kb.Tcs.MaxLaTreeInstanceEncode
import AFTD.Kb.Tcs.MaxLinearArrangement
import AFTD.Kb.Tcs.SimpleGraphOfEdgeListDecidableRel

/-!
# max_la_tree_le_diam_language

Topic: np_completeness   Node: 14e2c2c808a1

Provenance: formalization of a published result. Source: arXiv:2612.51032, Section XI

The decision language over Bool for Maximum Linear Arrangement on trees of diameter at most d: the set of encoded instances max_la_tree_instance_encode n es K where the simple graph G := simple_graph_of_edge_list es is a tree (G.IsTree) with diameter at most d (G.diam ≤ d) and has maximum linear arrangement value at least K (K ≤ max_linear_arrangement G).
-/

/-- The decision language for Maximum Linear Arrangement on trees of diameter at most d. -/
def max_la_tree_le_diam_language (d : ℕ) : Language Bool := {w | ∃ (n : ℕ) (es : List (Fin n × Fin n)) (K : ℕ),
    let G := simple_graph_of_edge_list es
    w = max_la_tree_instance_encode n es K ∧
    G.IsTree ∧ G.diam ≤ d ∧ K ≤ max_linear_arrangement G}
