import AFTD.Prelude
import AFTD.Kb.Tcs.IsPerfectCode
import AFTD.Kb.Tcs.SimpleGraphIsDominating

/-!
# is_perfect_code_is_dominating

Topic: graphs   Node: 878a47494ffb

Provenance: helper lemma. arXiv:2611.41121 Proposition 2 (Maximum Edge Repair Costs of Perfect Codes in Graphs)

In any simple graph G on a vertex type V, every perfect code C ⊆ V is a dominating set of G.
-/

/-- Every perfect code in a simple graph is a dominating set. -/
theorem is_perfect_code_is_dominating {V : Type*} (G : SimpleGraph V) (C : Set V)
    (hC : is_perfect_code G C) : simple_graph_is_dominating G C := by
  intro v
  obtain ⟨c, ⟨hcC, hc_adj⟩, -⟩ := hC v
  rcases hc_adj with rfl | hadj
  · left
    exact hcC
  · right
    exact ⟨c, hcC, hadj⟩
