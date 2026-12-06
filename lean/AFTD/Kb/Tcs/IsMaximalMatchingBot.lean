import AFTD.Prelude
import AFTD.Kb.Tcs.IsMaximalMatching

/-!
# is_maximal_matching_bot

Topic: graphs   Node: 6537e975e510

Provenance: helper lemma. folklore

The empty subgraph is a maximal matching of the empty graph.
-/

/-- The empty subgraph is a maximal matching of the empty graph. -/
theorem is_maximal_matching_bot {V : Type*} : is_maximal_matching (⊥ : SimpleGraph V) ⊥ := by
  simp only [is_maximal_matching, SimpleGraph.Subgraph.IsMatching]
  constructor
  · intro v hv
    simp at hv
  · intro v w hadj
    simp at hadj
