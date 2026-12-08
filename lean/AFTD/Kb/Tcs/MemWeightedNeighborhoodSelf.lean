import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedNeighborhood
import AFTD.Kb.Tcs.DirectedWeightedDist

/-!
# mem_weighted_neighborhood_self

Topic: graphs   Node: 91cee8c03a47

Provenance: helper lemma. arXiv:2612.02839, Definition 2.4

Every vertex v in a vertex-weighted simple graph belongs to its own weighted k-neighborhood for every nonnegative integer k.
-/

/-- A vertex always belongs to its own weighted k-neighborhood. -/
lemma mem_weighted_neighborhood_self {V : Type*} (G : SimpleGraph V) (w : V → ℕ+) (v : V) (k : ℕ) : v ∈ weighted_neighborhood G w v k := by
  dsimp [weighted_neighborhood]
  refine le_trans (iInf_le _ SimpleGraph.Walk.nil) ?_
  simp [SimpleGraph.Walk.support_nil]
