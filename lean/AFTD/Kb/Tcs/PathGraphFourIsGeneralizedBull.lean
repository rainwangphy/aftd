import AFTD.Prelude
import AFTD.Kb.Tcs.IsGeneralizedBull
import AFTD.Kb.Physics.InstDecidableRelPathGraph

/-!
# pathGraph_four_is_generalized_bull

Topic: graphs   Node: 149236f87d9a

Provenance: helper lemma. arXiv:2612.17055 Section 1, line 180

The path graph on 4 vertices SimpleGraph.pathGraph 4 is a generalized bull.
-/

/-- The path graph on 4 vertices is a generalized bull. -/
theorem pathGraph_four_is_generalized_bull :
    is_generalized_bull (SimpleGraph.pathGraph 4) := by
  unfold is_generalized_bull
  use 0, 1, 2, 3
  decide
