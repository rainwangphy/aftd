import AFTD.Prelude
import AFTD.Kb.Tcs.IsBalancedThickStemmedDandelion
import AFTD.Kb.Physics.InstDecidableRelPathGraph

/-!
# pathGraph_four_is_dandelion

Topic: graphs   Node: 058a14d2cfdc

Provenance: helper lemma. arXiv:2612.17055 Section 1, line 180

The path graph on 4 vertices SimpleGraph.pathGraph 4 is a balanced thick-stemmed dandelion with cell parameter k = 1.
-/

/-- The path graph on 4 vertices is a balanced thick-stemmed dandelion with parameter k = 1. -/
theorem pathGraph_four_is_dandelion :
    is_balanced_thick_stemmed_dandelion (SimpleGraph.pathGraph 4) 1 := by
  refine ⟨le_refl 1, {0}, {2}, 1, 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide
