import AFTD.Prelude
import AFTD.Kb.Tcs.IsHolyGraph
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.HasOrderedCopySelf

/-!
# is_holy_graph_bot

Topic: combinatorics   Node: 6c9a7b8bf3ac

Provenance: helper lemma. arXiv:2612.12109 Section 1

The empty graph with no edges on any linearly ordered vertex set satisfies the holy graph conditions.
-/

/-- The empty graph on any linearly ordered vertex set is holy. -/
theorem is_holy_graph_bot (V : Type*) [LinearOrder V] : IsHolyGraph (⊥ : SimpleGraph V) := by first | exact has_ordered_copy_self | (apply has_ordered_copy_self <;> assumption) | (apply has_ordered_copy_self <;> simp_all) | simpa using has_ordered_copy_self | (simp only [IsHolyGraph] at *; first | exact has_ordered_copy_self | (apply has_ordered_copy_self <;> assumption) | (apply has_ordered_copy_self <;> simp_all) | simpa using has_ordered_copy_self)
