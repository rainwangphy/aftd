import AFTD.Prelude
import AFTD.Kb.Tcs.GroupDiam

/-!
# group_diam_punit

Topic: graphs   Node: c75c41b77e6b

Provenance: helper lemma. folklore

The worst-case extended Cayley diameter of the trivial group PUnit is 0.
-/

/-- The worst-case extended Cayley diameter of the trivial group `PUnit` is 0. -/
theorem group_diam_punit : group_diam PUnit = 0 := by
  simp [group_diam, SimpleGraph.ediam_eq_zero_of_subsingleton]
