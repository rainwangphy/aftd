import AFTD.Prelude
import AFTD.Kb.Tcs.GuillotineMinGuards
import AFTD.Kb.Tcs.BoundingBox
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.GuillotineTreeVertices
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.GuillotineTreeRectangles
import AFTD.Kb.Tcs.BoundingBoxContains

/-!
# guillotine_min_guards_leaf_le_one

Topic: algorithms   Node: 79deb1a7dc9d

Provenance: formalization of a published result. Source: arXiv:2611.36704 Sec. 1.1, Complete Rectangulations are no Easier to Guard

For any bounding box b : BoundingBox α with b.xmin < b.xmax ∧ b.ymin < b.ymax, guillotine_min_guards b .leaf ≤ 1.
-/

/-- A single rectangle requires at most 1 vertex guard. -/
theorem guillotine_min_guards_leaf_le_one {α : Type*} [LinearOrder α] [DecidableEq α] (b : BoundingBox α) (hb : b.xmin < b.xmax ∧ b.ymin < b.ymax) : guillotine_min_guards b .leaf ≤ 1 := by
  unfold guillotine_min_guards
  apply Nat.sInf_le
  refine ⟨{(b.xmin, b.ymin)}, ?_, ?_, ?_⟩
  · simp
  · simp [guillotine_tree_vertices, guillotine_tree_rectangles]
  · intro r hr
    simp [guillotine_tree_rectangles] at hr
    subst r
    refine ⟨(b.xmin, b.ymin), ?_, ?_⟩
    · simp
    · simp [bounding_box_contains]
      exact ⟨hb.1.le, hb.2.le⟩
