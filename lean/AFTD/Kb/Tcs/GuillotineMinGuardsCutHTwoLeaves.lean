import AFTD.Prelude
import AFTD.Kb.Tcs.GuillotineMinGuards
import AFTD.Kb.Tcs.BoundingBox
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.Tcs.GuillotineTreeRectangles
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.BoundingBoxContains
import AFTD.Kb.Tcs.GuillotineTreeVertices

/-!
# guillotine_min_guards_cutH_two_leaves

Topic: algorithms   Node: 1eb9f01af43d

Provenance: formalization of a published result. Source: arXiv:2611.36704 Sec. 4.1, Complete Rectangulations are no Easier to Guard

For any bounding box b : BoundingBox α, cut coordinate y : α with b.ymin < y ∧ y < b.ymax, and b.xmin < b.xmax, guillotine_min_guards b (.cutH y .leaf .leaf) ≤ 1.
-/

/-- A guillotine partition with 2 rectangles obtained by a horizontal cut requires at most 1 vertex guard. -/
theorem guillotine_min_guards_cutH_two_leaves {α : Type*} [LinearOrder α] [DecidableEq α] (b : BoundingBox α) (y : α) (hy : b.ymin < y ∧ y < b.ymax) (hx : b.xmin < b.xmax) : guillotine_min_guards b (.cutH y .leaf .leaf) ≤ 1 := by
  unfold guillotine_min_guards
  apply Nat.sInf_le
  refine ⟨{(b.xmin, y)}, rfl, ?_, ?_⟩
  · simp [guillotine_tree_vertices, guillotine_tree_rectangles]
  · intro r hr
    simp [guillotine_tree_rectangles] at hr
    rcases hr with rfl | rfl
    · refine ⟨(b.xmin, y), by simp, ?_⟩
      simp [bounding_box_contains]
      exact ⟨hx.le, hy.1.le⟩
    · refine ⟨(b.xmin, y), by simp, ?_⟩
      simp [bounding_box_contains]
      exact ⟨hx.le, hy.2.le⟩
