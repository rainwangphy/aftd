import AFTD.Prelude
import AFTD.Kb.Tcs.BoundingBox
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.Tcs.GuillotineMinGuards
import AFTD.Kb.Tcs.GuillotineTreeRectangles
import AFTD.Kb.Tcs.BoundingBoxContains
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.GuillotineTreeVertices

/-!
# guillotine_min_guards_cutV_two_leaves

Topic: algorithms   Node: 696c62b6b0e0

Provenance: formalization of a published result. Source: arXiv:2611.36704 Sec. 4.2, Complete Rectangulations are no Easier to Guard

For any bounding box b : BoundingBox α, cut coordinate x : α with b.xmin < x ∧ x < b.xmax, and b.ymin < b.ymax, guillotine_min_guards b (.cutV x .leaf .leaf) ≤ 1.
-/

/-- A single vertical guillotine cut partitioning b into two rectangles requires at most 1 vertex guard. -/
theorem guillotine_min_guards_cutV_two_leaves {α : Type*} [LinearOrder α] [DecidableEq α] (b : BoundingBox α) (x : α) (hx : b.xmin < x ∧ x < b.xmax) (hy : b.ymin < b.ymax) : guillotine_min_guards b (.cutV x .leaf .leaf) ≤ 1 := by
  unfold guillotine_min_guards
  apply Nat.sInf_le
  refine ⟨{(x, b.ymin)}, rfl, ?_, ?_⟩
  · simp [guillotine_tree_vertices, guillotine_tree_rectangles]
  · intro r hr
    simp [guillotine_tree_rectangles] at hr
    rcases hr with rfl | rfl
    · refine ⟨(x, b.ymin), by simp, ?_⟩
      simp [bounding_box_contains]
      exact ⟨hx.1.le, hy.le⟩
    · refine ⟨(x, b.ymin), by simp, ?_⟩
      simp [bounding_box_contains]
      exact ⟨hx.2.le, hy.le⟩
