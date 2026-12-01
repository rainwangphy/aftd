import AFTD.Prelude
import AFTD.Kb.Tcs.BoundingBox
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.Tcs.GuillotineMinGuards
import AFTD.Kb.Tcs.GuillotineMinGuardsLeafLeOne
import AFTD.Kb.Tcs.GuillotineTreeVertices
import AFTD.Kb.Tcs.BoundingBoxContains
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.GuillotineTreeRectangles

/-!
# guillotine_min_guards_leaf_eq_one

Topic: algorithms   Node: ee94794cd6cd

Provenance: formalization of a published result. Source: arXiv:2611.36704 Sec. 4.2, Complete Rectangulations are no Easier to Guard

For any bounding box b : BoundingBox α with b.xmin < b.xmax ∧ b.ymin < b.ymax, guillotine_min_guards b .leaf = 1.
-/

/-- The minimum number of vertex guards needed for a single non-degenerate rectangle is exactly 1. -/
theorem guillotine_min_guards_leaf_eq_one {α : Type*} [LinearOrder α] [DecidableEq α] (b : BoundingBox α) (hb : b.xmin < b.xmax ∧ b.ymin < b.ymax) : guillotine_min_guards b .leaf = 1 := by
  have hle := guillotine_min_guards_leaf_le_one b hb
  have hne : guillotine_min_guards b .leaf ≠ 0 := by
    intro h0
    unfold guillotine_min_guards at h0
    rw [Nat.sInf_eq_zero] at h0
    rcases h0 with h0 | h0
    · obtain ⟨g, hgcard, -, hcov⟩ := h0
      have hg : g = ∅ := Finset.card_eq_zero.mp hgcard
      have hbmem : b ∈ guillotine_tree_rectangles b GuillotineTree.leaf := by
        simp [guillotine_tree_rectangles]
      obtain ⟨v, hv, -⟩ := hcov b hbmem
      rw [hg] at hv
      simp at hv
    · refine absurd h0 ?_
      refine Set.Nonempty.ne_empty ⟨1, {(b.xmin, b.ymin)}, ?_, ?_, ?_⟩
      · simp
      · simp [guillotine_tree_vertices, guillotine_tree_rectangles]
      · intro r hr
        have hr' : r = b := by simpa [guillotine_tree_rectangles] using hr
        subst r
        exact ⟨(b.xmin, b.ymin), by simp, by simp [bounding_box_contains, hb.1.le, hb.2.le]⟩
  omega
