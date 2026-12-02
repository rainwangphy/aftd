import AFTD.Prelude
import AFTD.Kb.Tcs.GuillotineMinGuards
import AFTD.Kb.Tcs.GuillotineTreeProper
import AFTD.Kb.Tcs.GuillotineTreeRectangles
import AFTD.Kb.Tcs.BoundingBox
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.Tcs.GuillotineTreeVertices
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.BoundingBoxContains
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# guillotine_min_guards_le_rectangles_length

Topic: algorithms   Node: 22015ddcc975

Provenance: formalization of a published result. Source: arXiv:2611.36704 (Complete Rectangulations are no Easier to Guard), Sec. 1.1: one guard per rectangle always suffices (the trivial upper bound n; the paper cites the sharper bound ceil(n/2)). Stated for guillotine trees whose cuts lie strictly inside their boxes.

For a linearly ordered type α, a box b : BoundingBox α and a guillotine tree t : GuillotineTree α with guillotine_tree_proper b t (every cut strictly inside the box it cuts), the minimum number of vertex guards guillotine_min_guards b t is at most the number of rectangles (guillotine_tree_rectangles b t).length.
-/

/-- Under properness every rectangle of the partition is non-degenerate, in particular its
`xmin ≤ xmax` and `ymin ≤ ymax`. -/
private theorem guillotine_min_guards_le_rectangles_length_rect_bounds {α : Type*} [LinearOrder α] :
    ∀ (t : GuillotineTree α) (b : BoundingBox α), guillotine_tree_proper b t →
      ∀ r ∈ guillotine_tree_rectangles b t, r.xmin ≤ r.xmax ∧ r.ymin ≤ r.ymax := by
  intro t
  induction t with
  | leaf =>
    intro b h r hr
    simp [guillotine_tree_rectangles] at hr
    simp [guillotine_tree_proper] at h
    subst hr
    exact ⟨le_of_lt h.1, le_of_lt h.2⟩
  | cutH y t1 t2 ih1 ih2 =>
    intro b h r hr
    simp [guillotine_tree_rectangles] at hr
    simp [guillotine_tree_proper] at h
    rcases hr with hr | hr
    · exact ih1 { b with ymax := y } h.2.2.1 r hr
    · exact ih2 { b with ymin := y } h.2.2.2 r hr
  | cutV x t1 t2 ih1 ih2 =>
    intro b h r hr
    simp [guillotine_tree_rectangles] at hr
    simp [guillotine_tree_proper] at h
    rcases hr with hr | hr
    · exact ih1 { b with xmax := x } h.2.2.1 r hr
    · exact ih2 { b with xmin := x } h.2.2.2 r hr

theorem guillotine_min_guards_le_rectangles_length {α : Type*} [LinearOrder α] [DecidableEq α] (b : BoundingBox α) (t : GuillotineTree α) (h : guillotine_tree_proper b t) : guillotine_min_guards b t ≤ (guillotine_tree_rectangles b t).length := by
  have hsub : ((guillotine_tree_rectangles b t).map (fun r => (r.xmin, r.ymin))).toFinset ⊆ guillotine_tree_vertices b t := by
    intro p hp
    simp only [guillotine_tree_vertices, List.mem_toFinset, List.mem_flatten, List.mem_map] at hp ⊢
    obtain ⟨r, hr, rfl⟩ := hp
    exact ⟨_, ⟨r, hr, rfl⟩, by simp⟩
  have hcov : ∀ r ∈ guillotine_tree_rectangles b t,
      ∃ v ∈ ((guillotine_tree_rectangles b t).map (fun r => (r.xmin, r.ymin))).toFinset,
        bounding_box_contains r v := by
    intro r hr
    refine ⟨(r.xmin, r.ymin), ?_, ?_⟩
    · simp only [List.mem_toFinset, List.mem_map]
      exact ⟨r, hr, rfl⟩
    · obtain ⟨h1, h2⟩ := guillotine_min_guards_le_rectangles_length_rect_bounds t b h r hr
      exact ⟨le_refl _, h1, le_refl _, h2⟩
  have hle : guillotine_min_guards b t ≤
      ((guillotine_tree_rectangles b t).map (fun r => (r.xmin, r.ymin))).toFinset.card :=
    Nat.sInf_le ⟨_, rfl, hsub, hcov⟩
  refine le_trans hle ?_
  simpa using List.toFinset_card_le ((guillotine_tree_rectangles b t).map (fun r => (r.xmin, r.ymin)))
