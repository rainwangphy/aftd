import AFTD.Prelude
import AFTD.Kb.Tcs.BoundingBox
import AFTD.Kb.Tcs.GuillotineTreeRectangles
import AFTD.Kb.Tcs.GuillotineTree

/-!
# guillotine_tree_vertices

Topic: algorithms   Node: b0afeb5f28aa

Provenance: formalization of a published result. Source: arXiv:2611.36704 Sec. 1.1, Complete Rectangulations are no Easier to Guard

Function guillotine_tree_vertices (b : BoundingBox α) (t : GuillotineTree α) : Finset (α × α) computing the finite set of all four corner points (r.xmin, r.ymin), (r.xmin, r.ymax), (r.xmax, r.ymin), (r.xmax, r.ymax) of each rectangle r in guillotine_tree_rectangles b t as a Finset (α × α).
-/

/-- The Finset of all corner points of rectangles in a guillotine tree. -/
def guillotine_tree_vertices {α : Type*} [DecidableEq α] (b : BoundingBox α) (t : GuillotineTree α) : Finset (α × α) :=
  (((guillotine_tree_rectangles b t).map (fun r => [(r.xmin, r.ymin), (r.xmin, r.ymax), (r.xmax, r.ymin), (r.xmax, r.ymax)])).flatten).toFinset
