import AFTD.Prelude
import AFTD.Kb.Tcs.GuillotineTreeProper
import AFTD.Kb.Tcs.GuillotineTreeRectangles
import AFTD.Kb.Tcs.BoundingBoxContains
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.Tcs.BoundingBox

/-!
# is_guillotine_rectangulation

Topic: algorithms   Node: 2d02850e40f4

Provenance: formalization of a published result. Source: arXiv:2611.36704 (Complete Rectangulations are no Easier to Guard), Sec. 1.1: a rectangulation is a partition of a rectangular domain into closed, non-degenerate, interior-disjoint axis-aligned rectangles such that no four rectangles meet at a common point; Sec. 4.1: guillotine partitions. In the Lean, 'no four rectangles meet at a point' is stated as: no point lies in more than three of the closed rectangles.

Predicate is_guillotine_rectangulation, for a linearly ordered type α, taking b : BoundingBox α and t : GuillotineTree α and returning a Prop: the conjunction of guillotine_tree_proper b t and the statement that for every point p : α × α and every list l of bounding boxes that is a sublist (List.Sublist) of guillotine_tree_rectangles b t, if every r in l satisfies bounding_box_contains r p then l.length ≤ 3. (A guillotine tree with all cuts strictly inside their boxes in which no point lies in four of the closed rectangles: a guillotine rectangulation in the sense of the paper.)
-/

def is_guillotine_rectangulation {α : Type*} [LinearOrder α] (b : BoundingBox α) (t : GuillotineTree α) : Prop := guillotine_tree_proper b t ∧ ∀ (p : α × α) (l : List (BoundingBox α)), l.Sublist (guillotine_tree_rectangles b t) → (∀ r ∈ l, bounding_box_contains r p) → l.length ≤ 3
