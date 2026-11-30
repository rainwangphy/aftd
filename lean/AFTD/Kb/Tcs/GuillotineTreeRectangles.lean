import AFTD.Prelude
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.Tcs.BoundingBox

/-!
# guillotine_tree_rectangles

Topic: algorithms   Node: 6af728edc851

Provenance: formalization of a published result. Source: arXiv:2611.36704 Sec. 4.1, Complete Rectangulations are no Easier to Guard

Function guillotine_tree_rectangles (b : BoundingBox α) : GuillotineTree α → List (BoundingBox α) that recursively computes the list of leaf bounding boxes of a guillotine tree t in bounding box b, returning [b] for leaf, and concatenating recursive calls on {b with ymax := y} and {b with ymin := y} for cutH y t1 t2, and {b with xmax := x} and {b with xmin := x} for cutV x t1 t2.
-/

/-- The list of leaf bounding boxes of a guillotine tree t in bounding box b. -/
def guillotine_tree_rectangles {α : Type*} (b : BoundingBox α) : GuillotineTree α → List (BoundingBox α)
  | .leaf => [b]
  | .cutH y t1 t2 =>
    guillotine_tree_rectangles { b with ymax := y } t1 ++ guillotine_tree_rectangles { b with ymin := y } t2
  | .cutV x t1 t2 =>
    guillotine_tree_rectangles { b with xmax := x } t1 ++ guillotine_tree_rectangles { b with xmin := x } t2
