import AFTD.Prelude
import AFTD.Kb.Tcs.GuillotineTree
import AFTD.Kb.Tcs.BoundingBox
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# guillotine_tree_proper

Topic: algorithms   Node: cb2f015c0f81

Provenance: formalization of a published result. Source: arXiv:2611.36704 (Complete Rectangulations are no Easier to Guard), Sec. 1.1 (rectangles are non-degenerate) and Sec. 4.1 (guillotine partitions: recursive cuts going from one side of the current rectangle to the opposite side). The Lean spells this out for the knowledge base's GuillotineTree and BoundingBox.

Predicate guillotine_tree_proper, for a linearly ordered type α, taking b : BoundingBox α and then t : GuillotineTree α and returning a Prop, defined by recursion on t: for t = leaf it is b.xmin < b.xmax ∧ b.ymin < b.ymax; for t = cutH y t1 t2 it is b.ymin < y ∧ y < b.ymax ∧ guillotine_tree_proper { b with ymax := y } t1 ∧ guillotine_tree_proper { b with ymin := y } t2; for t = cutV x t1 t2 it is b.xmin < x ∧ x < b.xmax ∧ guillotine_tree_proper { b with xmax := x } t1 ∧ guillotine_tree_proper { b with xmin := x } t2. (Every cut lies strictly inside the box it cuts, so every rectangle of the partition is non-degenerate.)
-/

def guillotine_tree_proper {α : Type*} [LinearOrder α] (b : BoundingBox α) : GuillotineTree α → Prop | .leaf => b.xmin < b.xmax ∧ b.ymin < b.ymax | .cutH y t1 t2 => b.ymin < y ∧ y < b.ymax ∧ guillotine_tree_proper { b with ymax := y } t1 ∧ guillotine_tree_proper { b with ymin := y } t2 | .cutV x t1 t2 => b.xmin < x ∧ x < b.xmax ∧ guillotine_tree_proper { b with xmax := x } t1 ∧ guillotine_tree_proper { b with xmin := x } t2
