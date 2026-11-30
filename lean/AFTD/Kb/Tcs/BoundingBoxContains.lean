import AFTD.Prelude
import AFTD.Kb.Tcs.BoundingBox
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# bounding_box_contains

Topic: algorithms   Node: 3db6e3d949b5

Provenance: formalization of a published result. Source: arXiv:2611.36704 Sec. 1.1, Complete Rectangulations are no Easier to Guard

Predicate bounding_box_contains (b : BoundingBox α) (p : α × α) : Prop asserting that for a bounding box b : BoundingBox α over a linearly ordered type α, a point p : α × α satisfies b.xmin ≤ p.1 ∧ p.1 ≤ b.xmax ∧ b.ymin ≤ p.2 ∧ p.2 ≤ b.ymax.
-/

/-- Point p lies in the closed bounding box b. -/
def bounding_box_contains {α : Type*} [LinearOrder α] (b : BoundingBox α) (p : α × α) : Prop :=
  b.xmin ≤ p.1 ∧ p.1 ≤ b.xmax ∧ b.ymin ≤ p.2 ∧ p.2 ≤ b.ymax
