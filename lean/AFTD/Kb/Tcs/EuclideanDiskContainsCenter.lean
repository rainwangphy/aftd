import AFTD.Prelude
import AFTD.Kb.Tcs.EuclideanDisk
import AFTD.Kb.Tcs.EuclideanDiskHits

/-!
# euclidean_disk_contains_center

Topic: online_algorithms   Node: 34f346801e6a

Provenance: helper lemma. arXiv:2611.31034, Section 1

Every closed Euclidean disk with non-negative radius contains its center point.
-/

/-- A Euclidean disk of non-negative radius contains its own center. -/
theorem euclidean_disk_contains_center (D : EuclideanDisk) (h : 0 ≤ D.radius) :
    euclidean_disk_hits D.center D := by
  dsimp [euclidean_disk_hits]
  rw [dist_self]
  exact h
