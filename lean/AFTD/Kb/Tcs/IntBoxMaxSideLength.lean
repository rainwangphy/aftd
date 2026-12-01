import AFTD.Prelude
import AFTD.Kb.Tcs.IntBox

/-!
# int_box_max_side_length

Topic: graphs   Node: ea02e00038a2

Provenance: formalization of a published result. Source: arXiv:2611.36548 Section 2

For a positive dimension k (with NeZero k) and an integer box B : IntBox k in ℤ^k, the maximum side length int_box_max_side_length B is the integer maximum over all coordinates i : Fin k of the coordinate side length B.hi i - B.lo i + 1.
-/

/-- The maximum side length L of an integer box B in positive dimension k. -/
noncomputable def int_box_max_side_length {k : ℕ} [NeZero k] (B : IntBox k) : ℤ := Finset.univ.sup' Finset.univ_nonempty (fun i => B.hi i - B.lo i + 1)
