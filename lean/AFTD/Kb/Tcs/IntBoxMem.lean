import AFTD.Prelude
import AFTD.Kb.Tcs.IntBox

/-!
# int_box_mem

Topic: graphs   Node: 378828bb8488

Provenance: formalization of a published result. Source: arXiv:2611.36548 Section 2

A point x in ℤ^k lies in an integer box B if each coordinate x i satisfies B.lo i ≤ x i and x i ≤ B.hi i.
-/

/-- Membership of a point in an integer box. -/
def int_box_mem {k : ℕ} (B : IntBox k) (x : Fin k → ℤ) : Prop := ∀ i : Fin k, B.lo i ≤ x i ∧ x i ≤ B.hi i
