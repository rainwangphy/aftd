import AFTD.Prelude
import AFTD.Kb.Tcs.StarTupleS
import AFTD.Kb.Tcs.StarTupleH

/-!
# star_deletion_number

Topic: combinatorics   Node: 3c91ef3f70fe

Provenance: formalization of a published result. Source: arXiv:2612.04750, Theorem 2.1

The edge-deletion number D(A) for a star tuple with leaf counts t is (S+2)/2 if h = 0, h/2 if h > 0 is even, and (S+2+h)/2 if h is odd, where S is star_tuple_S t and h is star_tuple_h t.
-/

/-- The Ramsey edge-deletion number D(A) for a tuple of stars A. -/
def star_deletion_number {p : ℕ} (t : Fin p → ℕ) : ℕ :=
  let S := star_tuple_S t
  let h := star_tuple_h t
  if h = 0 then (S + 2) / 2
  else if h % 2 = 0 then h / 2
  else (S + 2 + h) / 2
