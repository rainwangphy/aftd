import AFTD.Prelude

/-!
# planar_corner_opposite_side_sequence

Topic: elementary_number_theory   Node: 447e2d7f8093

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

The planar sequence of k copies of the northeast corner, with the other vectors specified by offsets along the west and south sides of the square.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

def planar_corner_opposite_side_sequence (m k : ℕ) (S T : Multiset ℕ) : Multiset (ℤ × ℤ) :=
  replicate k ((m:ℤ),(m:ℤ)) + S.map (fun s : ℕ => (-(m:ℤ),(m:ℤ)-s)) +
    T.map (fun t : ℕ => ((m:ℤ)-t,-(m:ℤ)))
