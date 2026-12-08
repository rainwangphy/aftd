import AFTD.Prelude

/-!
# corner_opposite_offset_family

Topic: elementary_number_theory   Node: 3ae12aa66f82

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

The corner and the four sites offset by one or q on the two opposite sides of an integer square under independent coordinate reflections.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

def corner_opposite_offset_family (m q e f : ℤ) (p : ℤ×ℤ) : Prop :=
  p = (e*m,f*m) ∨ (p.1 = -e*m ∧ (p.2 = f*(m-1) ∨ p.2 = f*(m-q))) ∨
    (p.2 = -f*m ∧ (p.1 = e*(m-1) ∨ p.1 = e*(m-q)))
