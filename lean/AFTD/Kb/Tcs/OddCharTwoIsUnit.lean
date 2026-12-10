import AFTD.Prelude

/-!
# odd_char_two_isUnit

Topic: information   Node: 48578af3aff4

Provenance: helper lemma. arXiv:2612.11326

In any commutative ring of odd characteristic, 2 is a unit.
-/

/-- In a commutative ring of odd characteristic, 2 is invertible. -/
theorem odd_char_two_isUnit {R : Type*} [CommRing R] (h_odd : Odd (ringChar R)) :
    IsUnit (2 : R) := by
  rcases h_odd with ⟨k, hk⟩
  rw [isUnit_iff_dvd_one]
  use -(k : R)
  have h : (ringChar R : R) = 0 := ringChar.Nat.cast_ringChar
  rw [hk] at h
  push_cast at h
  linear_combination h
