import AFTD.Prelude

/-!
# op_4147_partial_dilation_unit_odd

Topic: combinatorics   Node: dd7529a1374e

Provenance: helper lemma. knowledgebase

For every odd natural number q, the dilation factor 2 is a unit in the ring ZMod (q^2 + q + 1).
-/

/-- The dilation factor a = 2 is invertible in ZMod (q^2 + q + 1) for every odd order q. -/
theorem op_4147_partial_dilation_unit_odd (q : ℕ) (hq : Odd q) :
    IsUnit ((2 : ℕ) : ZMod (q ^ 2 + q + 1)) := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_two_left]
  obtain ⟨k, rfl⟩ := hq
  exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
