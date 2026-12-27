import AFTD.Prelude
import AFTD.Kb.Tcs.TwoArmOffset

/-!
# two_arm_cross_count

Topic: graphs   Node: 83a338fc3312

Provenance: helper lemma. step towards oriented_diameter_hamiltonian_subcubic_le

Number of chords between the two arms: positions u with offset in [1,a] that carry a chord to a position with offset ≥ a+2 (the other arm).
-/

/-- Count of chords from the first arm (offsets 1..a) to the second arm (offsets ≥ a+2). -/
def two_arm_cross_count (n : ℕ) [NeZero n] (M : Fin n → Fin n → Prop) [DecidableRel M]
    (s : Fin n) (a : ℕ) : ℕ := (Finset.univ.filter (fun u : Fin n =>
      1 ≤ two_arm_offset n s u ∧ two_arm_offset n s u ≤ a ∧
      ∃ v : Fin n, M u v ∧ a + 2 ≤ two_arm_offset n s v)).card
