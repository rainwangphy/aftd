import AFTD.Prelude
import AFTD.Kb.Tcs.TwoArmChordCount
import AFTD.Kb.Tcs.TwoArmXfree

/-!
# two_arm_x_A

Topic: graphs   Node: d4dd7abd48f8

Provenance: helper lemma. step towards oriented_diameter_hamiltonian_subcubic_le

The paper's arm bound A = (3m + c + r)/4 where m is the number of internal vertices of the arm, c the total number of chords and r the number of degree-two vertices on the arm.
-/

/-- The arm bound A = (3a + c + r)/4 of equation (3.1) in the proof of Theorem 1.2. -/
def two_arm_x_A (n : ℕ) [NeZero n] (M : Fin n → Fin n → Prop) [DecidableRel M]
    (s : Fin n) (a : ℕ) : ℕ := (3 * a + two_arm_chord_count n M + (two_arm_xfree n M s a).card) / 4
