import AFTD.Prelude
import AFTD.Kb.Tcs.TwoArmXarm
import AFTD.Kb.Tcs.TwoArmOffset

/-!
# two_arm_xcross

Topic: graphs   Node: 5f57ad5c855d

Provenance: helper lemma. step towards oriented_diameter_hamiltonian_subcubic_le

Vertices of the first arm that are the first-arm end of a chord between the two arms.
-/

/-- First-arm ends of chords to the second arm. -/
def two_arm_xcross (n : ℕ) [NeZero n] (M : Fin n → Fin n → Prop) [DecidableRel M]
    (s : Fin n) (a : ℕ) : Finset (Fin n) := (two_arm_xarm n s a).filter (fun u : Fin n => ∃ v : Fin n, M u v ∧ a + 2 ≤ two_arm_offset n s v)
