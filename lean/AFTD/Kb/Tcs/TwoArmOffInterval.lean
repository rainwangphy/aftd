import AFTD.Prelude
import AFTD.Kb.Tcs.TwoArmXfree
import AFTD.Kb.Tcs.TwoArmXcross
import AFTD.Kb.Tcs.TwoArmOffset

/-!
# two_arm_off_interval

Topic: graphs   Node: cc53e85a36c5

Provenance: helper lemma. step towards oriented_diameter_hamiltonian_subcubic_le

The number j of vertices on the first arm outside the index interval [p,q] that are either degree-two (no chord) or are the first-arm end of a chord to the other arm.
-/

/-- Count of first-arm vertices outside [p,q] that are incident with no chord or with a chord to the other arm (the paper's j). -/
def two_arm_off_interval (n : ℕ) [NeZero n] (M : Fin n → Fin n → Prop) [DecidableRel M]
    (s : Fin n) (a p q : ℕ) : ℕ := ((two_arm_xfree n M s a ∪ two_arm_xcross n M s a).filter
      (fun u : Fin n => two_arm_offset n s u < p ∨ q < two_arm_offset n s u)).card
