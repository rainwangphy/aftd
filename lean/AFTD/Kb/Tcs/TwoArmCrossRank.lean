import AFTD.Prelude
import AFTD.Kb.Tcs.TwoArmOffset

/-!
# two_arm_cross_rank

Topic: graphs   Node: 357d5d3226d9

Provenance: helper lemma. step towards oriented_diameter_hamiltonian_subcubic_le

Position of a chord between the arms in the order along the first arm: the number of cross-chords whose first-arm end is at or before u.
-/

/-- Rank of the cross-chord at u, counting cross-chord ends on the first arm up to and including u. -/
def two_arm_cross_rank (n : ℕ) [NeZero n] (M : Fin n → Fin n → Prop) [DecidableRel M]
    (s : Fin n) (a : ℕ) (u : Fin n) : ℕ := (Finset.univ.filter (fun w : Fin n =>
      1 ≤ two_arm_offset n s w ∧ two_arm_offset n s w ≤ a ∧
      (∃ v : Fin n, M w v ∧ a + 2 ≤ two_arm_offset n s v) ∧
      two_arm_offset n s w ≤ two_arm_offset n s u)).card
