import AFTD.Prelude
import AFTD.Kb.Tcs.TwoArmOffset

/-!
# two_arm_cross_after

Topic: graphs   Node: c68e4988e302

Provenance: helper lemma. step towards oriented_diameter_hamiltonian_subcubic_le

The number c_{>p} of chords from the first arm to the second arm whose first-arm end has offset strictly greater than p.
-/

/-- Number of cross-chord ends on the first arm strictly after offset p. -/
def two_arm_cross_after (n : ℕ) [NeZero n] (M : Fin n → Fin n → Prop) [DecidableRel M]
    (s : Fin n) (a p : ℕ) : ℕ := (Finset.univ.filter (fun w : Fin n =>
      1 ≤ two_arm_offset n s w ∧ two_arm_offset n s w ≤ a ∧
      (∃ v : Fin n, M w v ∧ a + 2 ≤ two_arm_offset n s v) ∧
      p < two_arm_offset n s w)).card
