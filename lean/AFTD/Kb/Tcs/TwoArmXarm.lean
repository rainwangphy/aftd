import AFTD.Prelude
import AFTD.Kb.Tcs.TwoArmOffset

/-!
# two_arm_xarm

Topic: graphs   Node: 6707245c35f5

Provenance: helper lemma. step towards oriented_diameter_hamiltonian_subcubic_le

The internal vertices of the first arm: positions whose offset from s lies in [1,a].
-/

/-- Internal vertices of the first arm: offsets 1..a from s. -/
def two_arm_xarm (n : ℕ) [NeZero n] (s : Fin n) (a : ℕ) : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => 1 ≤ two_arm_offset n s u ∧ two_arm_offset n s u ≤ a)
