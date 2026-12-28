import AFTD.Prelude
import AFTD.Kb.Tcs.TwoArmXarm

/-!
# two_arm_xfree

Topic: graphs   Node: 4b6fac146de5

Provenance: helper lemma. step towards oriented_diameter_hamiltonian_subcubic_le

Vertices of the first arm that are incident with no chord at all (i.e. degree-two vertices of the graph on that arm).
-/

/-- First-arm vertices incident with no chord: the degree-two vertices of the arm. -/
def two_arm_xfree (n : ℕ) [NeZero n] (M : Fin n → Fin n → Prop) [DecidableRel M]
    (s : Fin n) (a : ℕ) : Finset (Fin n) := (two_arm_xarm n s a).filter (fun u : Fin n => ¬ ∃ v : Fin n, M u v)
