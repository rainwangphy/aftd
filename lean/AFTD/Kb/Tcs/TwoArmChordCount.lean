import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# two_arm_chord_count

Topic: graphs   Node: c49d7d120111

Provenance: helper lemma. step towards oriented_diameter_hamiltonian_subcubic_le

The number of chords of M: half the number of vertices incident with a chord.
-/

/-- The number c of chords: half the number of endpoints of chords. -/
def two_arm_chord_count (n : ℕ) (M : Fin n → Fin n → Prop) [DecidableRel M] : ℕ := (Finset.univ.filter (fun u : Fin n => ∃ v : Fin n, M u v)).card / 2
