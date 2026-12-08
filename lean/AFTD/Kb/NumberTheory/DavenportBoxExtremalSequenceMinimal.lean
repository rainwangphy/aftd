import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.DavenportBoxExtremalSequence
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.IntBoxExtremalSequenceCounts
import AFTD.Kb.NumberTheory.DavenportBoxExtremalSequenceProperties
import AFTD.Kb.NumberTheory.IntBoxTwo

/-!
# davenport_box_extremal_sequence_minimal

Topic: elementary_number_theory   Node: d84ea4481212

Provenance: helper lemma. Routine supporting construction for OP-197 following arXiv:2610.16562 Section2 and Corollary2. Minimality of the displayed S(m) is already checked inside the existing lower-bound proof. These helpers neither prove the upper bound nor claim a research advance.

For every natural m at least two, the displayed canonical multiset S(m) is a minimal zero-sum multiset.
-/

theorem davenport_box_extremal_sequence_minimal (m : ℕ) (hm : 2 ≤ m) :
    multiset_is_minimal_zero_sum (davenport_box_extremal_sequence m) := by exact (davenport_box_extremal_sequence_properties m hm).1
