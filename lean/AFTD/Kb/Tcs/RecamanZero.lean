import AFTD.Prelude
import AFTD.Kb.Tcs.Recaman

/-!
# recaman_zero

Topic: combinatorics   Node: 473c73d8f3a9

Provenance: helper lemma. arXiv:2612.03291 §1.1

The sequence starts with a(0) = 0.
-/

/-- Sanity check: the initial value of the sequence is 0. -/
theorem recaman_zero : recaman 0 = 0 := rfl
