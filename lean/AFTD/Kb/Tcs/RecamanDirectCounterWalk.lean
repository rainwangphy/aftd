import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanDirectCounterU
import AFTD.Kb.Tcs.FiniteWalk

/-!
# recaman_direct_counter_walk

Topic: combinatorics   Node: 98161ce92fda

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §7; explicit counterexample to a proposed matching shortcut.

The explicit sequence is a finite sign walk.
-/

theorem recaman_direct_counter_walk : finite_walk 75 recaman_direct_counter_u := by
  intro i
  fin_cases i <;> decide
