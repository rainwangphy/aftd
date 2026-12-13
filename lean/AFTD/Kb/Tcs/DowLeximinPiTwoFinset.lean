import AFTD.Prelude
import AFTD.Kb.Tcs.DowPatternRecurrenceIndex
import AFTD.Kb.Tcs.DowIsDow

/-!
# dow_leximin_pi_two_finset

Topic: combinatorics   Node: 5769c6f6a52f

Provenance: formalization of a published result. Source: arXiv:2612.00880 Conjecture 6.1

The set of all leximin double occurrence words of size n with pattern recurrence index equal to two.
-/

open scoped Classical in
/-- The set of leximin double occurrence words of size n with pattern recurrence index 2. -/
noncomputable def dow_leximin_pi_two_finset (n : ℕ) : Finset (List (Fin n)) :=
  ((Finset.univ.image (fun f : Fin (2 * n) → Fin n => List.ofFn f)).filter
    (fun w => dow_is_dow w ∧ w.dedup = List.finRange n)).filter
    (fun w => dow_pattern_recurrence_index w = 2)
