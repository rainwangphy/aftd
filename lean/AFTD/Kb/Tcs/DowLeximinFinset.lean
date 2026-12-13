import AFTD.Prelude
import AFTD.Kb.Tcs.DowIsDow

/-!
# dow_leximin_finset

Topic: combinatorics   Node: 0378e7d8ceb7

Provenance: helper lemma. step towards dow_leximin_pi_two_cubic_formula

The canonical (leximin) double occurrence words of size n: words of length 2n over Fin n that are double occurrence words whose dedup is List.finRange n, i.e. whose letters last occur in increasing order.
-/

open scoped Classical in
/-- Base set of canonical leximin DOWs of size n, before filtering on the pattern recurrence index; definitionally the pre-image inside dow_leximin_pi_two_finset. -/
noncomputable def dow_leximin_finset (n : Nat) : Finset (List (Fin n)) :=
  ((Finset.univ.image (fun f : Fin (2 * n) → Fin n => List.ofFn f)).filter
    (fun w => dow_is_dow w ∧ w.dedup = List.finRange n))
