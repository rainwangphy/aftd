import AFTD.Prelude
import AFTD.Kb.Tcs.AbmDistToAbm
import AFTD.Kb.Tcs.AbmIsMonotone

/-!
# abm_max_dist_to_abm

Topic: combinatorics   Node: b24aafb3cdd6

Provenance: formalization of a published result. Source: arXiv:2612.03877 Sec. 6

The minimax distance abm_max_dist_to_abm n is the supremum sSup in ℕ of abm_dist_to_abm f over all monotone Boolean functions f : (Fin n → Bool) → Bool satisfying abm_is_monotone f.
-/

/-- The minimax distance D(n) between monotone Boolean functions and ABM functions on n variables. -/
noncomputable def abm_max_dist_to_abm (n : ℕ) : ℕ := sSup {abm_dist_to_abm f | (f : (Fin n → Bool) → Bool) (_ : abm_is_monotone f)}
