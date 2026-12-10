import AFTD.Prelude
import AFTD.Kb.Tcs.WinklerBound

/-!
# winkler_bound_two_eq

Topic: combinatorics   Node: ce139d7c7d6c

Provenance: formalization of a published result. Source: arXiv:2612.11309 Thm. 3

Winkler's lower bound ceil(2 * (2 * 2 - 1) / 3) equals 2.
-/

/-- Winkler's lower bound formula evaluates to 2 for n = 2. -/
theorem winkler_bound_two_eq : winkler_bound 2 = 2 := rfl
