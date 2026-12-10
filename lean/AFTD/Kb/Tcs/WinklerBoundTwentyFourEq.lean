import AFTD.Prelude
import AFTD.Kb.Tcs.WinklerBound

/-!
# winkler_bound_twenty_four_eq

Topic: combinatorics   Node: 03b71a8b3702

Provenance: formalization of a published result. Source: arXiv:2612.11309 Sec. 5

Winkler's lower bound ceil(24 * (2 * 24 - 1) / 3) equals 376.
-/

/-- Winkler's lower bound formula evaluates to 376 for n = 24. -/
theorem winkler_bound_twenty_four_eq : winkler_bound 24 = 376 := rfl
