import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLayoutRateLower

/-!
# not_ulam_absolute_layout_bound

Topic: combinatorics   Node: 98986de77054

Provenance: original. Related work: IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/layout-3959.md

There does not exist a natural number C such that for every natural t at least three the predicate ULayoutRate t C holds. It expresses that some choice of t marks has at most C+1 times the cardinality deficit in missing layouts, for all ambient sizes and all t-sharing permutation families.
-/

theorem not_ulam_absolute_layout_bound :
    ¬ (∃ C : ℕ, ∀ t : ℕ, 3 ≤ t → ULayoutRate t C) := by
  rintro ⟨C,h⟩
  have := ulam_layout_rate_lower (C+4) C (by omega) (h (C+4) (by omega))
  omega
