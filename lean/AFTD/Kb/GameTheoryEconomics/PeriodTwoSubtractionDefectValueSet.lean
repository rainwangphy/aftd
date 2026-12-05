import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PeriodTwoSubtractionDefectSup
import AFTD.Kb.GameTheoryEconomics.NatSubtractionDefect
import AFTD.Kb.GameTheoryEconomics.NatSubtractionGameFamily
import AFTD.Kb.GameTheoryEconomics.LeastEventualPeriod
import AFTD.Kb.GameTheoryEconomics.LeastPreperiod
import AFTD.Kb.GameTheoryEconomics.NatSubtractionPPositions

/-!
# period_two_subtraction_defect_value_set

Topic: combinatorial_games   Node: 0b267c98e77f

Provenance: helper lemma. step towards op_3062_eventual_period_two_subtraction_least_defect_density

The set of real values |nat_subtraction_defect W S| attained by a finite nonempty subtraction set S of positive integers which is the least move set for its P-position set W, whose P-position sequence has least eventual period 2 and least preperiod at most T.
-/

open Classical in
/-- The candidate-value set whose supremum is period_two_subtraction_defect_sup T. -/
def period_two_subtraction_defect_value_set (T : ℕ) : Set ℝ := { v | ∃ S : Finset ℕ, S.Nonempty ∧ (∀ s ∈ S, 0 < s) ∧
      IsLeast (nat_subtraction_game_family {x | nat_subtraction_p_positions (S : Set ℕ) x}) (S : Set ℕ) ∧
      least_eventual_period (fun x => decide (nat_subtraction_p_positions (S : Set ℕ) x)) = 2 ∧
      least_preperiod (fun x => decide (nat_subtraction_p_positions (S : Set ℕ) x)) 2 ≤ T ∧
      v = (Set.ncard (nat_subtraction_defect {x | nat_subtraction_p_positions (S : Set ℕ) x} (S : Set ℕ)) : ℝ) }
