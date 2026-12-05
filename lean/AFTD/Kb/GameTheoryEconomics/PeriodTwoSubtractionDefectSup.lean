import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NatSubtractionDefect
import AFTD.Kb.GameTheoryEconomics.NatSubtractionPPositions
import AFTD.Kb.GameTheoryEconomics.NatSubtractionGameFamily
import AFTD.Kb.GameTheoryEconomics.LeastEventualPeriod
import AFTD.Kb.GameTheoryEconomics.LeastPreperiod

/-!
# period_two_subtraction_defect_sup

Topic: combinatorial_games   Node: 4d995f083a1a

Provenance: formalization of a published result. Source: knowledgebase OP-3062

For a natural number T : ℕ, period_two_subtraction_defect_sup T is the supremum in ℝ (via sSup) of the set of real numbers (Set.ncard (nat_subtraction_defect {x : ℕ | nat_subtraction_p_positions (S : Set ℕ) x} (S : Set ℕ)) : ℝ) taken over all finite sets S : Finset ℕ such that S is nonempty, every s ∈ S is strictly positive (0 < s), (S : Set ℕ) is the least element under inclusion of nat_subtraction_game_family {x : ℕ | nat_subtraction_p_positions (S : Set ℕ) x}, the least eventual period of the boolean sequence fun x => decide (nat_subtraction_p_positions (S : Set ℕ) x) equals 2, and the least preperiod of fun x => decide (nat_subtraction_p_positions (S : Set ℕ) x) with period 2 is at most T.
-/

/-- Supremum of the defect cardinality |D(W,S)| over all finite least subtraction sets S with preperiod at most T and minimal eventual period 2. -/
noncomputable def period_two_subtraction_defect_sup (T : ℕ) : ℝ := open Classical in
  sSup { (Set.ncard (nat_subtraction_defect {x | nat_subtraction_p_positions (S : Set ℕ) x} (S : Set ℕ)) : ℝ) |
    (S : Finset ℕ) (_ : S.Nonempty) (_ : ∀ s ∈ S, 0 < s)
    (_ : IsLeast (nat_subtraction_game_family {x | nat_subtraction_p_positions (S : Set ℕ) x}) (S : Set ℕ))
    (_ : least_eventual_period (fun x => decide (nat_subtraction_p_positions (S : Set ℕ) x)) = 2)
    (_ : least_preperiod (fun x => decide (nat_subtraction_p_positions (S : Set ℕ) x)) 2 ≤ T) }
