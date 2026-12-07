import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CcsrTotal
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ccsr_is_max

Topic: social_choice   Node: 2407c87aadca

Provenance: helper lemma. step towards condorcet_completed_scoring_half_coalition_sharp_borda_threshold

a is a priority-maximal-scoring alternative: every alternative b either scores strictly below a, or ties a and is below a in the priority order.
-/

/-- The argmax predicate with priority tie-break, as a named predicate. -/
def ccsr_is_max {N A : Type*} [Fintype N] [Fintype A] (t : ℝ)
    (prio : LinearOrder A) (P : N → LinearOrder A) (a : A) : Prop := letI := prio
  ∀ b : A, ccsr_total t P b < ccsr_total t P a ∨
    (ccsr_total t P b = ccsr_total t P a ∧ b ≤ a)
