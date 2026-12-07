import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ccsr_score

Topic: social_choice   Node: 94477fe60095

Provenance: helper lemma. step towards condorcet_completed_scoring_half_coalition_sharp_borda_threshold

Positional score of an alternative a under a single voter's linear order L for the scoring vector (1,t,0): 1 if exactly two alternatives are ranked below a, t if exactly one, 0 otherwise.
-/

/-- Positional score of a single ballot for the vector (1,t,0). -/
def ccsr_score {A : Type*} [Fintype A] (t : ℝ) (L : LinearOrder A) (a : A) : ℝ := letI := L
  let worse_count := (Finset.univ.filter (fun y => y < a)).card
  if worse_count = 2 then 1 else if worse_count = 1 then t else 0
