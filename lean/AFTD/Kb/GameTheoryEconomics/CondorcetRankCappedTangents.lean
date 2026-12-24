import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankCappedPrice

/-!
# condorcet_rank_capped_tangents

Topic: social_choice   Node: 33abb55d38f9

Provenance: helper lemma. OP-4157, IN-2670. For condorcet_rank_shared_reserve in the independent attempt on condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/capped_schedule.md and the opposition problem in https://hexagonmath.org/pdf/2611.00898v1.

For either Boolean value and every nonnegative real t, the line with slope 7(.61)⁶ and root 6(.61)/7 for true or slope 6(.595)⁵ and root 5(.595)/6 for false is at most the seventh or sixth power of t, respectively.
-/

theorem condorcet_rank_capped_tangents (b : Bool) (t : ℝ) (ht : 0 ≤ t) :
    RankSlab.slope b * (t - RankSlab.root b) ≤ (if b then t^7 else t^6) := by
  cases b
  · simp only [RankSlab.slope,RankSlab.root,Bool.false_eq_true,if_false]
    let a : ℝ := 595/1000
    have pa : 0 ≤ a := by norm_num [a]
    have e : 0 ≤ (t-a)^2*(t^4+2*a*t^3+3*a^2*t^2+4*a^3*t+5*a^4) := by positivity
    unfold a at e
    linarith only [e]
  simp only [RankSlab.slope,RankSlab.root,if_true]
  let a : ℝ := 61/100
  have pa : 0 ≤ a := by norm_num [a]
  have e : 0 ≤ (t-a)^2*(t^5+2*a*t^4+3*a^2*t^3+4*a^3*t^2+5*a^4*t+6*a^5) := by positivity
  unfold a at e
  linarith only [e]
