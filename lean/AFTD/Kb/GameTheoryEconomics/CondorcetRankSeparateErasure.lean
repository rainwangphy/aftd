import AFTD.Prelude
import AFTD.Tactic.NumBounds

/-!
# condorcet_rank_separate_erasure

Topic: social_choice   Node: 96595583c42d

Provenance: helper lemma. OP-4157, IN-2670. Independent rank-gate approach to condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/shared_erasure.md. Background on opposition in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133.

Set c=8/25, e=c⁴, p=3/4, d=9/20, x=(1−c³)cp+c³(c+(1−c)c)(c+(1−c)d). Then log(e+(1−e)c) + ((1−c³)log(e+(1−e)p)+c³(1−c)log(e+(1−e)d))/(1−e) is not at most log x.
-/

theorem condorcet_rank_separate_erasure :
    let c : ℝ := 8/25
    let e := c^4
    let p : ℝ := 3/4
    let d : ℝ := 9/20
    let x := (1-c^3)*c*p+c^3*(c+(1-c)*c)*(c+(1-c)*d)
    ¬ (Real.log (e+(1-e)*c) + ((1-c^3)*Real.log (e+(1-e)*p) +
        c^3*(1-c)*Real.log (e+(1-e)*d))/(1-e) ≤ Real.log x) := by
  dsimp only
  rw [not_le]
  num_ineq
