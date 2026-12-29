import AFTD.Prelude
import AFTD.Kb.Tcs.IsFirstHit
import AFTD.Kb.Tcs.BernoulliWordProb

/-!
# pattern_race_prob_term

Topic: combinatorics   Node: 133e1cd2a802

Provenance: helper lemma. step towards op_4202_regular_tournament_five_realizability

The t-th summand of the independent pattern race probability W_p(u,v): the probability that u has its first hit exactly at step t, multiplied by (probability that v has not occurred by t, plus half the probability that v also has its first hit exactly at t).
-/

open Classical in
/-- The t-th summand of the series defining pattern_race_prob p u v. -/
noncomputable def pattern_race_prob_term (p : ℝ) (u v : List Bool) (t : ℕ) : ℝ := (∑ f : Fin t → Bool, if is_first_hit u (List.ofFn f) then bernoulli_word_prob p (List.ofFn f) else 0) *
    ((∑ f : Fin t → Bool, if ¬ (v <:+: List.ofFn f) then bernoulli_word_prob p (List.ofFn f) else 0) +
      (1 / 2 : ℝ) * (∑ f : Fin t → Bool, if is_first_hit v (List.ofFn f) then bernoulli_word_prob p (List.ofFn f) else 0))
