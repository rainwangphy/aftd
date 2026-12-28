import AFTD.Prelude
import AFTD.Kb.Tcs.BernoulliWordProb
import AFTD.Kb.Tcs.IsFirstHit

/-!
# pattern_race_prob

Topic: combinatorics   Node: 8ba541f214bc

Provenance: formalization of a published result. Source: scout/2612-33153-which-coins-admit-cyclic-races.md:107

The winning probability W_p(u, v) in an independent pattern race with coin bias p: the infinite sum over step t of the probability that word u has its first occurrence at t times the probability that word v has not occurred by t plus half the probability that word v also has its first occurrence at t.
-/

open Classical in
/-- The winning probability W_p(u, v) in an independent pattern race with coin bias p. -/
noncomputable def pattern_race_prob (p : ℝ) (u v : List Bool) : ℝ :=
  ∑' t : ℕ,
    (∑ f : Fin t → Bool, if is_first_hit u (List.ofFn f) then bernoulli_word_prob p (List.ofFn f) else 0) *
    ((∑ f : Fin t → Bool, if ¬ (v <:+: List.ofFn f) then bernoulli_word_prob p (List.ofFn f) else 0) +
      (1 / 2 : ℝ) * (∑ f : Fin t → Bool, if is_first_hit v (List.ofFn f) then bernoulli_word_prob p (List.ofFn f) else 0))
