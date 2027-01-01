import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairLinkedStepOfGrowth
import AFTD.Kb.GameTheoryEconomics.RankPairLinkedInduction
import AFTD.Kb.GameTheoryEconomics.UnitScoreSlackHeights
import AFTD.Kb.GameTheoryEconomics.UnitBallotsOfDistinctRankSums
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable

/-!
# tournament_scores_unit_ballots_of_growth

Topic: social_choice   Node: 599dd23ef3c1

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Conditional result for the general tournament conjecture via binary X-rays. See https://math.mit.edu/~apost/papers/xray.pdf#page=9 and https://arxiv.org/abs/2608.01442 for the ordinary and fractional questions.

Let n be natural, d a monotone natural vector on Fin n realized by tournament outdegrees. Assume RankShift.Grow m for every 2≤m≤n, meaning that at fixed strictly increasing row sums with every nonempty proper prefix at least two above baseline, the largest rank reachable from zero in a pair of permutations can be increased whenever below the top. Then there exist three permutation ballots P on Fin n with P 0 the identity, for each ordered pair of distinct indices i,j some ballot places i before j, and every i has Borda score n−1+d(i).
-/

open RankShift

theorem tournament_scores_unit_ballots_of_growth (n : ℕ) (d : Fin n → ℕ)
    (hd : Monotone d) (h : tournament_degree_vector_realizable n d)
    (growth : ∀ m, 2 ≤ m → m ≤ n → Grow m) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n), P 0 = Equiv.refl _ ∧
      (∀ i j, i ≠ j → ∃ v, P v i < P v j) ∧
      ∀ i, borda_score 3 n P i = n - 1 + d i := by
  obtain ⟨H,hs,hf,step⟩ := unit_score_slack_heights n d h
  let S (i : Fin n) := d i + i.val
  have path : Path S H := by
    refine ⟨fun i j lt => ?_,hs,hf,fun i => ?_⟩
    · have := hd lt.le
      dsimp only [S]
      omega
    · have := step i
      dsimp only [S]
      omega
  obtain ⟨A,B,s⟩ := (rank_pair_linked_induction n S H path
    (fun m lo hi => rank_pair_linked_step_of_growth m lo (growth m lo hi))).1
  exact unit_ballots_of_distinct_rank_sums n d hd A B s
