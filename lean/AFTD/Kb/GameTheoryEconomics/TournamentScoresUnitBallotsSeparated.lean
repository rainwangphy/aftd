import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairExcursionsTwo
import AFTD.Kb.GameTheoryEconomics.UnitScoreSlackHeights
import AFTD.Kb.GameTheoryEconomics.UnitBallotsOfDistinctRankSums
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# tournament_scores_unit_ballots_separated

Topic: social_choice   Node: a9306acb3237

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. For the binary X-ray problem see https://math.mit.edu/~apost/papers/xray.pdf#page=9 and arXiv:2608.01442 Theorem 1.7 (fractional realization). Tournament application of rank_pair_excursions_two. For the previous one-sided split-ballot theorem see https://rainwangphy.github.io/aftd-platform/blog/2027-01-01-op-3476/.

Let d be nondecreasing tournament outdegrees indexed from zero. Suppose no deviation d(i)−i at least three precedes one at most minus three. Then three ballots with the identity as first ballot split every comparison and achieve Borda totals n−1+d(i). Large deviations of both signs are permitted.
-/

theorem tournament_scores_unit_ballots_separated (n : ℕ) (d : Fin n → ℕ)
    (hd : Monotone d) (h : tournament_degree_vector_realizable n d)
    (sep : ∀ i j : Fin n, i < j → d i ≤ i.val+2 ∨ j.val ≤ d j+2) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n), P 0 = Equiv.refl _ ∧
      (∀ i j, i ≠ j → ∃ v, P v i < P v j) ∧
      ∀ i, borda_score 3 n P i = n - 1 + d i := by
  obtain ⟨H,hs,hf,step⟩ := unit_score_slack_heights n d h
  have good : ∀ l u k : ℕ, l+2 ≤ u → u ≤ n → H l ≤ k → H u ≤ k →
      (∀ j, l < j → j < u → k < H j) → H (l+1) ≤ k+2 ∨ H (u-1) ≤ k+2 := by
    intro l u k lu un hl hu _
    let i : Fin n := ⟨l,by omega⟩
    let j : Fin n := ⟨u-1,by omega⟩
    have a := step i
    have b := step j
    have p : i.val = l := rfl
    have q : j.val = u-1 := rfl
    rw [p] at a
    rw [q,show u-1+1 = u by omega] at b
    rcases sep i j (by omega) with t|t <;> omega
  obtain ⟨A,B,s⟩ := rank_pair_excursions_two n H hs hf good
  exact unit_ballots_of_distinct_rank_sums n d hd A B fun i => by
    have := s i
    have := step i
    omega
