import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitBallotsOfDistinctRankSums
import AFTD.Kb.GameTheoryEconomics.RankPairCycleTransfer
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# tournament_scores_unit_ballots_cycle_lift

Topic: social_choice   Node: db473fea5b27

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Individual lifting step under the relative permutation cycle condition.

Let d be nondecreasing on n candidates. Suppose d(i) plus the index i, changed by adding one at x and subtracting one at y for distinct x,y, is the sum of two permutations whose relative permutation has x,y in the same cycle. Then three ballots with first ballot the identity split every comparison and have Borda totals n−1+d(i).
-/

theorem tournament_scores_unit_ballots_cycle_lift (n : ℕ) (d : Fin n → ℕ) (hd : Monotone d)
    (x y : Fin n) (xy : x ≠ y) (A B : Equiv.Perm (Fin n))
    (s : ∀ i, (A i).val + (B i).val + (if i = y then 1 else 0) =
         d i + i.val + (if i = x then 1 else 0))
    (path : ∃ k : ℕ, (fun i => B.symm (A i))^[k] y = x) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n), P 0 = Equiv.refl _ ∧
      (∀ i j, i ≠ j → ∃ v, P v i < P v j) ∧
      ∀ i, borda_score 3 n P i = n - 1 + d i := by
  obtain ⟨C,D,h⟩ := rank_pair_cycle_transfer n A B x y xy path
  exact unit_ballots_of_distinct_rank_sums n d hd C D fun i => by
    have := h i
    have := s i
    omega
