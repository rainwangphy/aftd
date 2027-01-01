import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairAnchoredTransfer
import AFTD.Kb.GameTheoryEconomics.UnitBallotsOfDistinctRankSums
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# tournament_scores_unit_ballots_anchored_lift

Topic: social_choice   Node: bcad18d1dde8

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. A sufficient lifting condition on a precursor to a binary X-ray.

For nondecreasing scores d, suppose the sums d(i)+i perturbed by adding t at x and subtracting t at y admit two permutations with zero at y in the first and n−1 at x in the second, where t is at most two. There exist three ballots with first ballot the identity, all comparisons split, and Borda totals n−1+d(i).
-/

theorem tournament_scores_unit_ballots_anchored_lift (n : ℕ) (d : Fin n → ℕ) (hd : Monotone d)
    (x y : Fin n) (A B : Equiv.Perm (Fin n)) (t : ℕ) (ht : t ≤ 2)
    (hi : (B x).val+1 = n) (lo : (A y).val = 0)
    (s : ∀ i, (A i).val + (B i).val + (if i = y then t else 0) =
         d i + i.val + (if i = x then t else 0)) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n), P 0 = Equiv.refl _ ∧
      (∀ i j, i ≠ j → ∃ v, P v i < P v j) ∧
      ∀ i, borda_score 3 n P i = n - 1 + d i := by
  obtain ⟨C,D,h⟩ := rank_pair_anchored_transfer n A B x y hi lo t ht
  exact unit_ballots_of_distinct_rank_sums n d hd C D fun i => by
    have := h i
    have := s i
    omega
