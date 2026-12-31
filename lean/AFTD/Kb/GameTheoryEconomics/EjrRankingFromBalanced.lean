import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFundedOfBalanced
import AFTD.Kb.GameTheoryEconomics.EjrRankingOfFundedCores
import AFTD.Kb.GameTheoryEconomics.EjrBarrierAlternative
import AFTD.Kb.GameTheoryEconomics.EjrCampClock
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.EjrCampReduction

/-!
# ejr_ranking_from_balanced

Topic: social_choice   Node: 8689880835e4

Provenance: helper lemma. IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

For a positive number of voters and m candidates, balance of every nonempty family of ballots on these candidates implies an EJR ranking for every prefix.
-/

open EJRPaths EJRBarrier EJRCamp Finset

theorem ejr_ranking_from_balanced {n m : ℕ} (A : Fin n → Ballot m) (hn : 0 < n)
    (balance : ∀ B : Finset (Ballot m), B.Nonempty → balanced B) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k) := by
  apply ejr_ranking_of_funded_cores A hn
  intro S p F _ _ _
  exact ejr_funded_of_balanced F S p (balance _ ((card_pos.mp p).image F))
