import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFundedOfBalanced
import AFTD.Kb.GameTheoryEconomics.EjrRankingOfFundedCores
import AFTD.Kb.GameTheoryEconomics.EjrBarrierAlternative

/-!
# ejr_pair_from_balanced

Topic: social_choice   Node: 3b0c49d04c97

Provenance: helper lemma. IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

Take a nonempty subelectorate where each candidate is approved by at most two different ballot types. Balance for all nonempty families of ballots on these candidates with at most two distinct ballots per candidate implies a funded plan.
-/

open EJRPaths EJRBarrier EJRCamp Finset

theorem ejr_pair_from_balanced {n m : ℕ} (S : Finset (Fin n)) (pos : 0 < S.card)
    (A : Fin n → Ballot m)
    (pairs : ∀ c : Fin m, ((S.filter fun i => c ∈ A i).image A).card ≤ 2)
    (balance : ∀ B : Finset (Ballot m), B.Nonempty →
      (∀ c : Fin m, (B.filter fun V => c ∈ V).card ≤ 2) → balanced B) :
    funded A S := by
  apply ejr_funded_of_balanced A S pos
  apply balance _ ((card_pos.mp pos).image A)
  intro c
  apply le_trans _ (pairs c)
  apply card_le_card
  intro V h
  obtain ⟨mem,inc⟩ := mem_filter.mp h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,inc⟩)
