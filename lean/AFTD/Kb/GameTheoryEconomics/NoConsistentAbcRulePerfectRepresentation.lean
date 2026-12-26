import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CounterexampleProfile
import AFTD.Kb.GameTheoryEconomics.CounterexampleCommitteeAbc
import AFTD.Kb.GameTheoryEconomics.CounterexampleCommitteeAbd
import AFTD.Kb.GameTheoryEconomics.CounterexampleVoterSetA
import AFTD.Kb.GameTheoryEconomics.CounterexampleVoterSetB
import AFTD.Kb.GameTheoryEconomics.CounterexampleVoterSetAPrime
import AFTD.Kb.GameTheoryEconomics.CounterexampleVoterSetBPrime
import AFTD.Kb.GameTheoryEconomics.SubelectoratePerfectRepresentation
import AFTD.Kb.GameTheoryEconomics.SubelectorateRuleSatisfiesPr
import AFTD.Kb.GameTheoryEconomics.IsConsistentRule
import AFTD.Kb.GameTheoryEconomics.IsValidAbcRule
import AFTD.Kb.GameTheoryEconomics.PerfectRepresentationSixForcedCommittee
import AFTD.Kb.GameTheoryEconomics.PerfectRepresentationUnionSingleton

/-!
# no_consistent_abc_rule_perfect_representation

Topic: social_choice   Node: c7c0309e891f

Provenance: formalization of a published result. Source: arXiv:2612.37812, Theorem 5.17 (perfect representation), restricted to the subelectorates of the witness in Proof 5.18. The ballots of voters 7 and 10 follow the assignments in Proof 5.18.

There is no rule R from a finite subset of the twelve voters (Fin 12) and a natural committee size to a finite set of committees on the four candidates (each committee a Finset (Fin 4)) for which is_valid_abc_rule R, is_consistent_rule R and subelectorate_rule_satisfies_pr R counterexample_profile all hold. Thus even on the subelectorates of this fixed approval profile, no valid ABC rule is both consistent and perfectly representative.
-/

theorem no_consistent_abc_rule_perfect_representation :
    ¬ ∃ R : Finset (Fin 12) → ℕ → Finset (Finset (Fin 4)),
      is_valid_abc_rule R ∧ is_consistent_rule R ∧
      subelectorate_rule_satisfies_pr R counterexample_profile := by
  rintro ⟨R, valid, cons, pr⟩
  have combine := perfect_representation_union_singleton counterexample_profile R valid cons pr
  have h0 := combine counterexample_voter_set_a counterexample_voter_set_b
    counterexample_committee_abc (by decide)
    (perfect_representation_six_forced_committee counterexample_profile
      counterexample_voter_set_a counterexample_committee_abc 0 1 2 0 1 6 3 (by decide)
      ⟨by decide, ![0,0,0,1,1,1,2,1,2,0,2,2], by decide, by decide⟩)
    (perfect_representation_six_forced_committee counterexample_profile
      counterexample_voter_set_b counterexample_committee_abc 1 0 2 4 5 8 2 (by decide)
      ⟨by decide, ![0,0,0,1,1,1,2,1,2,0,2,2], by decide, by decide⟩)
  have h2 := combine counterexample_voter_set_a_prime counterexample_voter_set_b_prime
    counterexample_committee_abd (by decide)
    (perfect_representation_six_forced_committee counterexample_profile
      counterexample_voter_set_a_prime counterexample_committee_abd 0 1 3 0 1 9 3 (by decide)
      ⟨by decide, ![0,0,0,1,1,1,0,3,1,3,3,3], by decide, by decide⟩)
    (perfect_representation_six_forced_committee counterexample_profile
      counterexample_voter_set_b_prime counterexample_committee_abd 1 0 3 4 5 7 2 (by decide)
      ⟨by decide, ![0,0,0,1,1,1,0,3,1,3,3,3], by decide, by decide⟩)
  have same : counterexample_voter_set_a ∪ counterexample_voter_set_b =
      counterexample_voter_set_a_prime ∪ counterexample_voter_set_b_prime := by decide
  rw [same, h2] at h0
  exact (by decide : ({counterexample_committee_abd} : Finset (Finset (Fin 4))) ≠
      {counterexample_committee_abc}) h0
