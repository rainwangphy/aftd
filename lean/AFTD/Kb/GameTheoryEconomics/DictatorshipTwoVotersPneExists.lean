import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PluralityDictatorshipMech
import AFTD.Kb.GameTheoryEconomics.IsMetricVotingPne
import AFTD.Kb.GameTheoryEconomics.MetricSocialCost
import AFTD.Kb.GameTheoryEconomics.MetricOptSocialCost
import AFTD.Kb.GameTheoryEconomics.DictatorshipMechanism
import AFTD.Kb.GameTheoryEconomics.DictatorshipPriceOfAnarchy

/-!
# dictatorship_two_voters_pne_exists

Topic: social_choice   Node: 7b577ca72e8c

Provenance: helper lemma. arXiv:2612.38211 Theorem 3.4

For 2 voters and m > 0 candidates in a metric space S with candidate locations y : Fin m → S and voter locations x : Fin 2 → S, there exists a strategy profile s : Fin 2 → Fin m that is a pure Nash equilibrium of plurality_dictatorship_mech 2 m hm whose social cost metric_social_cost y x (plurality_dictatorship_mech 2 m hm s) is at most 3 * metric_opt_social_cost hm y x.
-/

/-- For 2 voters, Plurality+Dictatorship has a PNE with social cost at most 3 * OPT. -/
lemma dictatorship_two_voters_pne_exists {S : Type*} [MetricSpace S]
    {m : ℕ} (hm : 0 < m) (y : Fin m → S) (x : Fin 2 → S) :
    ∃ s : Fin 2 → Fin m,
      is_metric_voting_pne (plurality_dictatorship_mech 2 m hm) y x s ∧
      metric_social_cost y x (plurality_dictatorship_mech 2 m hm s) ≤
        3 * metric_opt_social_cost hm y x := by
  have h_mech : (plurality_dictatorship_mech 2 m hm) = dictatorship_mechanism (⟨0, by decide⟩ : Fin 2) := by
    ext s
    dsimp [plurality_dictatorship_mech, dictatorship_mechanism]
  rw [h_mech]
  have h_poa := dictatorship_price_of_anarchy.1 S (by decide : 0 < 2) hm ⟨0, by decide⟩ y x
  rcases h_poa.1 with ⟨s, hs⟩
  refine ⟨s, hs, ?_⟩
  have h_bound := h_poa.2 s hs
  have h_arith : (2 * ((2 : ℕ) : ℝ) - 1) = 3 := by norm_num
  rwa [h_arith] at h_bound
