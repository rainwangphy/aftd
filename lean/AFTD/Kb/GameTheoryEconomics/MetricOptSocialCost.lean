import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MetricSocialCost

/-!
# metric_opt_social_cost

Topic: social_choice   Node: 5207840981ee

Provenance: formalization of a published result. Source: arXiv:2612.38211 Section 2

For natural numbers n and m with a proof hm : 0 < m, a metric space S, candidate locations y : Fin m → S, and voter locations x : Fin n → S, the optimal social cost metric_opt_social_cost hm y x is the minimum over all candidates c : Fin m of the social cost metric_social_cost y x c, defined as the minimum element of the nonempty image finset of metric_social_cost y x on Finset.univ.
-/

/-- Optimal social cost among candidates Fin m with locations y and voter locations x. -/
noncomputable def metric_opt_social_cost {S : Type*} [MetricSpace S] {n m : ℕ}
    (hm : 0 < m) (y : Fin m → S) (x : Fin n → S) : ℝ :=
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  (Finset.image (metric_social_cost y x) Finset.univ).min'
    (Finset.univ_nonempty.image (metric_social_cost y x))
