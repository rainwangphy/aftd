import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsIndependenceSystem
import AFTD.Kb.GameTheoryEconomics.IsMaxCardExtensionSelector
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentPrefix
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentPrefixIndependentSubset
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentPrefixFilterOwner
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentPrefixEqOfDeviation

/-!
# greedy_by_agent_strategyproof

Topic: mechanism_design   Node: cce1c5de6218

Provenance: helper lemma. Helper for arXiv:2612.01278, Proposition 4.2 (GreedyByAgent, Algorithm 2).

Strategyproofness part of Proposition 4.2: hiding items never increases the number of the agent's own selected items.
-/

theorem greedy_by_agent_strategyproof {U : Type*} [DecidableEq U] {n : ℕ}
    (Indep : Finset U → Prop) (hI : is_independence_system Indep)
    (pick : Finset U → Finset U → Finset U) (hp : is_max_card_extension_selector Indep pick)
    (owner : U → Fin n) (E E' : Finset U) (a : Fin n)
    (hE : E' ⊆ E) (hdev : ∀ e ∈ E \ E', owner e = a) :
    ((greedy_by_agent_prefix pick owner E' n).filter (fun e => owner e = a)).card ≤
      ((greedy_by_agent_prefix pick owner E n).filter (fun e => owner e = a)).card := by
  rw [greedy_by_agent_prefix_filter_owner Indep hI pick hp owner E a n a.2,
    greedy_by_agent_prefix_filter_owner Indep hI pick hp owner E' a n a.2,
    greedy_by_agent_prefix_eq_of_deviation pick owner E E' a hE hdev (a : ℕ) le_rfl]
  have hpre := (greedy_by_agent_prefix_independent_subset Indep hI pick hp owner E (a : ℕ)).1
  obtain ⟨h1, h2, -⟩ := hp (greedy_by_agent_prefix pick owner E (a : ℕ))
    (E'.filter (fun e => (owner e : ℕ) = (a : ℕ))) hpre
  exact (hp (greedy_by_agent_prefix pick owner E (a : ℕ))
    (E.filter (fun e => (owner e : ℕ) = (a : ℕ))) hpre).2.2 _
    (h1.trans (Finset.filter_subset_filter _ hE)) h2
