import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsIndependenceSystem
import AFTD.Kb.GameTheoryEconomics.IsMaxCardExtensionSelector
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentPrefix
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentPrefixIndependentSubset

/-!
# greedy_by_agent_prefix_filter_owner

Topic: mechanism_design   Node: 2342a0546026

Provenance: helper lemma. Helper for arXiv:2612.01278, Proposition 4.2 (GreedyByAgent, Algorithm 2).

The items of agent a in the set selected after m > a agents are exactly the set picked at step a.
-/

theorem greedy_by_agent_prefix_filter_owner {U : Type*} [DecidableEq U] {n : ℕ}
    (Indep : Finset U → Prop) (hI : is_independence_system Indep)
    (pick : Finset U → Finset U → Finset U) (hp : is_max_card_extension_selector Indep pick)
    (owner : U → Fin n) (E : Finset U) (a : Fin n) (m : ℕ) (hm : (a : ℕ) < m) :
    (greedy_by_agent_prefix pick owner E m).filter (fun e => owner e = a) =
      pick (greedy_by_agent_prefix pick owner E a) (E.filter (fun e => (owner e : ℕ) = a)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hpre := greedy_by_agent_prefix_independent_subset Indep hI pick hp owner E
    simp only [greedy_by_agent_prefix, Finset.filter_union]
    rcases Nat.lt_or_ge (a : ℕ) m with h' | h'
    · rw [ih h']
      have : (pick (greedy_by_agent_prefix pick owner E m)
          (E.filter (fun e => (owner e : ℕ) = m))).filter (fun e => owner e = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hea
        have := (Finset.mem_filter.1 ((hp _ (E.filter (fun e => (owner e : ℕ) = m))
          (hpre m).1).1 he)).2
        rw [hea] at this; omega
      rw [this, Finset.union_empty]
    · have hma : m = (a : ℕ) := by omega
      subst hma
      have h1 : (greedy_by_agent_prefix pick owner E (a : ℕ)).filter (fun e => owner e = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hea
        have := (hpre (a : ℕ)).2.2 e he
        rw [hea] at this; omega
      rw [h1, Finset.empty_union]
      apply Finset.filter_true_of_mem
      intro e he
      have := (Finset.mem_filter.1 ((hp _ (E.filter (fun e => (owner e : ℕ) = (a : ℕ)))
        (hpre (a : ℕ)).1).1 he)).2
      exact Fin.ext this
