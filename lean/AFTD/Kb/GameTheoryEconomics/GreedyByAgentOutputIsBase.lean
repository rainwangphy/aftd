import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsIndependenceSystem
import AFTD.Kb.GameTheoryEconomics.IsMaxCardExtensionSelector
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentPrefix
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentPrefixIndependentSubset
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentPrefixMono

/-!
# greedy_by_agent_output_is_base

Topic: mechanism_design   Node: aca958c3fbd1

Provenance: helper lemma. Helper for arXiv:2612.01278, Proposition 4.2 (GreedyByAgent, Algorithm 2).

The output of GreedyByAgent is a base (inclusion-maximal independent subset) of E.
-/

theorem greedy_by_agent_output_is_base {U : Type*} [DecidableEq U] {n : ℕ}
    (Indep : Finset U → Prop) (hI : is_independence_system Indep)
    (pick : Finset U → Finset U → Finset U) (hp : is_max_card_extension_selector Indep pick)
    (owner : U → Fin n) (E : Finset U) :
    greedy_by_agent_prefix pick owner E n ⊆ E ∧ Indep (greedy_by_agent_prefix pick owner E n) ∧
      ∀ B' : Finset U, B' ⊆ E → Indep B' → greedy_by_agent_prefix pick owner E n ⊆ B' →
        B' = greedy_by_agent_prefix pick owner E n := by
  have hpre := greedy_by_agent_prefix_independent_subset Indep hI pick hp owner E
  refine ⟨(hpre n).2.1, (hpre n).1, ?_⟩
  intro B' hB'E hB' hsub
  by_contra hne
  have hnot : ¬ B' ⊆ greedy_by_agent_prefix pick owner E n :=
    fun h => hne (Finset.Subset.antisymm h hsub)
  obtain ⟨e, heB, heP⟩ := Finset.not_subset.1 hnot
  set a : Fin n := owner e with ha
  obtain ⟨h1, h2, h3⟩ := hp (greedy_by_agent_prefix pick owner E (a : ℕ))
    (E.filter (fun e => (owner e : ℕ) = (a : ℕ))) (hpre (a : ℕ)).1
  have hstep : greedy_by_agent_prefix pick owner E ((a : ℕ) + 1) ⊆
      greedy_by_agent_prefix pick owner E n :=
    greedy_by_agent_prefix_mono pick owner E _ _ a.2
  have hpick : pick (greedy_by_agent_prefix pick owner E (a : ℕ))
      (E.filter (fun e => (owner e : ℕ) = (a : ℕ))) ⊆ greedy_by_agent_prefix pick owner E n :=
    Finset.Subset.trans (by simp only [greedy_by_agent_prefix]; exact Finset.subset_union_right)
      hstep
  have hprefix : greedy_by_agent_prefix pick owner E (a : ℕ) ⊆
      greedy_by_agent_prefix pick owner E n :=
    greedy_by_agent_prefix_mono pick owner E _ _ a.2.le
  have henot : e ∉ pick (greedy_by_agent_prefix pick owner E (a : ℕ))
      (E.filter (fun e => (owner e : ℕ) = (a : ℕ))) := fun h => heP (hpick h)
  have hT := h3 (insert e (pick (greedy_by_agent_prefix pick owner E (a : ℕ))
      (E.filter (fun e => (owner e : ℕ) = (a : ℕ))))) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_filter.2 ⟨hB'E heB, rfl⟩
      · exact h1 hx) (by
      apply hI.2 B' _ hB'
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact hsub (hprefix hx)
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact heB
        · exact hsub (hpick hx))
  rw [Finset.card_insert_of_notMem henot] at hT
  omega
