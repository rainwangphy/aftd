import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsIndependenceSystem
import AFTD.Kb.GameTheoryEconomics.IsMaxCardExtensionSelector
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentPrefix

/-!
# greedy_by_agent_prefix_independent_subset

Topic: mechanism_design   Node: aac9526a7a17

Provenance: helper lemma. Helper for arXiv:2612.01278, Proposition 4.2 (GreedyByAgent, Algorithm 2).

After any number m of agents the selected set is independent, inside E, and owned by agents below m.
-/

theorem greedy_by_agent_prefix_independent_subset {U : Type*} [DecidableEq U] {n : ℕ}
    (Indep : Finset U → Prop) (hI : is_independence_system Indep)
    (pick : Finset U → Finset U → Finset U) (hp : is_max_card_extension_selector Indep pick)
    (owner : U → Fin n) (E : Finset U) (m : ℕ) :
    Indep (greedy_by_agent_prefix pick owner E m) ∧
      greedy_by_agent_prefix pick owner E m ⊆ E ∧
      ∀ e ∈ greedy_by_agent_prefix pick owner E m, (owner e : ℕ) < m := by
  induction m with
  | zero => exact ⟨hI.1, by simp [greedy_by_agent_prefix], by simp [greedy_by_agent_prefix]⟩
  | succ a ih =>
    obtain ⟨h1, h2, h3⟩ := hp (greedy_by_agent_prefix pick owner E a)
      (E.filter (fun e => (owner e : ℕ) = a)) ih.1
    refine ⟨h2, ?_, ?_⟩
    · intro e he
      simp only [greedy_by_agent_prefix, Finset.mem_union] at he
      rcases he with he | he
      · exact ih.2.1 he
      · exact (Finset.mem_filter.1 (h1 he)).1
    · intro e he
      simp only [greedy_by_agent_prefix, Finset.mem_union] at he
      rcases he with he | he
      · exact Nat.lt_succ_of_lt (ih.2.2 e he)
      · have := (Finset.mem_filter.1 (h1 he)).2
        omega
