import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GreedyByAgentPrefix

/-!
# greedy_by_agent_prefix_mono

Topic: mechanism_design   Node: 01e99128c376

Provenance: helper lemma. Helper for arXiv:2612.01278, Proposition 4.2 (GreedyByAgent, Algorithm 2).

The selected sets grow with the number of agents processed.
-/

theorem greedy_by_agent_prefix_mono {U : Type*} [DecidableEq U] {n : ℕ}
    (pick : Finset U → Finset U → Finset U) (owner : U → Fin n) (E : Finset U) (a m : ℕ)
    (h : a ≤ m) :
    greedy_by_agent_prefix pick owner E a ⊆ greedy_by_agent_prefix pick owner E m := by
  induction m with
  | zero => have : a = 0 := by omega
            subst this; exact subset_rfl
  | succ m ih =>
    rcases Nat.lt_or_ge a (m + 1) with h' | h'
    · exact (ih (by omega)).trans (by
        simp only [greedy_by_agent_prefix]; exact Finset.subset_union_left)
    · have : a = m + 1 := by omega
      subst this; exact subset_rfl
