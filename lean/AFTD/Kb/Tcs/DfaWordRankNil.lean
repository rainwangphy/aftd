import AFTD.Prelude
import AFTD.Kb.Tcs.DfaWordRank

/-!
# dfa_word_rank_nil

Topic: automata   Node: 08ba19dfd69f

Provenance: helper lemma. folklore

The rank of the empty word in a deterministic finite automaton A with finite state type σ equals the number of states |Q|.
-/

/-- The rank of the empty word in a DFA equals the number of states. -/
theorem dfa_word_rank_nil {α σ : Type*} [Fintype σ] (A : DFA α σ) : dfa_word_rank A [] = Fintype.card σ := by
  simp [dfa_word_rank]
