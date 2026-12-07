import AFTD.Prelude
import AFTD.Kb.Tcs.DfaWordRank

/-!
# dfa_min_rank_le

Topic: automata   Node: 6deaf9c9b80c

Provenance: formalization of a published result. Source: arXiv:2612.02493, Lemma 5

The minimum rank achieved by words of length at most m in a deterministic finite automaton A is the infimum over all words v with |v| ≤ m of the rank of v.
-/

/-- The minimum rank of words of length at most m in a DFA. -/
noncomputable def dfa_min_rank_le {α σ : Type*} (A : DFA α σ) (m : ℕ) : ℕ := sInf { dfa_word_rank A v | (v : List α) (_ : v.length ≤ m) }
