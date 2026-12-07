import AFTD.Prelude

/-!
# dfa_word_rank

Topic: automata   Node: 01f171767255

Provenance: formalization of a published result. Source: arXiv:2612.02493, Section 1

The rank of a word u in a deterministic finite automaton A is the cardinality of the image of the state set under u, that is, |Qu|.
-/

/-- The rank of a word in a DFA is the cardinality of its state image. -/
noncomputable def dfa_word_rank {α σ : Type*} (A : DFA α σ) (u : List α) : ℕ := (Set.range (fun q : σ => A.evalFrom q u)).ncard
