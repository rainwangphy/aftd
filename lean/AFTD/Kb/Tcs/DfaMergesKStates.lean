import AFTD.Prelude

/-!
# dfa_merges_k_states

Topic: automata   Node: b12f5eb89362

Provenance: formalization of a published result. Source: arXiv:2612.02493, Section 1

A word w : List α merges at least k states of a deterministic finite automaton A : DFA α σ if some state x : σ has a fibre of cardinality at least k under w.
-/

/-- A word merges at least k states of a DFA if some state has a fibre of size at least k. -/
def dfa_merges_k_states {α σ : Type*} (A : DFA α σ) (k : ℕ) (w : List α) : Prop := ∃ x : σ, k ≤ {q : σ | A.evalFrom q w = x}.ncard
