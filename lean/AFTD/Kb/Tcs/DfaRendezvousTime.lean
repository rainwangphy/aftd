import AFTD.Prelude
import AFTD.Kb.Tcs.DfaMergesKStates

/-!
# dfa_rendezvous_time

Topic: automata   Node: 9a87b3f8bb7e

Provenance: formalization of a published result. Source: arXiv:2612.02493, Section 1

The k-set rendezvous time T_k of a deterministic finite automaton A is the infimum in WithTop ℕ of the lengths of all words merging at least k states of A.
-/

/-- The k-set rendezvous time T_k of a DFA is the infimum of the lengths of words merging at least k states. -/
noncomputable def dfa_rendezvous_time {α σ : Type*} (A : DFA α σ) (k : ℕ) : WithTop ℕ := sInf ((fun w : List α => (w.length : WithTop ℕ)) '' { w | dfa_merges_k_states A k w })
