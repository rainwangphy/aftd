import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWayRFA
import AFTD.Kb.Tcs.TwoWayRfaRun

/-!
# two_way_rfa_accepts

Topic: automata   Node: 8c576cfc0cfa

Provenance: formalization of a published result. Source: arXiv:2612.36610 Definition 2

A two-way reversible finite automaton M accepts an input word w if there exist a time step t : ℕ and an accepting state q ∈ M.accept such that two_way_rfa_run M w t = some (q, w.length + 1) at the right endmarker.
-/

/-- Language acceptance predicate for a 2RFA. -/
def two_way_rfa_accepts {α Q : Type*} (M : TwoWayRFA α Q) (w : List α) : Prop := ∃ t, ∃ q ∈ M.accept, two_way_rfa_run M w t = some (q, w.length + 1)
