import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWayRFA
import AFTD.Kb.Tcs.TwoWayRfaStep

/-!
# two_way_rfa_run

Topic: automata   Node: b365c08e9256

Provenance: formalization of a published result. Source: arXiv:2612.36610 Definition 2

The configuration of a two-way reversible finite automaton M on input word w after t steps of computation starting from configuration (M.q0, 0), defined by iterating (fun c => c.bind (two_way_rfa_step M w)) t times on some (M.q0, 0), or none if the computation halted.
-/

/-- The configuration of a 2RFA after t computation steps on an input word. -/
def two_way_rfa_run {α Q : Type*} (M : TwoWayRFA α Q) (w : List α) (t : ℕ) : Option (Q × ℕ) := (fun c => c.bind (two_way_rfa_step M w))^[t] (some (M.q0, 0))
