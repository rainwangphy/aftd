import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWayRFA
import AFTD.Kb.Tcs.TapeSymbol

/-!
# two_way_rfa_step

Topic: automata   Node: 5d42a3d0e6b8

Provenance: formalization of a published result. Source: arXiv:2612.36610 Definition 2

One computation step of a two-way reversible finite automaton M on input word w in configuration c : Q × ℕ: at position 0 (the left endmarker) apply M.step TapeSymbol.leftMarker and move to position 1; at position w.length + 1 (the right endmarker) apply M.step TapeSymbol.rightMarker and move to w.length; and at position 1 ≤ c.2 ≤ w.length read w[c.2 - 1] and transition according to M.step (TapeSymbol.symbol a), moving to c.2 + 1 if M.dir r is true and c.2 - 1 otherwise, or none if the transition is undefined.
-/

/-- Single transition step of a 2RFA on an input word in configuration (q, i). -/
def two_way_rfa_step {α Q : Type*} (M : TwoWayRFA α Q) (w : List α) (c : Q × ℕ) : Option (Q × ℕ) := if c.2 = 0 then
    (M.step TapeSymbol.leftMarker c.1).map (fun r => (r, 1))
  else if c.2 = w.length + 1 then
    (M.step TapeSymbol.rightMarker c.1).map (fun r => (r, w.length))
  else
    (w[c.2 - 1]?).bind (fun a =>
      (M.step (TapeSymbol.symbol a) c.1).map (fun r => (r, if M.dir r then c.2 + 1 else c.2 - 1)))
