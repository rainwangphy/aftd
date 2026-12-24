import AFTD.Prelude
import AFTD.Kb.Tcs.TapeSymbol

/-!
# TwoWayRFA

Topic: automata   Node: dfad25600e05

Provenance: formalization of a published result. Source: arXiv:2612.36610 Definition 4

A structure TwoWayRFA parameterized by alphabet type α and state type Q, consisting of: q0 : Q, an initial state; dir : Q → Bool, assigning a boolean direction to each state; step : TapeSymbol α → Q → Option Q, a partial transition function mapping a tape symbol and a state to an optional next state; accept : Finset Q, a finite set of accepting states; dir_q0 : a proof that dir q0 = true; left_dir : a proof that for all q r : Q, if step TapeSymbol.leftMarker q = some r, then dir r = true; right_dir : a proof that for all q r : Q, if step TapeSymbol.rightMarker q = some r, then dir r = false; and step_injective : a proof that transitions on defined values are injective, that is, for every s : TapeSymbol α and states q1 q2 r : Q, if step s q1 = some r and step s q2 = some r, then q1 = q2.
-/

/-- Direction-determinate two-way reversible finite automaton (2RFA). -/
structure TwoWayRFA (α : Type*) (Q : Type*) where
  q0 : Q
  dir : Q → Bool
  step : TapeSymbol α → Q → Option Q
  accept : Finset Q
  dir_q0 : dir q0 = true
  left_dir : ∀ q r, step TapeSymbol.leftMarker q = some r → dir r = true
  right_dir : ∀ q r, step TapeSymbol.rightMarker q = some r → dir r = false
  step_injective : ∀ s : TapeSymbol α, ∀ q1 q2 r : Q,
    step s q1 = some r → step s q2 = some r → q1 = q2
