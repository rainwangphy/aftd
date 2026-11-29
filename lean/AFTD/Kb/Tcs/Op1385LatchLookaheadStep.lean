import AFTD.Prelude

/-!
# op1385LatchLookaheadStep

Topic: automata   Node: b544041e2c9a

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19. A four-state separation example for OP-1385, experiment 44458.

A four-state transition keeps a hidden latch nondecreasing and requires the current public direction to match the second source-state bit.
-/

def op1385LatchLookaheadStep (p : Bool × Bool) (b : Bool) (q : Bool × Bool) : Prop :=
  p.1 ≤ q.1 ∧ b = p.2
