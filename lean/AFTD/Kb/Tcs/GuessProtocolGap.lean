import AFTD.Prelude
import AFTD.Kb.Tcs.GuessProtocol
import AFTD.Kb.Tcs.CommunicationComplexityDeterministicProtocol
import AFTD.Kb.Tcs.CommunicationComplexityDeterministicProtocolRun

/-!
# guess_protocol_gap

Topic: communication   Node: a0efbddc142e

Provenance: formalization of a published result. Source: scout/2612-35214-inner-product-is-hard-for-randomized-pp-protocols.md:327

Given input types X and Y and a guess protocol gp on X and Y, the gap of gp on inputs x : X and y : Y is the sum of (if p.run x y then (1 : ℤ) else -1) over all protocols p in gp.protocols.
-/

/-- The gap of a guess protocol on inputs x and y is the sum of 2*Π_i(x,y) - 1. -/
def guess_protocol_gap {X Y : Type*} (gp : GuessProtocol X Y) (x : X) (y : Y) : ℤ :=
  (gp.protocols.map (fun p => if p.run x y then (1 : ℤ) else -1)).sum
