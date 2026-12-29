import AFTD.Prelude
import AFTD.Kb.Tcs.GuessProtocol
import AFTD.Kb.Tcs.GuessProtocolGap

/-!
# guess_protocol_run

Topic: communication   Node: 75b8a9e4dcfc

Provenance: formalization of a published result. Source: scout/2612-35214-inner-product-is-hard-for-randomized-pp-protocols.md:330

Given a guess protocol gp on input types X and Y, the decision guess_protocol_run gp x y outputs true if the gap guess_protocol_gap gp x y is strictly positive, and false otherwise.
-/

/-- The PP decision of a guess protocol is 1 if the gap is positive and 0 otherwise. -/
def guess_protocol_run {X Y : Type*} (gp : GuessProtocol X Y) (x : X) (y : Y) : Bool :=
  decide (0 < guess_protocol_gap gp x y)
