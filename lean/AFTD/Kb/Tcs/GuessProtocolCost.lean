import AFTD.Prelude
import AFTD.Kb.Tcs.GuessProtocol
import AFTD.Kb.Tcs.CommunicationComplexityDeterministicProtocol
import AFTD.Kb.Tcs.CommunicationComplexityDeterministicProtocolComplexity

/-!
# guess_protocol_cost

Topic: communication   Node: 4b730b058cf6

Provenance: formalization of a published result. Source: scout/2612-35214-inner-product-is-hard-for-randomized-pp-protocols.md:327

The communication cost of a guess protocol gp on X and Y is the ceiling base-2 logarithm Nat.clog 2 of the length of gp.protocols, plus the maximum worst-case communication complexity CommunicationComplexity.Deterministic.Protocol.complexity among the protocols in gp.protocols.
-/

/-- The communication cost of a guess protocol is ⌈log₂ s⌉ plus the maximum complexity of its protocols. -/
def guess_protocol_cost {X Y : Type*} (gp : GuessProtocol X Y) : ℕ :=
  Nat.clog 2 gp.protocols.length + (gp.protocols.map CommunicationComplexity.Deterministic.Protocol.complexity).foldr max 0
