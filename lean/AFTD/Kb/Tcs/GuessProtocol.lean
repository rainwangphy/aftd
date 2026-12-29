import AFTD.Prelude
import AFTD.Kb.Tcs.CommunicationComplexityDeterministicProtocol

/-!
# GuessProtocol

Topic: communication   Node: 24c338280e1b

Provenance: formalization of a published result. Source: scout/2612-35214-inner-product-is-hard-for-randomized-pp-protocols.md:324

For input types X and Y, a guess protocol GuessProtocol X Y consists of a list protocols of deterministic Boolean communication protocols CommunicationComplexity.Deterministic.Protocol X Y Bool, and a proof nonempty that this list is not empty.
-/

/-- A guess protocol over input types X and Y is a nonempty finite list of deterministic Boolean communication protocols. -/
structure GuessProtocol (X Y : Type*) where
  protocols : List (CommunicationComplexity.Deterministic.Protocol X Y Bool)
  nonempty : protocols ≠ []
