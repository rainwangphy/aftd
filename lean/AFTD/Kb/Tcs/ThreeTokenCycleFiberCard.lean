import AFTD.Prelude
import AFTD.Kb.Tcs.ThreeTokenCycleFiber

/-!
# three_token_cycle_fiber_card

Topic: graphs   Node: 7b2c96791d9b

Provenance: helper lemma. step towards odd_cycle_three_token_independence_conjecture

The cardinality of the sum-fiber of the 3-token graph of the n-cycle over the residue s.
-/

/-- The number of 3-subsets of Fin n whose coordinate sum is s modulo n. -/
def three_token_cycle_fiber_card (n : ℕ) (s : ZMod n) : ℕ := (three_token_cycle_fiber n s).card
