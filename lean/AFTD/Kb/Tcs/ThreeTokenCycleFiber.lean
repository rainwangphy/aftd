import AFTD.Prelude
import AFTD.Kb.Tcs.TokenGraph

/-!
# three_token_cycle_fiber

Topic: graphs   Node: 0018d6ecf1de

Provenance: helper lemma. step towards odd_cycle_three_token_independence_conjecture

For n and a residue s in ZMod n, the fiber of the 3-token sum map is the set of 3-element subsets of Fin n whose coordinate sum (Fin n embedded in ZMod n) equals s.
-/

/-- The sum-fiber of the 3-token graph of the n-cycle: all 3-subsets of Fin n whose coordinate sum is s modulo n. -/
def three_token_cycle_fiber (n : ℕ) (s : ZMod n) : Finset {t : Finset (Fin n) // t.card = 3} := Finset.univ.filter (fun t => t.val.sum (fun i => (i : ZMod n)) = s)
