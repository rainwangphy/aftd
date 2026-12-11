import AFTD.Prelude

/-!
# three_token_cycle_even_residues

Topic: graphs   Node: 9bd0fe73fe57

Provenance: helper lemma. step towards odd_cycle_three_token_independence_conjecture

For n, the set of residues {2k mod n : 0 ≤ k < (n-1)/2}; for odd n this is the set of even residues 0, 2, ..., n-3.
-/

/-- The even residues {0, 2, 4, ..., n-3} modulo an odd n, indexed by k < (n-1)/2. -/
def three_token_cycle_even_residues (n : ℕ) : Finset (ZMod n) := (Finset.range ((n - 1) / 2)).image (fun k : ℕ => (2 * k : ZMod n))
