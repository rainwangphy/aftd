import AFTD.Prelude

/-!
# bw_witness_parts

Topic: combinatorics   Node: 95154a044f6c

Provenance: helper lemma. step towards parity_bias_non_unitary_bw_odd

The strictness witness for odd n > 7: the partition (5,4,2) for n = 11, ((n-3)/2, (n-3)/2, 3) when n is 1 mod 4, and ((n-5)/2, (n-5)/2, 5) when n is 3 mod 4.
-/

/-- Element of the ed_ou class lying outside the image of the injection, for odd n > 7. -/
def bw_witness_parts (n : ℕ) : Multiset ℕ := if n = 11 then ({5, 4, 2} : Multiset ℕ)
  else if n % 4 = 1 then ({(n - 3) / 2, (n - 3) / 2, 3} : Multiset ℕ)
  else ({(n - 5) / 2, (n - 5) / 2, 5} : Multiset ℕ)
