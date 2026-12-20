import AFTD.Prelude

/-!
# twin_width_bits_of_nat_list

Topic: algorithms   Node: 50d23d2a68dd

Provenance: helper lemma. step towards twin_width_fpt_clique_aggregation

Convert a list of natural numbers to a Boolean word by nonzero testing.
-/

/-- Map a list of naturals to a Boolean word by testing for nonzero. -/
def twin_width_bits_of_nat_list (v : List ℕ) : List Bool := v.map fun n => decide (n ≠ 0)
