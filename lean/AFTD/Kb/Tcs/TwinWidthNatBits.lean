import AFTD.Prelude

/-!
# twin_width_nat_bits

Topic: algorithms   Node: f1b2b9a134d7

Provenance: helper lemma. step towards twin_width_fpt_clique_aggregation

Convert a Boolean word to a list of 0/1 natural numbers.
-/

/-- Map a Boolean word to a list of 0/1 naturals. -/
def twin_width_nat_bits (w : List Bool) : List ℕ := w.map fun b => if b then 1 else 0
