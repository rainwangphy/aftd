import AFTD.Prelude

/-!
# twin_width_subset_of_code

Topic: algorithms   Node: e41fde1c03e3

Provenance: helper lemma. step towards twin_width_fpt_clique_aggregation

Decode a natural number d as the subset of Fin n consisting of the indices of its set binary bits (truncated to n bits).
-/

/-- Decode a natural number as a subset of Fin n via Nat.testBit. -/
def twin_width_subset_of_code (n d : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n => Nat.testBit d i.val
