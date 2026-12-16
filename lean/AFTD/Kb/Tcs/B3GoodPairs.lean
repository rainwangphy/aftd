import AFTD.Prelude

/-!
# b3_good_pairs

Topic: combinatorics   Node: 17886687e218

Provenance: helper lemma. step towards b3_subgroup_difference_intersection_le

Given finite sets B, E ⊆ G and a choice function rep : G → G × G assigning a representation to each element of E, the good pairs are those (a, h) ∈ B × E for which a is not the subtrahend (second coordinate) of the chosen representation rep h.
-/

/-- The finset of good pairs (a, h) ∈ B × E with a ≠ (rep h).2, used for the fibre count of (a, h) ↦ a + h. -/
def b3_good_pairs {G : Type*} [DecidableEq G] (B E : Finset G) (rep : G → G × G) :
    Finset (G × G) := (B ×ˢ E).filter (fun p => p.1 ≠ (rep p.2).2)
