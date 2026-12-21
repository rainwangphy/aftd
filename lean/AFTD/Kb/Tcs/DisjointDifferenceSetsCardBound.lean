import AFTD.Prelude

/-!
# disjoint_difference_sets_card_bound

Topic: combinatorics   Node: 96d37205f5e1

Provenance: helper lemma. arXiv:2612.23273 Section 6

Any collection of r pairwise disjoint subsets of size q + 1 in ZMod (q^2 + q + 1) satisfies r * (q + 1) ≤ q^2 + q + 1.
-/

/-- The total size of r pairwise disjoint Singer difference sets cannot exceed the group order q^2 + q + 1. -/
theorem disjoint_difference_sets_card_bound {q r : ℕ}
    (D : Fin r → Finset (ZMod (q ^ 2 + q + 1)))
    (h_card : ∀ i, (D i).card = q + 1)
    (h_disj : Pairwise (fun i j => Disjoint (D i) (D j))) :
    r * (q + 1) ≤ q ^ 2 + q + 1 := by
  have h_sum : (Finset.univ.biUnion D).card = r * (q + 1) := by
    rw [Finset.card_biUnion (fun i _ j _ hij => h_disj hij)]
    simp [h_card]
  have h_le : (Finset.univ.biUnion D).card ≤ Fintype.card (ZMod (q ^ 2 + q + 1)) :=
    Finset.card_le_univ _
  rw [ZMod.card] at h_le
  omega
