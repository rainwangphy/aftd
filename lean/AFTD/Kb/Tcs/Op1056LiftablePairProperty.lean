import AFTD.Prelude

/-!
# op1056_liftable_pair_property

Topic: combinatorics   Node: f5810239e623

Provenance: helper lemma.

For every finite Hamming product with nontrivial alphabets and every radius, whenever there are two maximal codes of unequal sizes, there are two maximal codes of unequal sizes, possibly different, each admitting a coloring of its next-distance graph with one plus the product graph degree colors.
-/

def op1056_liftable_pair_property : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℕ) (r : ℕ),
    (∀ i, 2 ≤ a i) →
    let maximal := fun C : Finset (∀ i, Fin (a i)) =>
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → r < hammingDist x y) ∧
      (∀ x, ∃ y ∈ C, hammingDist x y ≤ r)
    let colorable := fun C : Finset (∀ i, Fin (a i)) =>
      ∃ f : (∀ i, Fin (a i)) → Fin (1 + ∑ i, (a i - 1)),
        ∀ x ∈ C, ∀ y ∈ C, hammingDist x y = r + 1 → f x ≠ f y
    (∃ C D, maximal C ∧ maximal D ∧ C.card ≠ D.card) →
    ∃ C D, maximal C ∧ maximal D ∧ C.card ≠ D.card ∧ colorable C ∧ colorable D
