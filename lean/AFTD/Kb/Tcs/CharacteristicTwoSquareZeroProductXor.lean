import AFTD.Prelude

/-!
# characteristic_two_square_zero_product_xor

Topic: combinatorics   Node: 3ab911d2e190

Provenance: helper lemma. Characteristic-two square-zero algebra in https://arxiv.org/html/2607.17261v1, Section 3

In a commutative ring of characteristic two, products of one plus square-zero generators cancel on equal Boolean coordinates, leaving the product over their symmetric difference.
-/

theorem characteristic_two_square_zero_product_xor
    (R I : Type*) [CommRing R] [CharP R 2] [Fintype I]
    (u : I → R) (hu : ∀ i, u i * u i = 0) (x y : I → Bool) :
    (∏ i, if x i then 1 + u i else 1) *
      (∏ i, if y i then 1 + u i else 1) =
      ∏ i, if x i != y i then 1 + u i else 1 := by
  classical
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
  calc
    (1 + u i) * (1 + u i) = 1 + (u i + u i) + u i * u i := by ring
    _ = 1 := by rw [CharTwo.add_self_eq_zero, hu i]; simp
