import AFTD.Prelude

/-!
# hamming_dist_sub_eq_mulVec_sub

Topic: combinatorics   Node: 6531b9bc2ebd

Provenance: helper lemma. arXiv:2612.39091 Lemma 2.1

For binary landmarks S and binary vertices x, y in {0, 1}^n, the difference of Hamming distances d_H(x, S_i) - d_H(y, S_i) is equal to the i-th component of W(x - y), where W is the sign matrix W_{i, j} = 1 - 2 S_{i, j}.
-/

lemma hamming_dist_sub_eq_mulVec_sub_aux (x y s : ℤ)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hs : s = 0 ∨ s = 1) :
    (if x ≠ s then (1 : ℤ) else 0) - (if y ≠ s then 1 else 0) = (1 - 2 * s) * (x - y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hs with rfl | rfl <;> decide

/-- Difference of Hamming distances to a landmark expressed via the sign matrix mulVec. -/
lemma hamming_dist_sub_eq_mulVec_sub (q n : ℕ) (S : Matrix (Fin q) (Fin n) ℤ)
    (hS : ∀ i j, S i j = 0 ∨ S i j = 1) (x y : Fin n → ℤ)
    (hx : ∀ j, x j = 0 ∨ x j = 1) (hy : ∀ j, y j = 0 ∨ y j = 1) (i : Fin q) :
    (hammingDist x (S i) : ℤ) - (hammingDist y (S i) : ℤ) =
      (Matrix.mulVec (fun a b => 1 - 2 * S a b) (x - y)) i := by
  have hx_sum : (hammingDist x (S i) : ℤ) = ∑ j : Fin n, (if x j ≠ S i j then (1 : ℤ) else 0) := by
    change (Finset.card (Finset.filter (fun j => x j ≠ S i j) Finset.univ) : ℤ) = _
    rw [← Finset.sum_boole]
  have hy_sum : (hammingDist y (S i) : ℤ) = ∑ j : Fin n, (if y j ≠ S i j then (1 : ℤ) else 0) := by
    change (Finset.card (Finset.filter (fun j => y j ≠ S i j) Finset.univ) : ℤ) = _
    rw [← Finset.sum_boole]
  rw [hx_sum, hy_sum, ← Finset.sum_sub_distrib]
  change ∑ j : Fin n, ((if x j ≠ S i j then (1 : ℤ) else 0) - (if y j ≠ S i j then 1 else 0)) =
    ∑ j : Fin n, (1 - 2 * S i j) * (x j - y j)
  apply Finset.sum_congr rfl
  intro j _
  exact hamming_dist_sub_eq_mulVec_sub_aux (x j) (y j) (S i j) (hx j) (hy j) (hS i j)
