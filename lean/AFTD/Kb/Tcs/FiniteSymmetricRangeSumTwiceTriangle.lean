import AFTD.Prelude

/-!
# finite_symmetric_range_sum_twice_triangle

Topic: graphs   Node: db70630e051d

Provenance: helper lemma. Finite pair-sum decomposition toward OP-2435, arXiv:2611.34295.

A symmetric rational pair function with zero diagonal has ordered sum over a finite range equal to twice its strictly triangular sum.
-/

open Finset

theorem finite_symmetric_range_sum_twice_triangle (n : ℕ) (f : ℕ → ℕ → ℚ)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, f i j) =
      2*(∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, f i j) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, hdiag, add_zero]
    have heq : (∑ j ∈ Finset.range n, f n j) = ∑ j ∈ Finset.range n, f j n := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hsym n j
    linarith [ih,heq]
