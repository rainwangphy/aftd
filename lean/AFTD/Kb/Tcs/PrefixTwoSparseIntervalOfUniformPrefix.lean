import AFTD.Prelude

/-!
# prefix_two_sparse_interval_of_uniform_prefix

Topic: combinatorics   Node: 80dfce4eee0c

Provenance: helper lemma. OP-4561, IN-2865. The prefix problem in section 6 of https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf and arXiv:2202.02217 section 4. The equal-value pairing from the unit case is applied separately to each magnitude at each coordinate, then combined with the controlled signing reduction.

Given a finite sequence of real numbers whose signed sums over the first k positions have absolute value at most B for every natural k, the absolute sum over any half-open time interval [l,r) is at most 2B. Endpoints are arbitrary natural numbers.
-/

open Finset

theorem prefix_two_sparse_interval_of_uniform_prefix {n : ℕ} (u : Fin n → ℝ) (B : ℝ)
    (h : ∀ k : ℕ, |∑ t : Fin n, if t.val < k then u t else 0| ≤ B) (l r : ℕ) :
    |∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r), u t| ≤ 2*B := by
  have e : (∑ t ∈ univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r), u t) =
      (∑ t : Fin n, if t.val < r then u t else 0) -
      ∑ t : Fin n, if t.val < min l r then u t else 0 := by
    rw [sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    split_ifs <;> first | omega | ring
  rw [e,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h r) (h (min l r)))
