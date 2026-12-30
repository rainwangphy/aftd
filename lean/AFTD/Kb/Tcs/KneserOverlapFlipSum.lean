import AFTD.Prelude

/-!
# kneser_overlap_flip_sum

Topic: combinatorics   Node: 48c6858ea8cd

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Projecting the single-prefix matching bound to the original two-color problem.

For natural a and s and any natural-valued function g on the natural numbers, the sum of binomial(2a+1,a−i) times g(i) for 0≤i<min(s,a+1) equals the sum of binomial(2a+1,a+1+i) times g(i) for 0≤i<s.
-/

open Finset in
theorem kneser_overlap_flip_sum (a s : ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ range (min s (a+1)), (2*a+1).choose (a-i) * g i) =
    ∑ i ∈ range s, (2*a+1).choose (a+1+i) * g i := by
  have sub := range_mono (min_le_left s (a+1))
  refine Eq.trans ?_ (sum_subset sub ?_)
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [Nat.choose_symm_of_eq_add (show 2*a+1 = a-i + (a+1+i) by omega)]
  intro i hi no
  simp only [mem_range] at hi no
  rw [Nat.choose_eq_zero_of_lt (show 2*a+1 < a+1+i by omega),zero_mul]
