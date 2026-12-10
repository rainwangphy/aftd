import AFTD.Prelude

/-!
# subset_sum_rank

Topic: combinatorics   Node: 5c678dbcf8a0

Provenance: formalization of a published result. Source: arXiv:2612.10695, "Ordered Linear Dependence and Subset-Sum Rank", Section 1

The subset-sum rank of a finite set P of real numbers is the minimum cardinality of a finite subset A of real numbers such that every element of P can be written as the sum of a subset of A.
-/

/-- The subset-sum rank of a finite set of real numbers, defined as the minimum cardinality of a finite subset of ℝ whose subset sums contain all elements of the set. -/
noncomputable def subset_sum_rank (P : Finset ℝ) : ℕ := sInf { n : ℕ | ∃ A : Finset ℝ, A.card = n ∧ ∀ p ∈ P, ∃ s ⊆ A, ∑ x ∈ s, x = p }
