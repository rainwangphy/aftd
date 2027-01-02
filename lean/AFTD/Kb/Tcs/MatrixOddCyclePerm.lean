import AFTD.Prelude

/-!
# matrix_odd_cycle_perm

Topic: combinatorics   Node: aa29bc3d3187

Provenance: formalization of a published result. Source: arXiv:2612.49452, Sec. 1.1

Given a finite type n with decidable equality and an n-by-n real matrix A, matrix_odd_cycle_perm A is defined as the sum over all permutations sigma of n such that every cycle length c in sigma.cycleType is odd, of the product over all i in n of A i (sigma i).
-/

/-- For a real matrix A, the sum over all permutations with only odd cycle lengths of the product of matrix entries. -/
def matrix_odd_cycle_perm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : ℝ := ∑ σ ∈ Finset.filter (fun σ : Equiv.Perm n => ∀ c ∈ σ.cycleType, Odd c) Finset.univ,
    ∏ i : n, A i (σ i)
