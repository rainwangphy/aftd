import AFTD.Prelude

/-!
# perm_agreement_closure

Topic: combinatorics   Node: d7cae94d6f51

Provenance: formalization of a published result. Source: arXiv:1408.2559

For a natural number n and a finite set A of permutations of Fin n (A : Finset (Equiv.Perm (Fin n))), perm_agreement_closure A is the Finset of all permutations σ of Fin n such that for every permutation π in A, there exists some i in Fin n with σ(i) = π(i).
-/

/-- The agreement closure I(A) of a finite set of permutations A in S_n is the Finset of permutations intersecting every member of A. -/
def perm_agreement_closure {n : ℕ} (A : Finset (Equiv.Perm (Fin n))) : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ => ∀ π ∈ A, ∃ i : Fin n, σ i = π i
