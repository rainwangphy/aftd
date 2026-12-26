import AFTD.Prelude

/-!
# ulam_lcs

Topic: algorithms   Node: 36e7a90a83d1

Provenance: formalization of a published result. Source: arXiv:2612.40672:184

The length of the longest common subsequence of two permutations π, σ of Fin n, defined as the maximum cardinality of a subset of Fin n on which the order induced by π.symm agrees with that of σ.symm.
-/

/-- Longest common subsequence length of two permutations of Fin n. -/
def ulam_lcs (n : ℕ) (π σ : Equiv.Perm (Fin n)) : ℕ := Finset.sup (Finset.filter (fun (A : Finset (Fin n)) =>
    ∀ x ∈ A, ∀ y ∈ A, (π.symm x < π.symm y ↔ σ.symm x < σ.symm y)) Finset.univ) Finset.card
