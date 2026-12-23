import AFTD.Prelude
import AFTD.Kb.NumberTheory.AsymptoticBasisOrder

/-!
# asymptotic_basis_deletion_bound

Topic: elementary_number_theory   Node: de43d065f6d2

Provenance: formalization of a published result. Source: arXiv:2612.32407 Section 1 -- Lower bounds for cyclic bases of orders two and three

For positive integers h and k, the deletion bound G_k(h) is the supremum of ord(A \ F) over all subsets A ⊆ ℕ with ord(A) ≤ h and all k-element subsets F ⊆ A for which ord(A \ F) < ∞.
-/

/-- The supremum G_k(h) of ord(A \ F) over all A ⊆ ℕ with ord(A) ≤ h and all k-element subsets F ⊆ A with ord(A \ F) < ∞. -/
noncomputable def asymptotic_basis_deletion_bound (h k : ℕ) : ℕ∞ := sSup {asymptotic_basis_order (A \ (F : Set ℕ)) | (A : Set ℕ) (F : Finset ℕ)
    (_ : asymptotic_basis_order A ≤ (h : ℕ∞)) (_ : (F : Set ℕ) ⊆ A) (_ : F.card = k)
    (_ : asymptotic_basis_order (A \ (F : Set ℕ)) ≠ ⊤)}
