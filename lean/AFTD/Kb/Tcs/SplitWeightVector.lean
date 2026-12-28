import AFTD.Prelude

/-!
# split_weight_vector

Topic: combinatorics   Node: 47ef500d7652

Provenance: formalization of a published result. Source: arXiv:2612.38194 Section 4, Proposition 4.1

Given a natural number m, an integer vector h : Fin (m + 1) → ℤ, and integers α and β, split_weight_vector m h α β is the vector in Fin (m + 2) → ℤ obtained by extending the first m entries of h with α and β.
-/

/-- Splits the last weight of h into α and β to produce a vector in Fin (m + 2) → ℤ. -/
def split_weight_vector (m : ℕ) (h : Fin (m + 1) → ℤ) (α β : ℤ) : Fin (m + 2) → ℤ := Fin.snoc (Fin.snoc (fun i : Fin m => h i.castSucc) α) β
