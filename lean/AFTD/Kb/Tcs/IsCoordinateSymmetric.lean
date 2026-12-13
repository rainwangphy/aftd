import AFTD.Prelude

/-!
# is_coordinate_symmetric

Topic: combinatorics   Node: 2526cb355c71

Provenance: formalization of a published result. Source: arXiv:2612.00469 Sec. 2

An r-colouring C : (Fin n → Fin t) → Fin r of the discrete hypercube (Fin n → Fin t) is coordinate-symmetric if for every permutation σ of the coordinates Fin n and every word w : Fin n → Fin t, C (w ∘ σ) = C w.
-/

/-- A colouring C of words of length n over Fin t is coordinate-symmetric if it is invariant under all coordinate permutations. -/
def is_coordinate_symmetric {n t r : ℕ} (C : (Fin n → Fin t) → Fin r) : Prop := ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → Fin t), C (w ∘ σ) = C w
