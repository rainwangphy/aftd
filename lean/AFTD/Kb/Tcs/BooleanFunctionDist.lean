import AFTD.Prelude

/-!
# boolean_function_dist

Topic: combinatorics   Node: 46e6a84eebe5

Provenance: formalization of a published result. Source: arXiv:2612.03877 Sec. 2

The distance boolean_function_dist f g between two Boolean functions f, g : (Fin n → Bool) → Bool on the Boolean hypercube Fin n → Bool is the number of inputs x : Fin n → Bool where f x ≠ g x.
-/

/-- The Hamming distance between two Boolean functions f, g : (Fin n → Bool) → Bool. -/
def boolean_function_dist {n : ℕ} (f g : (Fin n → Bool) → Bool) : ℕ := ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => f x ≠ g x)).card
