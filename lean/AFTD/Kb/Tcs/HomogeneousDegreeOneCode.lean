import AFTD.Prelude

/-!
# homogeneous_degree_one_code

Topic: information   Node: aa03597a64e7

Provenance: formalization of a published result. Source: arXiv:2612.07561 Section 1.2

For an abelian group $G$ and parameters $n, k \in \mathbb{N}$, the homogeneous degree-one code consists of all functions $f : \{0, \dots, k-1\}^n \to G$ that can be written as $f(x) = \sum_{i=1}^n x_i c_i$ for some coefficients $c_1, \dots, c_n \in G$.
-/

open scoped BigOperators in
/-- The homogeneous degree-one code of functions from {0,...,k-1}^n to an abelian group G. -/
def homogeneous_degree_one_code (n k : ℕ) (G : Type*) [AddCommGroup G] : Set ((Fin n → Fin k) → G) := { f | ∃ c : Fin n → G, ∀ x, f x = ∑ i : Fin n, (x i : ℕ) • c i }
