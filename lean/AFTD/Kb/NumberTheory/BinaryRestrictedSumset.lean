import AFTD.Prelude

/-!
# binary_restricted_sumset

Topic: elementary_number_theory   Node: b612014189a2

Provenance: formalization of a published result. Source: arXiv:2612.06900

The binary restricted sumset of two finite subsets $A$ and $B$ of an additive magma is the set of all sums $a + b$ with $a \in A$, $b \in B$, and $a \neq b$.
-/

/-- The binary restricted sumset A ^+ B = {a + b : a ∈ A, b ∈ B, a ≠ b}. -/
def binary_restricted_sumset {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) : Finset G := ((A ×ˢ B).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)
