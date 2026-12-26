import AFTD.Prelude

/-!
# IsSidon

Topic: combinatorics   Node: e4522a8ecb78

Provenance: formalization of a published result. Source: arXiv:2612.41028 Section 1

A finite set $A$ of natural numbers is a Sidon set if whenever four elements $a, b, c, d \in A$ satisfy $a + b = c + d$, then $(a = c \land b = d) \lor (a = d \land b = c)$.
-/

/-- A finite set A of natural numbers is a Sidon set if all pairwise sums are distinct. -/
def IsSidon (A : Finset ℕ) : Prop := ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)
