import AFTD.Prelude

/-!
# is_steiner_triple_system

Topic: combinatorics   Node: 02e3d96dd527

Provenance: formalization of a published result. Source: Steiner, 1853; Kirkman, 1847; Colbourn & Dinitz, Handbook of Combinatorial Designs

Given a type α with decidable equality, a finite set V : Finset α, and a finite set of blocks B : Finset (Finset α), is_steiner_triple_system V B asserts that every block b ∈ B is a subset of V and has cardinality 3, and for all distinct elements u, v ∈ V there exists a unique block b ∈ B such that u ∈ b and v ∈ b.
-/

/-- A Steiner triple system on a finset V inside an ambient type α. -/
def is_steiner_triple_system {α : Type*} [DecidableEq α] (V : Finset α) (B : Finset (Finset α)) : Prop :=
  (∀ b ∈ B, b ⊆ V ∧ b.card = 3) ∧
  (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∃! b ∈ B, u ∈ b ∧ v ∈ b)
