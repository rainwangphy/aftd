import AFTD.Prelude

/-!
# is_difference_set_multiplier

Topic: combinatorics   Node: 42c6cb0b6781

Provenance: formalization of a published result. Source: arXiv:2612.07668 Section 1, p. 2

An integer s coprime to the order of a finite additive abelian group G is a multiplier of a subset D if there exists an element g in G such that s • D = D + g.
-/

open Classical in
/-- A numerical multiplier s of a subset D in a finite abelian group G. -/
def is_difference_set_multiplier {G : Type*} [AddCommGroup G] [Fintype G]
    (D : Finset G) (s : ℤ) : Prop := Nat.Coprime s.natAbs (Fintype.card G) ∧
  ∃ g : G, D.image (fun d => s • d) = D.image (fun d => d + g)
