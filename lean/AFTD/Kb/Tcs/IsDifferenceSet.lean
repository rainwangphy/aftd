import AFTD.Prelude

/-!
# is_difference_set

Topic: combinatorics   Node: f190bda971fe

Provenance: formalization of a published result. Source: arXiv:2612.07668 Section 1, p. 2

A subset D of a finite additive abelian group G is a (v, k, λ)-difference set if the cardinality of G is v, the cardinality of D is k, and every non-zero element g in G can be written as d₁ - d₂ with d₁, d₂ ∈ D in exactly λ ways.
-/

open Classical in
/-- A (v, k, λ)-difference set in a finite additive abelian group G. -/
def is_difference_set {G : Type*} [AddCommGroup G] [Fintype G]
    (D : Finset G) (v k lambda : ℕ) : Prop := Fintype.card G = v ∧
  D.card = k ∧
  ∀ g : G, g ≠ 0 → ((D ×ˢ D).filter (fun p : G × G => p.1 - p.2 = g)).card = lambda
