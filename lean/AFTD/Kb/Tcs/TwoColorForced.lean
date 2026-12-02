import AFTD.Prelude

/-!
# two_color_forced

Topic: combinatorics   Node: 0c2eadab18c7

Provenance: formalization of a published result. Source: arXiv:2611.40205 Definition 1.1

Given a ternary relation E : ℕ → ℕ → ℕ → Prop on natural numbers and a natural number N : ℕ, two_color_forced E N is the proposition that for every 2-coloring χ : Finset.Icc 1 N → Fin 2, there exist elements x, y, z : Finset.Icc 1 N such that E (x : ℕ) (y : ℕ) (z : ℕ) holds and χ x = χ y ∧ χ y = χ z.
-/

/-- Every 2-coloring of {1, ..., N} contains a monochromatic solution to the ternary relation E. -/
def two_color_forced (E : ℕ → ℕ → ℕ → Prop) (N : ℕ) : Prop :=
  ∀ χ : Finset.Icc 1 N → Fin 2,
    ∃ x y z : Finset.Icc 1 N, E (x : ℕ) (y : ℕ) (z : ℕ) ∧ χ x = χ y ∧ χ y = χ z
