import AFTD.Prelude

/-!
# is_half_integral

Topic: integer_programming   Node: 11f89d69e802

Provenance: formalization of a published result. Source: arXiv:2612.42422 Section 1

For an arbitrary type V, a function x : Sym2 V → ℝ is half-integral if for every unordered pair e : Sym2 V, x e is equal to 0, 1/2, or 1.
-/

/-- Predicate that an edge vector takes values only in {0, 1/2, 1}. -/
def is_half_integral {V : Type*} (x : Sym2 V → ℝ) : Prop := ∀ e : Sym2 V, x e = 0 ∨ x e = 1 / 2 ∨ x e = 1
