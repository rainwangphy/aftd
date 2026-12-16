import AFTD.Prelude

/-!
# is_equilateral_set

Topic: combinatorics   Node: 367dcdf2339f

Provenance: formalization of a published result. Source: arXiv:2612.20038

A subset $s$ of a type $\alpha$ equipped with a distance function is equilateral if there exists a real constant $c$ such that for all distinct points $x, y \in s$, the distance between $x$ and $y$ equals $c$.
-/

/-- A subset is equilateral with respect to a distance function if all pairwise distances between distinct points are equal. -/
def is_equilateral_set {α : Type*} (dist : α → α → ℝ) (s : Set α) : Prop := ∃ c : ℝ, ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → dist x y = c
