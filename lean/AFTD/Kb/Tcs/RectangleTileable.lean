import AFTD.Prelude

/-!
# rectangle_tileable

Topic: combinatorics   Node: 9ef4310933d6

Provenance: formalization of a published result. Source: arXiv:2612.02855, Section 2

An integer rectangle of dimensions $m \times n$ can be tiled by integer squares of side lengths in $A$ if its cells $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$ can be partitioned into axis-aligned squares whose side lengths belong to $A$.
-/

/-- An integer rectangle of dimensions m by n is tileable by squares with side lengths in A if its cells can be partitioned into squares of side lengths in A. -/
def rectangle_tileable (A : Set ℕ) (m n : ℕ) : Prop :=
  ∃ (P : Finset (Finset (Fin m × Fin n))),
    (∀ sq ∈ P, ∃ s ∈ A, 0 < s ∧ ∃ (r c : ℕ), r + s ≤ m ∧ c + s ≤ n ∧
      sq = Finset.filter (fun p : Fin m × Fin n =>
        r ≤ p.1.val ∧ p.1.val < r + s ∧ c ≤ p.2.val ∧ p.2.val < c + s) Finset.univ) ∧
    (∀ p : Fin m × Fin n, ∃! sq ∈ P, p ∈ sq)
