import AFTD.Prelude

/-!
# even_sum_ne_odd

Topic: combinatorics   Node: e3ada2d2453a

Provenance: helper lemma. folklore

If a function assigns an even natural number to each element of a finite set, then the sum of the function values over that set cannot equal an odd number.
-/

/-- The sum of even numbers over a finite set is never odd. -/
theorem even_sum_ne_odd {α : Type*} (s : Finset α) (f : α → ℕ) (k : ℕ)
    (h_even : ∀ x ∈ s, Even (f x)) (h_odd : Odd k) :
    ∑ x ∈ s, f x ≠ k := by
  rintro rfl
  exact Nat.not_odd_iff_even.mpr (Finset.even_sum f h_even) h_odd
