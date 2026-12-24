import AFTD.Prelude

/-!
# is_shift

Topic: combinatorics   Node: bf38e1937455

Provenance: formalization of a published result. Source: arXiv:2612.37026, Section 2.1, p. 7

For a linear order, a pair of subsets (X, Y) is a shift of (k-1)-subsets if there exists a k-element subset e such that X is obtained by removing the maximum element of e and Y is obtained by removing the minimum element of e.
-/

/-- A shift of (k-1)-subsets determined by a k-element subset in a linear order. -/
def is_shift {α : Type*} [LinearOrder α] (k : ℕ) (X Y : Finset α) : Prop := ∃ (e : Finset α) (h : e.Nonempty),
    e.card = k ∧ X = e.erase (e.max' h) ∧ Y = e.erase (e.min' h)
