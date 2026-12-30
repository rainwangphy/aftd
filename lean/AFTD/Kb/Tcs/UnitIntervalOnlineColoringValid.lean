import AFTD.Prelude

/-!
# unit_interval_online_coloring_valid

Topic: online_algorithms   Node: 0324b4842ee7

Provenance: formalization of a published result. Source: arXiv:2612.41520 Section 2

An online coloring algorithm A : List ℝ → ℕ is valid for unit interval graphs if for every list of real centers L and every pair of distinct indices i and j in Fin L.length, whenever |L.get i - L.get j| ≤ 1, the colors assigned to the prefixes, A (L.take (i.val + 1)) and A (L.take (j.val + 1)), are distinct.
-/

/-- Predicate asserting that an online coloring algorithm assigns distinct colors to any two intersecting unit intervals. -/
def unit_interval_online_coloring_valid (A : List ℝ → ℕ) : Prop := ∀ (L : List ℝ) (i j : Fin L.length),
    i ≠ j → |L.get i - L.get j| ≤ 1 → A (L.take (i.val + 1)) ≠ A (L.take (j.val + 1))
