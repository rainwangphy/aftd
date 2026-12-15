import AFTD.Prelude

/-!
# is_lexicographic_profile

Topic: fair_division   Node: af4d1c4e5496

Provenance: formalization of a published result. Source: arXiv:2612.18859, Definition 5.2

A valuation profile v of n agents over m goods is lexicographic if for every agent i, there exists a strict total order r on goods such that for every good g, the sum of v(i, h) for goods h ranked below g under r is strictly less than v(i, g).
-/

open Classical in
/-- A valuation profile is lexicographic if every agent's valuation is lexicographic. -/
def is_lexicographic_profile {m n : ℕ} (v : Fin n → Fin m → ℝ) : Prop := ∀ i : Fin n, ∃ (r : Fin m → Fin m → Prop), IsStrictTotalOrder (Fin m) r ∧
    ∀ g : Fin m, (∑ h : Fin m with r h g, v i h) < v i g
