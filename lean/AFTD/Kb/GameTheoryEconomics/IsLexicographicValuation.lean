import AFTD.Prelude

/-!
# is_lexicographic_valuation

Topic: fair_division   Node: 80e9f0a4e978

Provenance: formalization of a published result. Source: arXiv:2612.18859, Definition 5.2

An additive valuation u on m goods is lexicographic if there exists a strict total order r on the goods such that for every good g, the sum of values of all goods h strictly below g under r is strictly less than u(g).
-/

open Classical in
/-- An additive valuation is lexicographic if items can be strictly ordered so each item exceeds the sum of all lower-ranked items. -/
def is_lexicographic_valuation {m : ℕ} (u : Fin m → ℝ) : Prop := ∃ (r : Fin m → Fin m → Prop), IsStrictTotalOrder (Fin m) r ∧
    ∀ g : Fin m, (∑ h : Fin m with r h g, u h) < u g
