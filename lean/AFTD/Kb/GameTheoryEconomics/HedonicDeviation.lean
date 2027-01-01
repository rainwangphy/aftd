import AFTD.Prelude

/-!
# hedonic_deviation

Topic: general_equilibrium   Node: bfc1fa2359b5

Provenance: formalization of a published result. Source: arXiv:2612.44645 Sec. 2

A unilateral deviation by agent i from partition p to partition q moves i to a different coalition in p or to a new singleton coalition, leaving all other agents' coalitions unchanged.
-/

/-- A unilateral deviation by agent i from partition p to partition q. -/
def hedonic_deviation {V : Type*} (p q : Setoid V) (i : V) : Prop := (∀ x y, x ≠ i → y ≠ i → (q.r x y ↔ p.r x y)) ∧
  (((∀ y, y ≠ i → ¬ q.r i y) ∧ (∃ y, y ≠ i ∧ p.r i y)) ∨
   (∃ j, ¬ p.r i j ∧ ∀ y, y ≠ i → (q.r i y ↔ p.r j y)))
