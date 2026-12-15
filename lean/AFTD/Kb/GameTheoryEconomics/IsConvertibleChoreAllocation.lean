import AFTD.Prelude

/-!
# is_convertible_chore_allocation

Topic: fair_division   Node: e40461833370

Provenance: formalization of a published result. Source: arXiv:2612.18418 Section 2

Given agents Fin n, chores Fin m, and a subset of converted chores D : Finset (Fin m), a mixed allocation p : Fin n → Fin m → ℝ is valid if all shares p i g are nonnegative, every chore g has total share ∑ i, p i g = 1 across all agents, and every unconverted chore g ∉ D is integrally allocated with p i g ∈ {0, 1} for all i.
-/

/-- A mixed chore allocation with converted subset D is nonnegative, sums to 1 per chore, and is integral on unconverted chores. -/
def is_convertible_chore_allocation {n m : ℕ} (D : Finset (Fin m)) (p : Fin n → Fin m → ℝ) : Prop := (∀ i g, 0 ≤ p i g) ∧ (∀ g, ∑ i, p i g = 1) ∧ (∀ g ∉ D, ∀ i, p i g = 0 ∨ p i g = 1)
