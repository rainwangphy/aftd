import AFTD.Prelude

/-!
# is_envy_free_convertible_chores

Topic: fair_division   Node: ba8db1a0a26e

Provenance: formalization of a published result. Source: arXiv:2612.18418 Section 2, Definition 1

Given penalty factor α : ℝ, cost matrix c : Fin n → Fin m → ℝ, converted chores D : Finset (Fin m), and allocation p : Fin n → Fin m → ℝ, the allocation is envy-free if for all agents i and j in Fin n, agent i's total cost for their own bundle ∑ g, p i g * (if g ∈ D then α * c i g else c i g) is at most agent i's cost for agent j's bundle ∑ g, p j g * (if g ∈ D then α * c i g else c i g).
-/

/-- An allocation is envy-free if every agent weakly prefers their own bundle to any other agent's bundle under effective costs. -/
def is_envy_free_convertible_chores {n m : ℕ} (α : ℝ) (c : Fin n → Fin m → ℝ)
    (D : Finset (Fin m)) (p : Fin n → Fin m → ℝ) : Prop := ∀ i j : Fin n,
    (∑ g : Fin m, p i g * (if g ∈ D then α * c i g else c i g)) ≤
    (∑ g : Fin m, p j g * (if g ∈ D then α * c i g else c i g))
