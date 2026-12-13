import AFTD.Prelude

/-!
# chore_eliminated_cost

Topic: fair_division   Node: 62d5c88b5085

Provenance: formalization of a published result. Source: arXiv:2612.00556, Def. 1

Given natural numbers n and m, a cost function c : Fin n → Fin m → ℚ, an agent i : Fin n, and a subset of chores S : Finset (Fin m), chore_eliminated_cost c i S is defined in ℚ as (∑_{j ∈ S} c(i, j)) - Finset.max' (S.image (c i)) (h.image (c i)) if S is nonempty, and 0 otherwise.
-/

/-- The cost of a bundle S to agent i after removing her most costly chore in S, or 0 if S is empty. -/
def chore_eliminated_cost {n m : ℕ} (c : Fin n → Fin m → ℚ) (i : Fin n) (S : Finset (Fin m)) : ℚ := if h : S.Nonempty then (∑ j ∈ S, c i j) - Finset.max' (S.image (c i)) (h.image (c i)) else 0
