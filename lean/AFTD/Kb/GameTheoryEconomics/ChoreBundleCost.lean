import AFTD.Prelude

/-!
# chore_bundle_cost

Topic: fair_division   Node: 223e15cfbafb

Provenance: formalization of a published result. Source: arXiv:2612.00556, Sec. 2

Given natural numbers n and m, a cost matrix c : Fin n → Fin m → ℚ, an agent i : Fin n, and a bundle S : Finset (Fin m), chore_bundle_cost c i S is the rational sum ∑_{j ∈ S} c(i, j).
-/

/-- The additive cost of a bundle S of chores to agent i under cost matrix c. -/
def chore_bundle_cost {n m : ℕ} (c : Fin n → Fin m → ℚ) (i : Fin n) (S : Finset (Fin m)) : ℚ := ∑ j ∈ S, c i j
