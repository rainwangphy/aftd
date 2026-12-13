import AFTD.Prelude

/-!
# quota_surplus

Topic: fair_division   Node: 35f359dab788

Provenance: formalization of a published result. Source: arXiv:2612.00556, Def. 3

Given a natural number n and a quota vector q : Fin n → ℕ, the quota surplus is the sum over all agents i : Fin n of (q i - 1) in ℕ.
-/

/-- The quota surplus S(q) of a quota vector q is the sum over agents of max{q_i - 1, 0}. -/
def quota_surplus {n : ℕ} (q : Fin n → ℕ) : ℕ := ∑ i, (q i - 1)
