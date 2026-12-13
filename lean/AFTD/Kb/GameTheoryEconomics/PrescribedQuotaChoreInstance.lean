import AFTD.Prelude

/-!
# PrescribedQuotaChoreInstance

Topic: fair_division   Node: e6cb3a180dd0

Provenance: formalization of a published result. Source: arXiv:2612.00556, Sec. 2 and Sec. 4

A prescribed-quota chore allocation instance consists of natural numbers n and m, strictly positive rational costs c : Fin n → Fin m → ℚ, strictly positive rational entitlements α : Fin n → ℚ, and a quota vector q : Fin n → ℕ summing to m.
-/

/-- An instance of the prescribed-quota chore allocation problem with strictly positive rational costs, positive entitlements, and a quota vector summing to the number of chores. -/
structure PrescribedQuotaChoreInstance where
  n : ℕ
  m : ℕ
  c : Fin n → Fin m → ℚ
  c_pos : ∀ i j, 0 < c i j
  α : Fin n → ℚ
  α_pos : ∀ i, 0 < α i
  q : Fin n → ℕ
  q_sum : ∑ i, q i = m
