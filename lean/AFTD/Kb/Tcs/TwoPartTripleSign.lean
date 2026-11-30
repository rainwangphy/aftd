import AFTD.Prelude

/-!
# two_part_triple_sign

Topic: combinatorics   Node: e7bac70d43c6

Provenance: formalization of a published result. Source: scout/2611-32833-even-quartets-and-the-maximum-density-of-a-simplical-3-cocy.md:150

Given a natural number m, an integer-valued function Z : Fin m → Fin m → ℤ, and a finite set T : Finset (Sum (Fin m) (Fin m)), two_part_triple_sign m Z T is the integer defined as follows: let TA = {a : Fin m | Sum.inl a ∈ T} and TB = {b : Fin m | Sum.inr b ∈ T}; if (TA.card = 3 ∧ TB.card = 0) ∨ (TA.card = 0 ∧ TB.card = 3) then 1, else if TA.card = 1 ∧ TB.card = 2 then -1, else if TA.card = 2 ∧ TB.card = 1 then - ∏ a ∈ TA, ∏ b ∈ TB, Z a b, else 0.
-/

/-- The sign of a triple in the two-part sign matrix construction. -/
def two_part_triple_sign (m : ℕ) (Z : Fin m → Fin m → ℤ) (T : Finset (Sum (Fin m) (Fin m))) : ℤ :=
  let TA := (Finset.univ : Finset (Fin m)).filter (fun a => Sum.inl a ∈ T)
  let TB := (Finset.univ : Finset (Fin m)).filter (fun b => Sum.inr b ∈ T)
  if (TA.card = 3 ∧ TB.card = 0) ∨ (TA.card = 0 ∧ TB.card = 3) then 1
  else if TA.card = 1 ∧ TB.card = 2 then -1
  else if TA.card = 2 ∧ TB.card = 1 then - ∏ a ∈ TA, ∏ b ∈ TB, Z a b
  else 0
