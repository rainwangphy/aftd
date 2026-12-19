import AFTD.Prelude

/-!
# bivalued_sharp_factor

Topic: fair_division   Node: 241a57b553c4

Provenance: formalization of a published result. Source: arXiv:2612.28336

The function mapping each natural number n to the real number 12/13 if n < 6, and to the real number 10/11 if n ≥ 6.
-/

/-- The conjectured sharp groupwise MMS factor: the real number 12/13 for 4 and 5 agents, and 10/11 for at least 6 agents. -/
noncomputable def bivalued_sharp_factor (n : ℕ) : ℝ := if n < 6 then 12 / 13 else 10 / 11
