import AFTD.Prelude

/-!
# partition_congruence_offset

Topic: elementary_number_theory   Node: 2db5d4c9e8f6

Provenance: formalization of a published result. Source: arXiv:2612.39290, Section 1, line 223

The function `partition_congruence_offset : ℕ → ℕ` is defined as 4 for $m = 5$, 5 for $m = 7$, 6 for $m = 11$, and 0 otherwise.
-/

/-- The offset d_m for partition congruences modulo m. -/
def partition_congruence_offset (m : ℕ) : ℕ :=
  if m = 5 then 4 else if m = 7 then 5 else if m = 11 then 6 else 0
