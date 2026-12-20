import AFTD.Prelude

/-!
# ef1_repair_curve_branch

Topic: fair_division   Node: cd713936bdf3

Provenance: formalization of a published result. Source: arXiv:2612.18859, OP-4061

The k-th branch B_k(d) of the EF1 discount repair envelope: B_2(d) = d + 2, and for an even integer k ≥ 4, B_k(d) = min(d + k, (2d - k)(k - 1) / (k - 2)).
-/

/-- Branch B_k(d) of the EF1 single discount repair curve. -/
noncomputable def ef1_repair_curve_branch (d : ℝ) (k : ℕ) : ℝ :=
  if k = 2 then d + 2
  else min (d + (k : ℝ)) ((2 * d - (k : ℝ)) * ((k : ℝ) - 1) / ((k : ℝ) - 2))
