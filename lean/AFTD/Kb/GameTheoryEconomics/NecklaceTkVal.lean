import AFTD.Prelude

/-!
# necklace_tk_val

Topic: fair_division   Node: 1f7d98d72e58

Provenance: formalization of a published result. Source: arXiv:2612.09956 Theorem 3.3

The valuation on the necklace N_{t,k} of length t*(k-1) + t^2 which equals 1 on the last t beads and 0 elsewhere.
-/

/-- The valuation on N_{t,k}: 1 on the last t beads and 0 elsewhere. -/
def necklace_tk_val (t k : ℕ) (i : Fin (t * (k - 1) + t ^ 2)) : ℝ := if t * (k - 1) + t ^ 2 - t ≤ i.val then 1 else 0
