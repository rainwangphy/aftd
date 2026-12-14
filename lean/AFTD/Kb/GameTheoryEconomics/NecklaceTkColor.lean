import AFTD.Prelude

/-!
# necklace_tk_color

Topic: fair_division   Node: ac9428d518b6

Provenance: formalization of a published result. Source: arXiv:2612.09956 Theorem 3.3

The colouring of the necklace N_{t,k} of length t*(k-1) + t^2, consisting of a block of t beads of colour c for each c ∈ {0, ..., k-2}, followed by a block of t^2 beads of colour k-1.
-/

/-- The colouring of the necklace N_{t,k}: t beads of each colour 0 through k-2 followed by t^2 beads of colour k-1. -/
def necklace_tk_color (t k : ℕ) (i : Fin (t * (k - 1) + t ^ 2)) : ℕ := if i.val < t * (k - 1) then i.val / t else k - 1
