import AFTD.Prelude

/-!
# hamming_weight_inner

Topic: algebraic_complexity   Node: 3c17cb1c5e93

Provenance: formalization of a published result. Source: arXiv:2612.07975 equation (5) -- Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

The Hamming weight of an inner index vector $j \in (\text{Fin } 3)^M$ is the number of coordinates $s$ such that $j(s) \neq 0$.
-/

/-- The Hamming weight of an inner index vector in (Fin 3)^M, counting coordinates with nonzero entries. -/
def hamming_weight_inner {M : ℕ} (j : Fin M → Fin 3) : ℕ := (Finset.univ.filter (fun s => j s ≠ 0)).card
