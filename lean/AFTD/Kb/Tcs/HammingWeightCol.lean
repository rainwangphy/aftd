import AFTD.Prelude

/-!
# hamming_weight_col

Topic: algebraic_complexity   Node: fd73a3a02501

Provenance: formalization of a published result. Source: arXiv:2612.07975 Section 5.1 -- Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication

The Hamming weight of a column index vector $k \in (\text{Fin } 2)^M$ is the number of coordinates $s$ such that $k(s) \neq 0$.
-/

/-- The Hamming weight of a column index vector in (Fin 2)^M, counting coordinates with nonzero entries. -/
def hamming_weight_col {M : ℕ} (k : Fin M → Fin 2) : ℕ := (Finset.univ.filter (fun s => k s ≠ 0)).card
