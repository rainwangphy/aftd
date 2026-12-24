import AFTD.Prelude

/-!
# doubling_step

Topic: combinatorial_games   Node: a02c167b836e

Provenance: formalization of a published result. Source: arXiv:2612.34504, Definition 1.1 (Doubling rule)

Given a natural number k, a function d : Fin k → ℕ, and indices i, j : Fin k, doubling_step d i j is the function Fin k → ℕ mapping each m : Fin k to: d i - d j if m = i, 2 * d j if m ≠ i and m = j, and d m otherwise.
-/

/-- The state resulting from a doubling move from field i to field j on a distribution d. -/
def doubling_step {k : ℕ} (d : Fin k → ℕ) (i j : Fin k) : Fin k → ℕ := fun m => if m = i then d i - d j else if m = j then 2 * d j else d m
