import AFTD.Prelude

/-!
# cyclic_colors_x

Topic: combinatorial_games   Node: b6f60953874f

Provenance: formalization of a published result. Source: arXiv:2612.09902 eq. (1)

The sequence x_n defined by x_0 = 0, x_1 = 1, and x_{n+2} = 2*x_{n+1} + 2*x_n for all n ≥ 0.
-/

/-- The characteristic sequence x_n for Cyclic-Colors Tower of Hanoi, satisfying x_0 = 0, x_1 = 1, and x_{n+2} = 2*x_{n+1} + 2*x_n. -/
def cyclic_colors_x : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * cyclic_colors_x (n + 1) + 2 * cyclic_colors_x n
