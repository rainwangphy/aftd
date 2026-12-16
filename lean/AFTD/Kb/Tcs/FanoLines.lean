import AFTD.Prelude

/-!
# fanoLines

Topic: graphs   Node: f42525704883

Provenance: formalization of a published result. Source: folklore

The function `fanoLines : Fin 7 → List (Fin 7)` mapping each line index in `Fin 7` to its three incident points in `Fin 7`: 0 to [0, 1, 2], 1 to [0, 3, 4], 2 to [0, 5, 6], 3 to [1, 3, 5], 4 to [1, 4, 6], 5 to [2, 3, 6], and 6 to [2, 4, 5].
-/

/-- The 7 lines of the Fano plane PG(2, 2). -/
def fanoLines : Fin 7 → List (Fin 7)
  | 0 => [0, 1, 2]
  | 1 => [0, 3, 4]
  | 2 => [0, 5, 6]
  | 3 => [1, 3, 5]
  | 4 => [1, 4, 6]
  | 5 => [2, 3, 6]
  | 6 => [2, 4, 5]
