import AFTD.Prelude
import AFTD.Kb.Tcs.ArrayValues
import AFTD.Kb.Tcs.ListSortingCost

/-!
# online_sorting_cost

Topic: online_algorithms   Node: f435b1e1bab2

Provenance: original. Related work: arXiv:2610.15438, Eq. (1)

For arrival values y : Fin n → ℝ placed into cells p : Fin n → Fin m of an array of size m, online_sorting_cost y p is the list sorting cost of the list of non-empty array cells in index order, obtained by filterMap with array_values y p on List.finRange m.
-/

/-- The cost of placing n elements into an array of size m, skipping empty cells. -/
noncomputable def online_sorting_cost {n m : ℕ} (y : Fin n → ℝ) (p : Fin n → Fin m) : ℝ := list_sorting_cost ((List.finRange m).filterMap (array_values y p))
