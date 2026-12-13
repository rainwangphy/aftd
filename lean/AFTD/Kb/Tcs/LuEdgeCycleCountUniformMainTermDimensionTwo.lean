import AFTD.Prelude
import AFTD.Kb.Tcs.LuEdgeSixCycleCountDimensionTwo
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph

/-!
# lu_edge_cycle_count_uniform_main_term_dimension_two

Topic: graphs   Node: fdc7b7d5cc43

Provenance: helper lemma. Consequence of lu_edge_six_cycle_count_dimension_two; the k = 2 instance (n = 3, d = 3) of the main statement lu_edge_cycle_count_uniform_main_term of OP-3535.

The case k = 2 of OP-3535 with constant C = 2, in every characteristic: for every finite field F with q = Nat.card F and adjacent vertices x, y of `lazebnik_ustimenko_lambda_graph F 2`, the number of 6-cycles from x with second vertex y differs from q^3 by at most 2 * 3 * q^2 (as integers).
-/

theorem lu_edge_cycle_count_uniform_main_term_dimension_two (F : Type*) [Field F] [Finite F] (x y : {l : Fin (2 + 1) → F // l 1 = l 2} ⊕ {r : Fin (2 + 1) → F // r 1 = 0}) (h : (lazebnik_ustimenko_lambda_graph F 2).Adj x y) : |((simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F 2) x y 6 : ℕ) : ℤ) - (Nat.card F : ℤ) ^ 3| ≤ 2 * 3 * (Nat.card F : ℤ) ^ 2 := by
  have h1 := lu_edge_six_cycle_count_dimension_two F x y h
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  obtain ⟨m, hm⟩ : ∃ m, Nat.card F = m + 2 := ⟨Nat.card F - 2, by omega⟩
  rw [h1, hm]
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1, e2, abs_le]
  push_cast
  constructor <;> nlinarith [sq_nonneg (m : ℤ), Int.natCast_nonneg m, mul_nonneg (Int.natCast_nonneg m) (sq_nonneg (m : ℤ))]
