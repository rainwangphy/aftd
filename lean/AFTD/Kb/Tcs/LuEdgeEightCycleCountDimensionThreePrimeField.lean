import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LuEdgeEightCycleCountDimensionThree

/-!
# lu_edge_eight_cycle_count_dimension_three_prime_field

Topic: graphs   Node: 264a94f9cc50

Provenance: original. Related work: OP-3535, a question raised here on the count of girth cycles through an edge of D(k,q) (https://doi.org/10.3390/axioms15080626, Problem 1, asks for the edge-girth-regular parameter; the paper does not pose this uniform form). This is the case k = 3 (n = 4, length 8, d = 4) over prime fields as a conjectured exact count, fitted to computed values; nothing here proves it.

For every odd prime p (`[Fact p.Prime]`, p ≠ 2) and every ordered pair of adjacent vertices x, y of `lazebnik_ustimenko_lambda_graph (ZMod p) 3` (the model Lambda_{3,p} of D(3,p)), the number `simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph (ZMod p) 3) x y 8` of cycles of length 8 from x to x whose second vertex is y equals (p - 1)^2 * ((p - 2)^2 + 1), with natural-number subtraction. (This is p^4 - 6 p^3 + ..., the first case k ≡ 3 mod 4, where the main term has the extra factor q; p = 3 is included although there n = 4 > q.)
-/

theorem lu_edge_eight_cycle_count_dimension_three_prime_field (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (x y : {l : Fin (3 + 1) → ZMod p // l 1 = l 2} ⊕ {r : Fin (3 + 1) → ZMod p // r 1 = 0}) (h : (lazebnik_ustimenko_lambda_graph (ZMod p) 3).Adj x y) : simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph (ZMod p) 3) x y 8 = (p - 1) ^ 2 * ((p - 2) ^ 2 + 1) := by
  have e := lu_edge_eight_cycle_count_dimension_three (F:=ZMod p) h
  simpa only [Nat.card_eq_fintype_card,ZMod.card] using e
