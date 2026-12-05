import AFTD.Prelude
import AFTD.Kb.Tcs.IteratedFourWheel
import AFTD.Kb.Tcs.SimpleGraphGenusPoly

/-!
# iterated_four_wheel_genus_poly

Topic: combinatorics   Node: 692c385a6b40

Provenance: formalization of a published result. Source: arXiv:2612.06072 after Theorem 1

For any natural number n : ℕ, iterated_four_wheel_genus_poly n is the real genus polynomial simple_graph_genus_poly (iterated_four_wheel n) in Polynomial ℝ of the n-th iterated 4-wheel graph.
-/

open Classical in
/-- The genus polynomial of the iterated 4-wheel graph W_{4,n}. -/
noncomputable def iterated_four_wheel_genus_poly (n : ℕ) : Polynomial ℝ :=
  simple_graph_genus_poly (iterated_four_wheel n)
