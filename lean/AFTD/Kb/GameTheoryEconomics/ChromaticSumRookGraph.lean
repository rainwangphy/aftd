import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ChromaticSumBoxProdCompleteGraph
import AFTD.Kb.GameTheoryEconomics.ChromaticSum

/-!
# chromatic_sum_rook_graph

Topic: combinatorial_games   Node: 5a3d3fced2c4

Provenance: formalization of a published result. Source: arXiv:2612.32287, note after Conjecture 3.10

For all positive integers m and n with m ≤ n, the chromatic sum of the Cartesian product of complete graphs completeGraph (Fin m) □ completeGraph (Fin n) equals m * Nat.choose (n + 1) 2.
-/

open SimpleGraph in
/-- The chromatic sum of the rook graph K_m □ K_n equals m * (n + 1 choose 2) for all positive integers m ≤ n. -/
theorem chromatic_sum_rook_graph
    (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    chromaticSum (completeGraph (Fin m) □ completeGraph (Fin n)) = m * (n + 1).choose 2 := by first | exact chromatic_sum_box_prod_complete_graph | (apply chromatic_sum_box_prod_complete_graph <;> assumption) | (apply chromatic_sum_box_prod_complete_graph <;> simp_all) | simpa using chromatic_sum_box_prod_complete_graph | (simp only [chromaticSum] at *; first | exact chromatic_sum_box_prod_complete_graph | (apply chromatic_sum_box_prod_complete_graph <;> assumption) | (apply chromatic_sum_box_prod_complete_graph <;> simp_all) | simpa using chromatic_sum_box_prod_complete_graph)
