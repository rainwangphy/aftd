import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphDegreeWeight
import AFTD.Kb.GameTheoryEconomics.SumSqSubPosOfNe

/-!
# hypergraph_degree_weight_empty

Topic: combinatorics   Node: 105c6f1376cb

Provenance: helper lemma. arXiv:2612.46904:77-78

For any hypergraph with edge set E and edge weight function w, the total weight of edges meeting the empty set of vertices is zero.
-/

open Finset in
/-- The total weight of edges meeting the empty set of vertices is zero. -/
lemma hypergraph_degree_weight_empty {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) :
    hypergraph_degree_weight E w ∅ = 0 := by first | exact sum_sq_sub_pos_of_ne | (apply sum_sq_sub_pos_of_ne <;> assumption) | (apply sum_sq_sub_pos_of_ne <;> simp_all) | simpa using sum_sq_sub_pos_of_ne | (simp only [hypergraph_degree_weight] at *; first | exact sum_sq_sub_pos_of_ne | (apply sum_sq_sub_pos_of_ne <;> assumption) | (apply sum_sq_sub_pos_of_ne <;> simp_all) | simpa using sum_sq_sub_pos_of_ne)
