import AFTD.Prelude
import AFTD.Kb.Physics.CompleteBipartitePtMatrix
import AFTD.Kb.Physics.CompleteBipartiteEdgeDiff
import AFTD.Kb.Physics.CompleteBipartiteIndex

/-!
# complete_bipartite_pt_first_order

Topic: quantum_mechanics   Node: d4a629452018

Provenance: helper lemma. step towards op_2906_randomized_complete_bipartite_negativity_rare_failure_sqrt_law

The first-order matrix B_m of the partial transpose along p = 1 - ε: its (x,y) entry is -2 r(x,y) times the (x,y) entry of the p = 1 matrix, where r(x,y) is the number of disagreeing edges.
-/

/-- Directional derivative of the partial transpose at p = 1 along p = 1 - ε. -/
noncomputable def complete_bipartite_pt_first_order (m : ℕ) : Matrix (complete_bipartite_index m) (complete_bipartite_index m) ℂ := Matrix.of fun x y => (-(2 : ℂ) * ((∑ e : Fin m × Fin m, complete_bipartite_edge_diff x y e) : ℂ)) * complete_bipartite_pt_matrix m 1 x y
