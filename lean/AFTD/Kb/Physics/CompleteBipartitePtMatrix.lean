import AFTD.Prelude
import AFTD.Kb.Physics.CompleteBipartiteIndex
import AFTD.Kb.Physics.CompleteBipartiteEdgeDiff

/-!
# complete_bipartite_pt_matrix

Topic: quantum_mechanics   Node: 6c09f0a3a0ac

Provenance: helper lemma. step towards op_2906_randomized_complete_bipartite_negativity_rare_failure_sqrt_law

The partial transpose of the randomized K_{m,m} graph state density matrix: its (x,y) entry is 4^{-m} (1-2p)^{r(x,y)}, where r(x,y) is the number of edges at which the two partial-transpose edge characters disagree. Equivalently each edge independently contributes a factor 1 if it agrees and 1-2p if it disagrees.
-/

/-- Explicit entrywise form of the partial transpose of the randomized K_{m,m} graph state. -/
noncomputable def complete_bipartite_pt_matrix (m : ℕ) (p : ℝ) : Matrix (complete_bipartite_index m) (complete_bipartite_index m) ℂ := Matrix.of fun x y => ((1 / 4 : ℂ) ^ m) * ((1 - 2 * (p : ℂ)) ^ (∑ e : Fin m × Fin m, complete_bipartite_edge_diff x y e))
