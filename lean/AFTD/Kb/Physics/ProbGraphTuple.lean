import AFTD.Prelude
import AFTD.Kb.Physics.BipartiteCutEntropy
import AFTD.Kb.Physics.GraphSubspace
import AFTD.Kb.Physics.TripartiteGraphMatrices
import AFTD.Kb.Physics.ExtractableGhzContent

/-!
# prob_graph_tuple

Topic: quantum_mechanics   Node: 1013a8965c1c

Provenance: formalization of a published result. Source: arXiv:2608.03102, §III

For a prime p, dimension N, finsets A, B, C of Fin N, and 4-tuple t : ℕ × ℕ × ℕ × ℕ, prob_graph_tuple p N A B C t is the rational number defined as the ratio of the number of matrices Γ in tripartite_graph_matrices p N A B C whose graph subspace has bipartite entropies and extractable GHZ content equal to t to the cardinality of tripartite_graph_matrices p N A B C.
-/

/-- Probability of tuple (s_A, s_B, s_C, g) under the tripartite graph state ensemble G. -/
noncomputable def prob_graph_tuple (p N : ℕ) [Fact p.Prime] (A B C : Finset (Fin N))
    (t : ℕ × ℕ × ℕ × ℕ) : ℚ := open scoped Classical in
  (((tripartite_graph_matrices p N A B C).filter (fun Γ =>
    (bipartite_cut_entropy p N (graph_subspace p N Γ) A,
     bipartite_cut_entropy p N (graph_subspace p N Γ) B,
     bipartite_cut_entropy p N (graph_subspace p N Γ) C,
     extractable_ghz_content p N (graph_subspace p N Γ) A B C) = t)).card : ℚ) /
  (tripartite_graph_matrices p N A B C).card
