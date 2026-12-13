import AFTD.Prelude
import AFTD.Kb.Physics.BipartiteCutEntropy
import AFTD.Kb.Physics.LagrangianSubspaces
import AFTD.Kb.Physics.ExtractableGhzContent

/-!
# prob_stabilizer_tuple

Topic: quantum_mechanics   Node: cc69491ad1b4

Provenance: formalization of a published result. Source: arXiv:2608.03102, §III

For a prime p, dimension N, finsets A, B, C of Fin N, and 4-tuple t : ℕ × ℕ × ℕ × ℕ, prob_stabilizer_tuple p N A B C t is the rational number defined as the ratio of the number of Lagrangian subspaces L in lagrangian_subspaces p N with bipartite entropies and extractable GHZ content equal to t to the cardinality of lagrangian_subspaces p N.
-/

/-- Probability of tuple (s_A, s_B, s_C, g) under the uniform stabilizer state ensemble S. -/
noncomputable def prob_stabilizer_tuple (p N : ℕ) [Fact p.Prime] (A B C : Finset (Fin N))
    (t : ℕ × ℕ × ℕ × ℕ) : ℚ := open scoped Classical in
  (((lagrangian_subspaces p N).filter (fun L =>
    (bipartite_cut_entropy p N L A, bipartite_cut_entropy p N L B, bipartite_cut_entropy p N L C,
     extractable_ghz_content p N L A B C) = t)).card : ℚ) /
  (lagrangian_subspaces p N).card
