import AFTD.Prelude
import AFTD.Kb.Physics.TripartiteStateProfile
import AFTD.Kb.Physics.GraphSubspace
import AFTD.Kb.Physics.TripartiteGraphMatrices

/-!
# tripartite_graph_tuple_count

Topic: quantum_mechanics   Node: c44d5ca6c3c1

Provenance: helper lemma. step towards tripartite_stabilizer_graph_ensemble_exact_entropy_likelihood_rule

The number of Γ in tripartite_graph_matrices p N A B C whose graph subspace has profile t; the numerator of prob_graph_tuple.
-/

/-- Number of tripartite graph matrices whose graph subspace has profile t. -/
noncomputable def tripartite_graph_tuple_count (p N : ℕ) [Fact p.Prime]
    (A B C : Finset (Fin N)) (t : ℕ × ℕ × ℕ × ℕ) : ℕ := open Classical in
  ((tripartite_graph_matrices p N A B C).filter (fun Γ =>
    tripartite_state_profile p N A B C (graph_subspace p N Γ) = t)).card
