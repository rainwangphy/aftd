import AFTD.Prelude
import AFTD.Kb.Physics.TripartiteStateProfile
import AFTD.Kb.Physics.LagrangianSubspaces

/-!
# tripartite_stabilizer_tuple_count

Topic: quantum_mechanics   Node: 6a27aae4c2c3

Provenance: helper lemma. step towards tripartite_stabilizer_graph_ensemble_exact_entropy_likelihood_rule

The number of Lagrangian subspaces L in lagrangian_subspaces p N whose profile is t; the numerator of prob_stabilizer_tuple.
-/

/-- Number of Lagrangian subspaces with profile t. -/
noncomputable def tripartite_stabilizer_tuple_count (p N : ℕ) [Fact p.Prime]
    (A B C : Finset (Fin N)) (t : ℕ × ℕ × ℕ × ℕ) : ℕ := open Classical in
  ((lagrangian_subspaces p N).filter (fun L =>
    tripartite_state_profile p N A B C L = t)).card
