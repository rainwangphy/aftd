import AFTD.Prelude
import AFTD.Kb.Tcs.IsSnark
import AFTD.Kb.Tcs.SimpleGraphIsPolyhedralRotationSystem

/-!
# grunbaum_counterexample_vertex_set

Topic: graphs   Node: 036ff9fc8508

Provenance: formalization of a published result. Source: arXiv:2612.12823 Sec. 5

The set of natural numbers n such that there exists a simple graph G on Fin n and a permutation σ of G.Dart such that G is a snark (is_snark G) and σ is a polyhedral rotation system on G (simple_graph_is_polyhedral_rotation_system G σ).
-/

/-- Set of vertex counts of cubic graphs with a polyhedral embedding and no Tait coloring. -/
def grunbaum_counterexample_vertex_set : Set ℕ :=
  {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (σ : Equiv.Perm G.Dart),
    is_snark G ∧ simple_graph_is_polyhedral_rotation_system G σ}
