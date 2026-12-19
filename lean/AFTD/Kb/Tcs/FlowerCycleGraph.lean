import AFTD.Prelude
import AFTD.Kb.Tcs.StarStripGraph

/-!
# flower_cycle_graph

Topic: graphs   Node: a814c06b690b

Provenance: helper lemma. OP-3848, generalizing the five-star exception to study external bisections.

The graph on n stars obtained by joining leaves in three paths in index order, closing path 1 into a cycle and joining the last vertex of each of paths 2 and 3 to the first of the other. For odd n at least five this describes the flower snark with n stars.
-/

/-- The graph on n stars obtained by joining leaves in three paths in index order, closing path 1 into a cycle and joining the last vertex of each of paths 2 and 3 to the first of the other. For odd n at least five this describes the flower snark with n stars. -/
def flower_cycle_graph (n : ℕ) : SimpleGraph (Fin n × Fin 4) :=
  star_strip_graph n (fun a b => (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))
