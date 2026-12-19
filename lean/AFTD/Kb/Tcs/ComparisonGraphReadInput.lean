import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonGraph

/-!
# comparison_graph_read_input

Topic: np_completeness   Node: 8309b39128fe

Provenance: formalization of a published result. Source: scout/2612-29353-programmable-polynomial-graphs-np-completeness-of-andreev-s.md:527

Given a bundled comparison graph G, a map of dedicated input edges input_edge : Fin n → G.E, and a 3-coloring c : G.V → Fin 3, comparison_graph_read_input returns the Boolean function Fin n → Bool mapping each index i to decide (c (G.src (input_edge i)) ≠ c (G.tgt (input_edge i))), reading equality as false and inequality as true.
-/

/-- Extract a Boolean input vector from a 3-coloring of a comparison graph using dedicated input edges. -/
def comparison_graph_read_input {n : ℕ} (G : ComparisonGraph) (input_edge : Fin n → G.E)
    (c : G.V → Fin 3) : Fin n → Bool := fun i => decide (c (G.src (input_edge i)) ≠ c (G.tgt (input_edge i)))
