import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanHypercubeGraph

/-!
# boolean_hypercube_graph_edge_set_fintype

Topic: graphs   Node: cc9c5fc6d0a5

Provenance: original. Related work: folklore

For every natural number d, the edge set of the Boolean hypercube graph boolean_hypercube_graph d is a finite type (Fintype (boolean_hypercube_graph d).edgeSet).
-/

/-- Finite type instance on the edge set of the Boolean hypercube graph. -/
instance boolean_hypercube_graph_edge_set_fintype (d : ℕ) :
    Fintype (boolean_hypercube_graph d).edgeSet := by
  have : DecidableRel (boolean_hypercube_graph d).Adj := fun x y => by
    dsimp [boolean_hypercube_graph]
    infer_instance
  infer_instance
