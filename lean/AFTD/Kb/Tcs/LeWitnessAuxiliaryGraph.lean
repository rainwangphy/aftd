import AFTD.Prelude
import AFTD.Kb.Tcs.WitnessAuxiliaryGraph

/-!
# le_witness_auxiliary_graph

Topic: graphs   Node: 4a3238abcf46

Provenance: helper lemma. arXiv:2612.46373, Proposition 2.2 Proof

For any simple graph G on vertex type V and any function W : V → Finset V assigning a finite subset to each vertex, G is a subgraph of the witness auxiliary graph witness_auxiliary_graph G W (i.e. G ≤ witness_auxiliary_graph G W).
-/

/-- The graph G is a subgraph of its witness auxiliary graph Q_W. -/
theorem le_witness_auxiliary_graph {V : Type*} (G : SimpleGraph V) (W : V → Finset V) :
    G ≤ witness_auxiliary_graph G W := fun _ _ hxy => ⟨hxy.ne, Or.inl hxy⟩
