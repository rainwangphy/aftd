import AFTD.Prelude

/-!
# bidirected_multigraph_edge_cut

Topic: graphs   Node: 7647f55f3c9e

Provenance: formalization of a published result. Source: Standard definition of the edge cut ∂(S) of a vertex set in a multigraph, as used in arXiv:2612.06685 (Every flow-admissible signed graph has a nowhere-zero 8-flow) (|∂(Y)| ≥ 3 conditions); loops are never in a cut.

bidirected_multigraph_edge_cut: with V E : Type*, [Fintype E], [DecidableEq V] implicit, takes, in this order, src tgt : E → V (the two ends of each edge of a multigraph) and S : Finset V, and returns the Finset E of all edges e with exactly one end in S, i.e. Finset.univ.filter (fun e => ¬ (src e ∈ S ↔ tgt e ∈ S)).
-/

def bidirected_multigraph_edge_cut {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => ¬ (src e ∈ S ↔ tgt e ∈ S)
