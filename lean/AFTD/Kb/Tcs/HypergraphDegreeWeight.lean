import AFTD.Prelude

/-!
# hypergraph_degree_weight

Topic: combinatorics   Node: 92a7e87e602f

Provenance: formalization of a published result. Source: arXiv:2612.46904:77-78

For a hypergraph with edge set E, edge weight function w, and a subset of vertices X, the degree weight d_H(X) is the total weight of edges in E that meet X (have nonempty intersection with X).
-/

open Finset in
/-- The total weight of edges in E that have nonempty intersection with X. -/
def hypergraph_degree_weight {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) (X : Finset V) : ℝ := ∑ e ∈ E.filter (fun e => (e ∩ X).Nonempty), w e
