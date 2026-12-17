import AFTD.Prelude
import AFTD.Kb.Tcs.Multigraph

/-!
# multigraph_back_degree

Topic: graphs   Node: a78f46107d60

Provenance: formalization of a published result. Source: arXiv:2612.22875: Lower Bounds on the DP Color Function via Degeneracy

Given a finite multigraph G on vertex type V, an ordering of the vertices given by an explicit bijection ord : V ≃ Fin (Fintype.card V), and a vertex v : V, multigraph_back_degree G ord v is the sum of the edge multiplicities G.mult u v over all u : V with ord u < ord v.
-/

/-- The number of edges incident to v and a vertex preceding v in the ordering. -/
def multigraph_back_degree {V : Type*} [Fintype V] (G : Multigraph V) (ord : V ≃ Fin (Fintype.card V)) (v : V) : ℕ := ∑ u ∈ Finset.univ.filter (fun u => ord u < ord v), G.mult u v
