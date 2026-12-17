import AFTD.Prelude
import AFTD.Kb.Tcs.MultigraphBackDegree
import AFTD.Kb.Tcs.Multigraph

/-!
# multigraph_coloring_number

Topic: graphs   Node: df45552e7acd

Provenance: formalization of a published result. Source: arXiv:2612.22875: Lower Bounds on the DP Color Function via Degeneracy

The coloring number col(G) of a multigraph G is one plus the minimum d such that there exists a vertex ordering ord : V ≃ Fin (Fintype.card V) with back-degree at most d for every vertex.
-/

/-- The coloring number col(G) of a multigraph. -/
noncomputable def multigraph_coloring_number {V : Type*} [Fintype V] (G : Multigraph V) : ℕ := 1 + sInf { d : ℕ | ∃ ord : V ≃ Fin (Fintype.card V), ∀ v : V, multigraph_back_degree G ord v ≤ d }
