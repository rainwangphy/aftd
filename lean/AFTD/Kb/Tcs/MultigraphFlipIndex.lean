import AFTD.Prelude
import AFTD.Kb.Tcs.Multigraph

/-!
# multigraph_flip_index

Topic: graphs   Node: 31b22f2438d8

Provenance: formalization of a published result. Source: arXiv:2612.22875: Lower Bounds on the DP Color Function via Degeneracy

Given a multigraph G on V and implicit vertices u, v : V, multigraph_flip_index G k is the function sending an index k : Fin (G.mult u v) to the index in Fin (G.mult v u) having the same underlying value k.1.
-/

/-- Flip edge index between endpoints u and v in a multigraph. -/
def multigraph_flip_index {V : Type*} (G : Multigraph V) {u v : V} (k : Fin (G.mult u v)) : Fin (G.mult v u) := ⟨k.1, G.symm u v ▸ k.isLt⟩
