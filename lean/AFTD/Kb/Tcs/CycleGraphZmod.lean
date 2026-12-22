import AFTD.Prelude

/-!
# cycle_graph_zmod

Topic: graphs   Node: f5a07dee8452

Provenance: formalization of a published result. Source: arXiv:2612.30319 Section 1

The undirected cycle graph C_n on vertex set ℤ_n where each vertex i is adjacent to i - 1 and i + 1 modulo n.
-/

/-- The undirected cycle graph C_n on vertex set ZMod n where i is adjacent to i - 1 and i + 1 modulo n. -/
def cycle_graph_zmod (n : ℕ) : SimpleGraph (ZMod n) := SimpleGraph.fromRel (fun i j => j - i = 1 ∨ i - j = 1)
