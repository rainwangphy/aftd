import AFTD.Prelude

/-!
# marked_adjacency_sharpness_graph

Topic: graphs   Node: 3f3621414c5c

Provenance: formalization of a published result. Source: arXiv:2612.10969, Theorem 4.1, the graph G* = K_86 ∨ (K_{6,2,1} ∪ K_1), with an explicit vertex labelling chosen here

The simple graph on `Fin 96` defined as `SimpleGraph.fromRel r` (so u, v are adjacent iff u ≠ v and r u v or r v u), where r u v holds iff u.val < 86, or all of: 86 ≤ u.val, u.val < 95, 86 ≤ v.val, v.val < 95, not (u.val < 92 and v.val < 92), not (92 ≤ u.val and u.val < 94 and 92 ≤ v.val and v.val < 94). In words: vertices 0..85 are adjacent to every other vertex (the K_86 joined to the rest); vertices 86..94 form the complete tripartite graph with parts {86,...,91}, {92,93}, {94}; vertex 95 is adjacent only to 0..85. This is the join of K_86 with the disjoint union of K_{6,2,1} and K_1.
-/

def marked_adjacency_sharpness_graph : SimpleGraph (Fin 96) := SimpleGraph.fromRel (fun u v : Fin 96 => u.val < 86 ∨ (86 ≤ u.val ∧ u.val < 95 ∧ 86 ≤ v.val ∧ v.val < 95 ∧ ¬ (u.val < 92 ∧ v.val < 92) ∧ ¬ (92 ≤ u.val ∧ u.val < 94 ∧ 92 ≤ v.val ∧ v.val < 94)))
