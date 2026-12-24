import AFTD.Prelude

/-!
# simple_graph_is_one_mod_k_edge_coloring

Topic: graphs   Node: 7950e643c3d6

Provenance: formalization of a published result. Source: arXiv:2612.35798, Section 1

For a finite simple graph G with decidable adjacency on a finite vertex type V with decidable equality, natural numbers k and m, and an edge-coloring c : G.edgeSet → Fin m, c is a 1 mod k edge-coloring if for every vertex v and every color i, the number of edges incident to v colored i is either 0 or satisfies deg ≡ 1 [MOD k].
-/

/-- An edge-coloring of a finite simple graph G with m colors is a 1 mod k edge-coloring if at each vertex, every color class has degree either 0 or congruent to 1 modulo k. -/
def simple_graph_is_one_mod_k_edge_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k m : ℕ) (c : G.edgeSet → Fin m) : Prop := ∀ (v : V) (i : Fin m),
    let deg := (Finset.univ.filter (fun (e : G.edgeSet) => v ∈ e.val ∧ c e = i)).card
    deg = 0 ∨ deg ≡ 1 [MOD k]
