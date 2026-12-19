import AFTD.Prelude
import AFTD.Kb.Tcs.GraphHasPropertyP
import AFTD.Kb.Tcs.GraphPropertyPEdgeAdditionCounterexamples

/-!
# not_graph_property_p_edge_addition_conjecture

Topic: graphs   Node: 2c4ddc96ef7e

Provenance: original. Related work: OP-3804, refuting Conjecture 2 of arXiv:2612.24884. Section 4 proves special cases including trees and cycles. The ten-vertex graph before addition is from arXiv:2608.09869 Theorem 4.1 and Section 4.2. The obstruction after adding the hub edge applies to every possible realizing matrix.

In any universe, the following universal assertion is false. For every finite type V in that universe with decidable equality, every simple graph G on V with property (P), and every two distinct nonadjacent vertices u and v of G, adjoining the single undirected edge {u,v} to G gives a graph with property (P). Here property (P) means there exists an invertible real symmetric matrix with precisely the given off-diagonal adjacency pattern and zero diagonal in its inverse.
-/

private lemma property_p_pullback_reindex
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (G : SimpleGraph W) (H : SimpleGraph V)
    (adj : ∀ i j, H.Adj i j ↔ G.Adj (e i) (e j))
    (g : graph_has_property_p G) : graph_has_property_p H := by
  obtain ⟨A,hs,ha,hu,hd⟩ := g
  refine ⟨A.submatrix e e,?_,?_,(Matrix.isUnit_submatrix_equiv e e).mpr hu,?_⟩
  · change A.transpose.submatrix e e = _
    rw [hs]
  · intro i j ne
    exact (ha _ _ (e.injective.ne ne)).trans (adj i j).symm
  · rw [Matrix.inv_submatrix_equiv]
    exact fun i => hd (e i)

theorem not_graph_property_p_edge_addition_conjecture :
    ¬ (∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (_ : graph_has_property_p G) (u v : V) (_ : u ≠ v) (_ : ¬ G.Adj u v),
    graph_has_property_p (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)})) := by
  intro h
  obtain ⟨G,_,hp,u,v,ne,miss,bad⟩ := graph_property_p_edge_addition_counterexamples 3 le_rfl
  specialize h (ULift ((Fin 3 ⊕ Fin 2) ⊕ (Fin 3 ⊕ Fin 2))) (G.comap ULift.down)
    (property_p_pullback_reindex Equiv.ulift G _ (fun _ _ => Iff.rfl) hp)
    (ULift.up u) (ULift.up v) (fun e => ne (congrArg ULift.down e)) miss
  apply bad
  refine property_p_pullback_reindex Equiv.ulift.symm _ _ ?_ h
  intro i j
  simp [SimpleGraph.sup_adj, SimpleGraph.comap_adj, SimpleGraph.fromEdgeSet_adj]
