import AFTD.Prelude
import AFTD.Kb.Tcs.TenVertexNoExternalBisection
import AFTD.Kb.Tcs.FlowerSnark5ExternalBisectionsIntersect
import AFTD.Kb.Tcs.HasExternalBisectionTriple
import AFTD.Kb.Tcs.FlowerSnark5
import AFTD.Kb.Tcs.IsExternalBisection
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.Tcs.FlowerSnark5Vertex
import AFTD.Kb.Tcs.G

/-!
# external_bisection_triple_excludes_both

Topic: graphs   Node: 2639a49355f8

Provenance: helper lemma. OP-3848, the proposed external bisection triple question. Step towards the criterion for cyclically four-edge-connected cubic graphs.

Any finite simple graph admitting an external bisection triple covering every edge at least twice is isomorphic to neither the order-ten pentagon and pentagram graph nor the flower snark J₅.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace CutTriple
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

lemma pull (e : H ≃g G) {c : V → Bool} (h : is_external_bisection G c) :
    is_external_bisection H (c ∘ e) := by
  constructor
  · have r : Fintype.card {w : W // (c ∘ e) w = true} = Fintype.card {v : V // c v = true} :=
      Fintype.card_congr (Equiv.subtypeEquiv e.toEquiv (fun _ => Iff.rfl))
    rw [Fintype.card_subtype,Fintype.card_subtype] at r
    rw [r, Fintype.card_congr e.toEquiv]
    exact h.1
  intro x y z a b u v
  exact e.injective (h.2 _ _ _ (e.map_adj_iff.mpr a) (e.map_adj_iff.mpr b) u v)

end CutTriple

theorem external_bisection_triple_excludes_both {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : has_external_bisection_triple G) :
    ¬ Nonempty (G ≃g op_2378_petersen_graph) ∧ ¬ Nonempty (G ≃g flower_snark_5) := by
  obtain ⟨f,hf,cov⟩ := h
  constructor
  · rintro ⟨e⟩
    exact ten_vertex_no_external_bisection _ (CutTriple.pull e.symm (hf 0))
  rintro ⟨e⟩
  obtain ⟨x,y,a,c,d⟩ := flower_snark_5_external_bisections_intersect _ _
    (CutTriple.pull e.symm (hf 0)) (CutTriple.pull e.symm (hf 1))
  exact (show (0 : Fin 3) ≠ 1 by decide) (cov _ _ (e.symm.map_adj_iff.mpr a) 0 1 c d)
