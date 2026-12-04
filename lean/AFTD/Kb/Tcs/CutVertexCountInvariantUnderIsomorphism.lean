import AFTD.Prelude
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.Tcs.G

/-!
# cut_vertex_count_invariant_under_isomorphism

Topic: graphs   Node: ef01b0a3d700

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

A graph isomorphism preserves the number of vertices whose deletion disconnects the induced graph.
-/

section
namespace CutFlower1491


theorem cut_iso {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) :
    cut_vertex_count G=cut_vertex_count H := by
  classical
  unfold cut_vertex_count
  apply Finset.card_bijective e e.toEquiv.bijective
  intro v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,not_congr]
  have hb : Set.BijOn e ({v}ᶜ : Set V) ({e v}ᶜ : Set W) := by
    refine ⟨fun z hz => ?_,e.injective.injOn,fun w hw => ?_⟩
    · simpa only [Set.mem_compl_iff,Set.mem_singleton_iff,EmbeddingLike.apply_eq_iff_eq] using hz
    · refine ⟨e.symm w,?_,e.apply_symm_apply w⟩
      intro h; exact hw (by change w=e v; simpa using congrArg e h)
  exact not_congr (e.induce hb).connected_iff

end CutFlower1491
end

theorem cut_vertex_count_invariant_under_isomorphism {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) :
    cut_vertex_count G=cut_vertex_count H := by exact CutFlower1491.cut_iso G H e
