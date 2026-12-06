import AFTD.Prelude
import AFTD.Kb.Tcs.TerminalGraftMetricHullExactDecomposition
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull

/-!
# unit_terminal_graft_early_span_recognizes_one_hub

Topic: graphs   Node: f2dad6e4b126

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

On a unit tree made by grafting terminal labels at arbitrary sites of a known tree, the normalized early span of a nonempty k-set is k+1 exactly when every label in that set is based at the same site. Singletons use the forced first edge.
-/

open Finset SimpleGraph
namespace SingleHubSpan
private theorem point {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (tree : H.IsTree) (c : V) : tree_metric_hull H {c}={c} := by
  ext z
  rw [tree_metric_hull_mem]
  simp only [mem_singleton,exists_eq_left,dist_self]
  constructor
  · intro h
    exact (tree.connected.dist_eq_zero_iff.mp (by omega : H.dist c z=0)).symm
  · rintro rfl; simp

theorem one_iff {I V : Type*} [Fintype V] [DecidableEq I] [DecidableEq V] (H : SimpleGraph V)
    (ht : H.IsTree) (f : I → V) (S : Finset I) (pos : S.Nonempty) :
    (tree_metric_hull H (S.image f)).card=1 ↔ ∃ c,∀ i∈S,f i=c := by
  constructor
  · intro h
    obtain ⟨c,ce⟩:=card_eq_one.mp h
    refine ⟨c,fun i hi => ?_⟩
    have m:=tree_metric_hull_extensive H (S.image f) (mem_image_of_mem f hi)
    exact mem_singleton.mp (ce ▸ m)
  · rintro ⟨c,hc⟩
    have eq : S.image f={c} := by
      ext y
      rw [mem_singleton]
      constructor
      · rintro h; obtain ⟨i,hi,rfl⟩:=mem_image.mp h; exact hc i hi
      · rintro rfl; obtain ⟨i,hi⟩:=pos; exact mem_image.mpr ⟨i,hi,hc i hi⟩
    rw [eq,point H ht,card_singleton]
end SingleHubSpan

open Finset SimpleGraph SingleHubSpan in
theorem unit_terminal_graft_early_span_recognizes_one_hub {I V : Type*}
    [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] (H : SimpleGraph V)
    (ht : H.IsTree) (f : I → V) (S : Finset I) (pos : S.Nonempty) :
    (if S.card=1 then 2 else (tree_metric_hull (GraftLeaves.graph H f)
      (S.image (Sum.inr : I → V⊕I))).card)=S.card+1 ↔ ∃ c,∀ i∈S,f i=c := by
  classical
  by_cases h : S.card=1
  · obtain ⟨j,rfl⟩:=card_eq_one.mp h
    simp only [card_singleton,if_pos rfl,mem_singleton]
    exact ⟨fun _ => ⟨f j,fun i eq => eq ▸ rfl⟩,fun _ => rfl⟩
  · rw [if_neg h]
    have sz:2≤S.card:=by have := pos.card_pos; omega
    have im : (S.image (Sum.inr : I → V⊕I)).card=S.card:=card_image_of_injective _ Sum.inr_injective
    have g:=terminal_graft_metric_hull_exact_decomposition H f ht.connected (S.image Sum.inr) (by rwa [im])
    have ft : (S.image (Sum.inr : I → V⊕I)).image (GraftLeaves.foot f)=S.image f := by rw [image_image]; rfl
    have right : (S.image (Sum.inr : I → V⊕I)).toRight=S := by ext; simp
    rw [g,card_disjSum,ft,right,←one_iff H ht f S pos]
    omega
