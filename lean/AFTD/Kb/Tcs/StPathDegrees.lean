import AFTD.Prelude

/-!
# st_path_degrees

Topic: graphs   Node: acf343641b1d

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md.

In the edge set of a simple path between distinct vertices the endpoints have degree one and every other visited vertex has degree two.
-/

open SimpleGraph SimpleGraph.Walk
open scoped Classical

theorem st_path_degrees {V : Type*} {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath) (u : V) (hu : u ∈ P.support) :
    ({v | P.toSubgraph.Adj u v} : Set V).ncard = if u = x ∨ u = y then 1 else 2 := by
  change (P.toSubgraph.neighborSet u).ncard = _
  have hn : ¬ P.Nil := fun h => xy (hp.nil_iff_eq.mp h)
  split_ifs with e
  · rcases e with rfl | rfl
    · rw [hp.neighborSet_toSubgraph_startpoint hn, Set.ncard_singleton]
    · rw [hp.neighborSet_toSubgraph_endpoint hn, Set.ncard_singleton]
  · obtain ⟨i, hi, bound⟩ := mem_support_iff_exists_getVert.mp hu
    have pos : i ≠ 0 := by
      intro iz
      rw [iz] at hi
      exact e (.inl (hi.symm.trans P.getVert_zero))
    have lt : i < P.length := lt_of_le_of_ne bound (by
      intro il
      rw [il] at hi
      exact e (.inr (hi.symm.trans P.getVert_length)))
    rw [← hi]
    exact hp.ncard_neighborSet_toSubgraph_internal_eq_two pos lt
