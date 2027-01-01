import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeListShortTrailPartition

/-!
# edge_list_short_trail_partition_k5

Topic: algorithms   Node: d43eeb0c0353

Provenance: formalization of a published result. Source: arXiv:2612.42422, Section 6.1, the K₅ example. One of the two square completions with the given initial pair.

The predicate edge_list_short_trail_partition holds for the explicit edge list [(0,1),(1,2),(2,3),(3,0),(0,2),(2,4),(4,0),(1,3),(3,4),(4,1)] of the complete graph on five vertices.
-/

theorem edge_list_short_trail_partition_k5 :
    edge_list_short_trail_partition [(0,1),(1,2),(2,3),(3,0),(0,2),(2,4),(4,0),(1,3),(3,4),(4,1)] := by
  refine ⟨[[s(0,1),s(1,2),s(2,3),s(3,0)], [s(0,2),s(2,4),s(4,0)],
    [s(1,3),s(3,4),s(4,1)]], List.Perm.refl _, ?_⟩
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact Or.inr (Or.inr ⟨0,1,2,3,by decide,rfl⟩)
  · exact Or.inr (Or.inl ⟨0,2,4,by decide,rfl⟩)
  · exact Or.inr (Or.inl ⟨1,3,4,by decide,rfl⟩)
