import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeListShortTrailPartition

/-!
# edge_list_short_trail_partition_append

Topic: algorithms   Node: f087e5bf3130

Provenance: helper lemma. Sanity lemma for OP-4661, arXiv:2612.42422, Sections 1 and 6.1.

Concatenating two edge lists with short-trail partitions gives an edge list with a short-trail partition, even when the two graphs share vertices.
-/

theorem edge_list_short_trail_partition_append (es fs : List (ℕ × ℕ))
    (he : edge_list_short_trail_partition es) (hf : edge_list_short_trail_partition fs) :
    edge_list_short_trail_partition (es ++ fs) := by
  obtain ⟨bs, pb, hb⟩ := he
  obtain ⟨cs, pc, hc⟩ := hf
  refine ⟨bs ++ cs, ?_, ?_⟩
  · rw [List.flatten_append, List.map_append]
    exact pb.append pc
  · intro b h
    exact (List.mem_append.mp h).elim (hb b) (hc b)
