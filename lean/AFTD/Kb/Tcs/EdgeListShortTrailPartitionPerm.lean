import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeListShortTrailPartition

/-!
# edge_list_short_trail_partition_perm

Topic: algorithms   Node: aa5709c39d81

Provenance: helper lemma. Sanity lemma for OP-4661, arXiv:2612.42422, Sections 1 and 6.1.

Short-trail partitionability is invariant under permuting edge copies and swapping endpoints, expressed by a permutation of the two lists of unordered pairs.
-/

theorem edge_list_short_trail_partition_perm (es fs : List (ℕ × ℕ))
    (h : (es.map fun e => s(e.1,e.2)).Perm (fs.map fun e => s(e.1,e.2))) :
    edge_list_short_trail_partition es ↔ edge_list_short_trail_partition fs := by
  constructor
  · rintro ⟨bs, p, hb⟩
    exact ⟨bs, p.trans h, hb⟩
  · rintro ⟨bs, p, hb⟩
    exact ⟨bs, p.trans h.symm, hb⟩
