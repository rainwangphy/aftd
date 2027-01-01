import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeListShortTrailPartition
import AFTD.Kb.Tcs.EdgeListShortTrailPartitionAppend

/-!
# edge_list_short_trail_partition_double

Topic: algorithms   Node: d06d01475521

Provenance: helper lemma. Sanity lemma for OP-4661, arXiv:2612.42422, Sections 1 and 6.1.

Doubling each edge of any list of loopless edges gives a short-trail partition into digons.
-/

theorem edge_list_short_trail_partition_double (es : List (ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 ≠ e.2) :
    edge_list_short_trail_partition (es.flatMap fun e => [e,e]) := by
  induction es with
  | nil =>
    exact ⟨[], List.Perm.refl [], by simp⟩
  | cons e es ih =>
    rw [List.flatMap_cons]
    apply edge_list_short_trail_partition_append
    · refine ⟨[[s(e.1,e.2),s(e.1,e.2)]], List.Perm.refl _, ?_⟩
      intro b hb
      exact Or.inl ⟨e.1, e.2, h e (List.mem_cons_self ..), List.mem_singleton.mp hb⟩
    · exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
