import AFTD.Prelude

/-!
# consensus_clustering_strict_majorities_intersect

Topic: approximation   Node: 7e0476a421cf

Provenance: helper lemma. folklore

Any two subsets of Fin k each having cardinality strictly greater than k / 2 have a nonempty intersection.
-/

/-- Two strict majorities of Fin k have a nonempty intersection. -/
theorem consensus_clustering_strict_majorities_intersect {k : ℕ} (s t : Finset (Fin k))
    (hs : k < 2 * s.card) (ht : k < 2 * t.card) :
    (s ∩ t).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hdisj : Disjoint s t := Finset.disjoint_iff_inter_eq_empty.mpr h
  have hcard : s.card + t.card ≤ k := by
    calc s.card + t.card = (s ∪ t).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
    _ = k := Fintype.card_fin k
  omega
