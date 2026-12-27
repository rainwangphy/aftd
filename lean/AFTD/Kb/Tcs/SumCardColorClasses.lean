import AFTD.Prelude

/-!
# sum_card_color_classes

Topic: graphs   Node: 92b860ce9ee6

Provenance: helper lemma. arXiv:2612.41282, Section 2

For any finite set of vertices $V$ and any assignment of a subset of an $m$-element color palette to each vertex, the sum over all $m$ colors of the cardinality of each color class equals the sum over all vertices of the number of colors assigned to each vertex.
-/

/-- The sum of the sizes of the color classes equals the sum of the numbers of colors assigned to the vertices. -/
theorem sum_card_color_classes {V : Type*} [Fintype V] {m : ℕ} (C : V → Finset (Fin m)) :
    ∑ c : Fin m, (Finset.univ.filter (fun v => c ∈ C v)).card = ∑ v : V, (C v).card := by
  classical
  have h1 (v : V) : (C v).card = ∑ c : Fin m, if c ∈ C v then 1 else 0 := by
    rw [← Finset.sum_filter]
    have : (Finset.univ.filter (fun c => c ∈ C v)) = C v :=
      Finset.filter_mem_eq_of_subset (Finset.subset_univ (C v))
    rw [this, Finset.card_eq_sum_ones]
  have h2 (c : Fin m) : (Finset.univ.filter (fun v => c ∈ C v)).card = ∑ v : V, if c ∈ C v then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [h1, h2]
  exact Finset.sum_comm
