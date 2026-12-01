import AFTD.Prelude

/-!
# matroid_hidden_dense_bipartite_perfect_matching

Topic: algorithms   Node: b277422d36f3

Provenance: helper lemma. Dense matching lemma for the single-exclusion hidden-class query adversary.

A balanced bipartite graph on m vertices per side has a perfect matching if each vertex misses at most h neighbors and 2h≤m.
-/

theorem matroid_hidden_dense_bipartite_perfect_matching
    (m h : ℕ) (hm : 2*h ≤ m)
    (R : Fin m → Fin m → Prop) [DecidableRel R]
    (rows : ∀ x, m-h ≤ (Finset.univ.filter fun y => R x y).card)
    (cols : ∀ y, m-h ≤ (Finset.univ.filter fun x => R x y).card) :
    ∃ p : Equiv.Perm (Fin m), ∀ x, R x (p x) := by
  classical
  have cover_bound : ∀ s : Finset (Fin m),
      s.card ≤ (Finset.univ.filter fun y => ∃ x ∈ s, R x y).card := by
    intro s
    by_cases hs : s.Nonempty
    · by_cases small : 2*s.card ≤ m
      · obtain ⟨x, hx⟩ := hs
        have hsub : (Finset.univ.filter fun y => R x y) ⊆
            (Finset.univ.filter fun y => ∃ x ∈ s, R x y) := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact ⟨x, hx, hy⟩
        have hcard := Finset.card_le_card hsub
        have hr := rows x
        omega
      · have all : (Finset.univ.filter fun y => ∃ x ∈ s, R x y) = Finset.univ := by
          apply Finset.eq_univ_iff_forall.mpr
          intro y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hn
          have hsub : s ⊆ (Finset.univ.filter fun x => ¬ R x y) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro hxy
            exact hn ⟨x, hx, hxy⟩
          have hc := Finset.card_le_card hsub
          have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun x => R x y)
          have hy := cols y
          simp only [Finset.card_univ, Fintype.card_fin] at hsum
          omega
        rw [all]
        exact Finset.card_le_univ s
    · have empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [empty]
  let neighbors (x : Fin m) : Finset (Fin m) := Finset.univ.filter (R x)
  have cover_union : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion neighbors).card := by
    intro s
    have heq : s.biUnion neighbors = Finset.univ.filter (fun y => ∃ x ∈ s, R x y) := by
      ext y
      simp [neighbors]
    rw [heq]
    exact cover_bound s
  obtain ⟨f, fi, fr⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective neighbors).mp cover_union
  have fs : Function.Surjective f := Finite.surjective_of_injective fi
  refine ⟨Equiv.ofBijective f ⟨fi, fs⟩, ?_⟩
  intro x
  change R x (f x)
  simpa [neighbors] using fr x
