import AFTD.Prelude

/-!
# op1056_independent_local_replacement

Topic: graphs   Node: abc7967236bb

Provenance: helper lemma.

A maximal independent set can be replaced by a strictly smaller maximal independent set by inserting an outside vertex and removing its neighbors, if at least two are removed and every other uncovered outside vertex retains a neighbor.
-/

theorem op1056_independent_local_replacement
    (V : Type*) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (v : V) (hv : v ∉ C)
    (hind : G.IsIndepSet (C : Set V))
    (hdom : ∀ u, u ∉ C → ∃ c ∈ C, G.Adj u c)
    (hcount : 2 ≤ (C.filter (fun c => G.Adj v c)).card)
    (hprivate : ∀ u, u ∉ C → u ≠ v → ¬ G.Adj u v →
      ∃ c ∈ C, G.Adj u c ∧ ¬ G.Adj v c) :
    let D := insert v (C.filter (fun c => ¬ G.Adj v c))
    G.IsIndepSet (D : Set V) ∧
      (∀ u, u ∉ D → ∃ c ∈ D, G.Adj u c) ∧ D.card < C.card := by
  intro D
  have hv_not_filter : v ∉ C.filter (fun c => ¬ G.Adj v c) := by
    intro h
    exact hv (Finset.mem_filter.1 h).1
  have hDcard : D.card = (C.filter (fun c => ¬ G.Adj v c)).card + 1 := by
    simp [D, Finset.card_insert_of_notMem hv_not_filter]
  have hmemD : ∀ {c : V}, c ∈ D → c = v ∨ c ∈ C.filter (fun c => ¬ G.Adj v c) := by
    intro c hc
    simpa [D] using (Finset.mem_insert.1 hc)
  have hindD : G.IsIndepSet (D : Set V) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro a ha b hb hab
    have ha' := hmemD ha
    have hb' := hmemD hb
    rcases ha' with rfl | haF
    · rcases hb' with rfl | hbF
      · exact (hab rfl).elim
      · exact (Finset.mem_filter.1 hbF).2
    · rcases hb' with rfl | hbF
      · exact fun hadj => (Finset.mem_filter.1 haF).2 ((G.adj_comm b a).2 hadj)
      · have haC : a ∈ C := (Finset.mem_filter.1 haF).1
        have hbC : b ∈ C := (Finset.mem_filter.1 hbF).1
        exact (SimpleGraph.isIndepSet_iff G).1 hind haC hbC hab
  have hdomD : ∀ u, u ∉ D → ∃ c ∈ D, G.Adj u c := by
    intro u huD
    by_cases huv : G.Adj u v
    · exact ⟨v, by simp [D], huv⟩
    · have huv' : ¬ G.Adj v u := fun h => huv ((G.adj_comm v u).1 h)
      have hune : u ≠ v := by
        intro h
        apply huD
        subst h
        simp [D]
      have huC : u ∉ C := by
        intro huC
        have huF : u ∈ C.filter (fun c => ¬ G.Adj v c) :=
          Finset.mem_filter.2 ⟨huC, huv'⟩
        exact huD (by simp [D, huF])
      obtain ⟨c, hcC, huc, hvc⟩ := hprivate u huC hune huv
      refine ⟨c, ?_, huc⟩
      have hcF : c ∈ C.filter (fun c => ¬ G.Adj v c) :=
        Finset.mem_filter.2 ⟨hcC, hvc⟩
      exact by simp [D, hcF]
  have hcardlt : D.card < C.card := by
    rw [hDcard]
    have hsplit := Finset.card_filter_add_card_filter_not (s := C) (p := fun c => G.Adj v c)
    omega
  exact ⟨hindD, hdomD, hcardlt⟩
