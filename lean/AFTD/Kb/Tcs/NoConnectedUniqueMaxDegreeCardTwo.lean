import AFTD.Prelude

/-!
# no_connected_unique_max_degree_card_two

Topic: graphs   Node: e3a76d8aae92

Provenance: helper lemma. folklore

Every connected simple graph on a 2-element vertex set fails to have a unique vertex of maximum degree.
-/

open scoped Classical

theorem no_connected_unique_max_degree_card_two_degree_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x y : V) (hxy : x ≠ y) (huniv : (Finset.univ : Finset V) = {x, y}) :
    G.degree x = G.degree y := by
  have hu (z : V) : z = x ∨ z = y := by
    have := Finset.mem_univ z
    rw [huniv, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  by_cases h : G.Adj x y
  · have hx : G.neighborFinset x = {y} := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      rcases hu z with hz | hz
      · rw [hz]; simp [hxy]
      · rw [hz]; simp [h]
    have hy : G.neighborFinset y = {x} := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      rcases hu z with hz | hz
      · rw [hz]; simp [h.symm]
      · rw [hz]; simp [hxy.symm]
    rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hx, hy]
    rw [Finset.card_singleton, Finset.card_singleton]
  · have hx : G.neighborFinset x = ∅ := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty]
      rcases hu z with hz | hz
      · rw [hz]; simp
      · rw [hz]; simp [h]
    have hy : G.neighborFinset y = ∅ := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty]
      rcases hu z with hz | hz
      · rw [hz]; simp; exact fun h' => h h'.symm
      · rw [hz]; simp
    rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hx, hy]

open scoped Classical in
/-- Every connected simple graph on 2 vertices has no unique maximum degree. -/
theorem no_connected_unique_max_degree_card_two {V : Type*} [Fintype V]
    (hV : Fintype.card V = 2) (G : SimpleGraph V) (hconn : G.Connected) :
    ¬ ∃! v : V, ∀ u : V, G.degree u ≤ G.degree v := by
  have _ := hconn
  obtain ⟨x, y, hxy, huniv⟩ := (Finset.card_eq_two (s := (Finset.univ : Finset V))).mp hV
  have hdeg := no_connected_unique_max_degree_card_two_degree_eq G x y hxy huniv
  have hu (z : V) : z = x ∨ z = y := by
    have := Finset.mem_univ z
    rw [huniv, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  have hx_max : ∀ u : V, G.degree u ≤ G.degree x := by
    intro u
    rcases hu u with rfl | rfl
    · exact le_rfl
    · rw [hdeg]
  have hy_max : ∀ u : V, G.degree u ≤ G.degree y := by
    intro u
    rcases hu u with rfl | rfl
    · rw [← hdeg]
    · exact le_rfl
  rintro ⟨v, hv, huniq⟩
  have hvx : x = v := huniq x hx_max
  have hvy : y = v := huniq y hy_max
  subst hvx hvy
  exact hxy rfl
