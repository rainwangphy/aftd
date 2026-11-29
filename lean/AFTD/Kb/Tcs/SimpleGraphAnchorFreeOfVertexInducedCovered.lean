import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsAnchorFree
import AFTD.Kb.Tcs.SimpleGraphIsVertexInducedCovered

/-!
# simple_graph_anchor_free_of_vertex_induced_covered

Topic: graphs   Node: 9ee544e22773

Provenance: helper lemma. arXiv:2611.32711, Lemma 3.10

If a finite simple graph G is vertex induced G[s]-covered for every non-empty vertex subset s (with 0 < s.card), then G is anchor-free.
-/

/-- A finite simple graph is anchor-free if it is vertex induced covered by all non-empty induced subgraphs. -/
theorem simple_graph_anchor_free_of_vertex_induced_covered {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (h : ∀ s : Finset V, 0 < s.card → simple_graph_is_vertex_induced_covered G (G.induce (s : Set V))) :
    simple_graph_is_anchor_free G := by
  classical
  intro s hs0 hscard hcard1
  have hlt : s.card < (Finset.univ : Finset V).card := by rwa [Finset.card_univ]
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨s', hvs', hiso⟩ := h s hs0 v
  have hs_in : s ∈ Finset.filter (fun s' : Finset V => Nonempty (G.induce (s' : Set V) ≃g G.induce (s : Set V))) Finset.univ := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ s, ⟨SimpleGraph.Iso.refl⟩⟩
  have hs'_in : s' ∈ Finset.filter (fun s' : Finset V => Nonempty (G.induce (s' : Set V) ≃g G.induce (s : Set V))) Finset.univ := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ s', hiso⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
  rw [ha] at hs_in hs'_in
  have hs_eq : s = a := Finset.mem_singleton.mp hs_in
  have hs'_eq : s' = a := Finset.mem_singleton.mp hs'_in
  have : s' = s := hs'_eq.trans hs_eq.symm
  rw [this] at hvs'
  exact hv hvs'
