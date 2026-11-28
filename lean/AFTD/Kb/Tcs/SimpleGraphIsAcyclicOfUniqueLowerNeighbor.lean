import AFTD.Prelude

/-!
# simple_graph_isAcyclic_of_unique_lower_neighbor

Topic: graphs   Node: a41bda47239a

Provenance: helper lemma. Helper for the all-k source-graph acyclicity in op309_girth9_acyclic_source_unbounded_switch_cost (OP-309): a forest certificate by a height function.

A simple graph is acyclic if some height function h : V → ℕ separates adjacent vertices and every vertex has at most one neighbour of smaller height.
-/

theorem simple_graph_isAcyclic_of_unique_lower_neighbor {V : Type*} (G : SimpleGraph V)
    (h : V → ℕ) (hne : ∀ u v, G.Adj u v → h u ≠ h v)
    (huniq : ∀ v u w, G.Adj v u → G.Adj v w → h u < h v → h w < h v → u = w) :
    G.IsAcyclic := by
  intro a w hw
  have hl := hw.three_le_length
  have hinj : ∀ i j, i < w.length → j < w.length → w.getVert i = w.getVert j → i = j := by
    intro i j hi hj he
    apply hw.getVert_injOn' _ _ he <;> simp only [Set.mem_ofPred_eq] <;> omega
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range w.length)
    (fun i => h (w.getVert i)) ⟨0, Finset.mem_range.2 (by omega)⟩
  rw [Finset.mem_range] at hm
  have hmax' : ∀ i, i < w.length → h (w.getVert i) ≤ h (w.getVert m) :=
    fun i hi => hmax i (Finset.mem_range.2 hi)
  have hlast : w.getVert w.length = w.getVert 0 := by rw [w.getVert_length, w.getVert_zero]
  -- the next vertex, with a normalised index
  obtain ⟨n', hn', hnadj, hneq⟩ : ∃ n', n' < w.length ∧ G.Adj (w.getVert m) (w.getVert n') ∧
      n' = (if m + 1 = w.length then 0 else m + 1) := by
    by_cases hc : m + 1 = w.length
    · refine ⟨0, by omega, ?_, by simp [hc]⟩
      have := w.adj_getVert_succ (i := m) hm
      rwa [hc, hlast] at this
    · exact ⟨m + 1, by omega, w.adj_getVert_succ hm, by simp [hc]⟩
  obtain ⟨p', hp', hpadj, hpeq⟩ : ∃ p', p' < w.length ∧ G.Adj (w.getVert m) (w.getVert p') ∧
      p' = (if m = 0 then w.length - 1 else m - 1) := by
    by_cases hc : m = 0
    · refine ⟨w.length - 1, by omega, ?_, by simp [hc]⟩
      have := w.adj_getVert_succ (i := w.length - 1) (by omega)
      rw [show w.length - 1 + 1 = w.length by omega, hlast, ← hc] at this
      exact this.symm
    · refine ⟨m - 1, by omega, ?_, by simp [hc]⟩
      have := w.adj_getVert_succ (i := m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at this
      exact this.symm
  have hlt1 : h (w.getVert n') < h (w.getVert m) :=
    lt_of_le_of_ne (hmax' n' hn') (hne _ _ hnadj).symm
  have hlt2 : h (w.getVert p') < h (w.getVert m) :=
    lt_of_le_of_ne (hmax' p' hp') (hne _ _ hpadj).symm
  have heq := hinj _ _ hn' hp' (huniq _ _ _ hnadj hpadj hlt1 hlt2)
  rw [hneq, hpeq] at heq
  split_ifs at heq <;> omega
