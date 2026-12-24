import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsRuzsaSzemeredi
import AFTD.Kb.Tcs.Order
import AFTD.Kb.Tcs.SimpleGraphIsInducedMatching

/-!
# bipartite_quarter_threshold_induced_matching_four_vertices

Topic: combinatorics   Node: 6b0fc586d2ef

Provenance: helper lemma. arXiv:2612.34390 Sec. Further questions, p. 10

Let V be a finite type with Fintype.card V = 4, and let G be a 2-colorable simple graph on V. If G is a (1, t)-Ruzsa-Szemerédi graph, then t ≤ 4.
-/

/-- Base case N = 4: every 2-colorable (1, t)-Ruzsa-Szemerédi graph on 4 vertices satisfies t ≤ 4. -/
theorem bipartite_quarter_threshold_induced_matching_four_vertices
    {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (hcard : Fintype.card V = 4)
    (hbip : G.Colorable 2)
    (hrs : simple_graph_is_ruzsa_szemeredi G 1 t) :
    t ≤ 4 := by
  classical
  -- Every color class has exactly one edge, so t injects into the edge set.
  have ht_edges : t ≤ G.edgeFinset.card := by
    rcases hrs with ⟨c, hm, hc⟩
    have hne : ∀ i : Fin t, {e : G.edgeSet | c e = i}.Nonempty := by
      intro i
      rw [← Set.ncard_pos]
      rw [hc i]
      norm_num
    let pick : Fin t → G.edgeSet := fun i => Classical.choose (hne i)
    have hpick : ∀ i, c (pick i) = i := fun i => Classical.choose_spec (hne i)
    have hinj : Function.Injective pick := by
      intro i j hij
      rw [← hpick i, ← hpick j, hij]
    have hle : t ≤ Fintype.card G.edgeSet := by
      simpa using Fintype.card_le_of_injective pick hinj
    simpa [SimpleGraph.edgeFinset_card] using hle
  -- A 2-colorable graph on four vertices is bipartite with parts A, B,
  -- and has at most |A| * |B| ≤ 4 edges.
  have hb : G.IsBipartite := hbip
  obtain ⟨s, u, hsu⟩ := hb.exists_isBipartiteWith
  let A : Finset V := s.toFinset
  let B : Finset V := u.toFinset
  have hAB : G.IsBipartiteWith (A : Set V) (B : Set V) := by
    simpa [A, B] using hsu
  have hdisj : Disjoint A B := by
    rw [← Finset.disjoint_coe]
    simpa [A, B] using hAB.disjoint
  have hsumcard : A.card + B.card ≤ 4 := by
    have h := Finset.card_le_univ (A ∪ B)
    rw [hcard] at h
    rw [Finset.card_union_of_disjoint hdisj] at h
    exact h
  have hprod : A.card * B.card ≤ 4 := by
    have ha : A.card ≤ 4 := by omega
    interval_cases A.card <;> omega
  have hdegree_bound : ∀ v ∈ A, G.degree v ≤ B.card := by
    intro v hv
    exact SimpleGraph.isBipartiteWith_degree_le hAB hv
  have hsum_le : ∑ v ∈ A, G.degree v ≤ A.card * B.card := by
    calc
      ∑ v ∈ A, G.degree v ≤ A.card • B.card :=
        Finset.sum_le_card_nsmul A (fun v => G.degree v) B.card hdegree_bound
      _ = A.card * B.card := by simp
  have hedges_le : G.edgeFinset.card ≤ 4 := by
    rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hAB]
    exact hsum_le.trans hprod
  exact ht_edges.trans hedges_le
