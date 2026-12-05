import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op874_ten_vertex_strict_obstruction_graph_properties

Topic: graphs   Node: 032ccc71f3b4

Provenance: helper lemma. Finite obstruction to a strict matching-cut shortcut for OP-874, experiments 43520 and 43523.

The simple graph on vertices 0 through 9 with edges (0,1),(0,2),(0,4),(1,6),(1,8),(2,3),(2,4),(3,6),(3,8),(4,5),(5,7),(5,9),(6,7),(7,9),(8,9) is connected, cubic, and bridgeless, and vertices 0, 2 and 4 form a triangle.
-/

lemma op874_ten_vertex_strict_obstruction_connected_of_reachable_zero {V : Type*} [Nonempty V] (G : SimpleGraph V) (z : V)
    (hz : ∀ v : V, G.Reachable z v) : G.Connected :=
  ⟨fun u v => (hz u).symm.trans (hz v)⟩

lemma op874_ten_vertex_strict_obstruction_not_isBridge_of_not_adj {V : Type*} (G : SimpleGraph V) (hG : G.Connected) (u v : V)
    (h : ¬ G.Adj u v) : ¬ G.IsBridge s(u, v) := by
  intro hb
  have hr : G.Reachable u v := hG.preconnected u v
  have ha : G.Adj u v := hb.reachable_iff_adj.mp hr
  exact h ha

lemma op874_ten_vertex_strict_obstruction_bridge_step :
  let L : Fin 15 → Fin 10 := ![0,0,0,1,1,2,2,3,3,4,5,5,6,7,8]
  let R : Fin 15 → Fin 10 := ![1,2,4,6,8,3,4,6,8,5,7,9,7,9,9]
  let E : Finset (Sym2 (Fin 10)) := Finset.univ.image (fun e : Fin 15 => s(L e,R e))
  let G : SimpleGraph (Fin 10) := SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin 10)))
  (∀ i : Fin 15, ¬ G.IsBridge s(L i, R i)) →
  (∀ u v : Fin 10, ¬ G.Adj u v → ¬ G.IsBridge s(u, v)) →
  (∀ e : Sym2 (Fin 10), ¬ G.IsBridge e) := by
  intro L R E G h1 h2 e
  induction e using Sym2.ind with
  | h u v =>
    by_cases h : G.Adj u v
    · have hmem : s(u, v) ∈ E := h.1
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨i, -, hi⟩
      rw [← hi]
      exact h1 i
    · exact h2 u v h

theorem op874_ten_vertex_strict_obstruction_graph_properties :
  let L : Fin 15 → Fin 10 := ![0,0,0,1,1,2,2,3,3,4,5,5,6,7,8]
  let R : Fin 15 → Fin 10 := ![1,2,4,6,8,3,4,6,8,5,7,9,7,9,9]
  let E : Finset (Sym2 (Fin 10)) := Finset.univ.image (fun e : Fin 15 => s(L e,R e))
  let G : SimpleGraph (Fin 10) := SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin 10)))
  G.Connected ∧ G.IsRegularOfDegree 3 ∧ (∀ e : Sym2 (Fin 10), ¬ G.IsBridge e) ∧
    G.Adj 0 2 ∧ G.Adj 2 4 ∧ G.Adj 4 0 := by
  intro L R E G
  have hconn : G.Connected := by
    apply op874_ten_vertex_strict_obstruction_connected_of_reachable_zero G 0
    decide
  refine ⟨hconn, ?_, ?_, by decide, by decide, by decide⟩
  · dsimp [SimpleGraph.IsRegularOfDegree, SimpleGraph.degree, SimpleGraph.neighborFinset]
    intro v
    fin_cases v <;> decide
  · apply op874_ten_vertex_strict_obstruction_bridge_step
    · intro i
      rw [SimpleGraph.isBridge_iff]
      intro h
      apply h
      match i with
      | 0 => exact ⟨(SimpleGraph.Walk.cons (u := 0) (v := 2) (by decide) (SimpleGraph.Walk.cons (u := 2) (v := 3) (by decide) (SimpleGraph.Walk.cons (u := 3) (v := 6) (by decide) (SimpleGraph.Walk.cons (u := 6) (v := 1) (by decide) SimpleGraph.Walk.nil))))⟩
      | 1 => exact ⟨(SimpleGraph.Walk.cons (u := 0) (v := 4) (by decide) (SimpleGraph.Walk.cons (u := 4) (v := 2) (by decide) SimpleGraph.Walk.nil))⟩
      | 2 => exact ⟨(SimpleGraph.Walk.cons (u := 0) (v := 2) (by decide) (SimpleGraph.Walk.cons (u := 2) (v := 4) (by decide) SimpleGraph.Walk.nil))⟩
      | 3 => exact ⟨(SimpleGraph.Walk.cons (u := 1) (v := 8) (by decide) (SimpleGraph.Walk.cons (u := 8) (v := 3) (by decide) (SimpleGraph.Walk.cons (u := 3) (v := 6) (by decide) SimpleGraph.Walk.nil)))⟩
      | 4 => exact ⟨(SimpleGraph.Walk.cons (u := 1) (v := 6) (by decide) (SimpleGraph.Walk.cons (u := 6) (v := 3) (by decide) (SimpleGraph.Walk.cons (u := 3) (v := 8) (by decide) SimpleGraph.Walk.nil)))⟩
      | 5 => exact ⟨(SimpleGraph.Walk.cons (u := 2) (v := 0) (by decide) (SimpleGraph.Walk.cons (u := 0) (v := 1) (by decide) (SimpleGraph.Walk.cons (u := 1) (v := 6) (by decide) (SimpleGraph.Walk.cons (u := 6) (v := 3) (by decide) SimpleGraph.Walk.nil))))⟩
      | 6 => exact ⟨(SimpleGraph.Walk.cons (u := 2) (v := 0) (by decide) (SimpleGraph.Walk.cons (u := 0) (v := 4) (by decide) SimpleGraph.Walk.nil))⟩
      | 7 => exact ⟨(SimpleGraph.Walk.cons (u := 3) (v := 8) (by decide) (SimpleGraph.Walk.cons (u := 8) (v := 1) (by decide) (SimpleGraph.Walk.cons (u := 1) (v := 6) (by decide) SimpleGraph.Walk.nil)))⟩
      | 8 => exact ⟨(SimpleGraph.Walk.cons (u := 3) (v := 6) (by decide) (SimpleGraph.Walk.cons (u := 6) (v := 1) (by decide) (SimpleGraph.Walk.cons (u := 1) (v := 8) (by decide) SimpleGraph.Walk.nil)))⟩
      | 9 => exact ⟨(SimpleGraph.Walk.cons (u := 4) (v := 0) (by decide) (SimpleGraph.Walk.cons (u := 0) (v := 1) (by decide) (SimpleGraph.Walk.cons (u := 1) (v := 6) (by decide) (SimpleGraph.Walk.cons (u := 6) (v := 7) (by decide) (SimpleGraph.Walk.cons (u := 7) (v := 5) (by decide) SimpleGraph.Walk.nil)))))⟩
      | 10 => exact ⟨(SimpleGraph.Walk.cons (u := 5) (v := 9) (by decide) (SimpleGraph.Walk.cons (u := 9) (v := 7) (by decide) SimpleGraph.Walk.nil))⟩
      | 11 => exact ⟨(SimpleGraph.Walk.cons (u := 5) (v := 7) (by decide) (SimpleGraph.Walk.cons (u := 7) (v := 9) (by decide) SimpleGraph.Walk.nil))⟩
      | 12 => exact ⟨(SimpleGraph.Walk.cons (u := 6) (v := 1) (by decide) (SimpleGraph.Walk.cons (u := 1) (v := 8) (by decide) (SimpleGraph.Walk.cons (u := 8) (v := 9) (by decide) (SimpleGraph.Walk.cons (u := 9) (v := 7) (by decide) SimpleGraph.Walk.nil))))⟩
      | 13 => exact ⟨(SimpleGraph.Walk.cons (u := 7) (v := 5) (by decide) (SimpleGraph.Walk.cons (u := 5) (v := 9) (by decide) SimpleGraph.Walk.nil))⟩
      | 14 => exact ⟨(SimpleGraph.Walk.cons (u := 8) (v := 1) (by decide) (SimpleGraph.Walk.cons (u := 1) (v := 6) (by decide) (SimpleGraph.Walk.cons (u := 6) (v := 7) (by decide) (SimpleGraph.Walk.cons (u := 7) (v := 9) (by decide) SimpleGraph.Walk.nil))))⟩
    · intro u v h
      exact op874_ten_vertex_strict_obstruction_not_isBridge_of_not_adj G hconn u v h
