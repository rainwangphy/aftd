import AFTD.Prelude
import AFTD.Kb.Tcs.Op309Girth5TwelveGraph
import AFTD.Kb.Tcs.Op309UncoloredAlmostStarForest
import AFTD.Kb.Tcs.SimpleGraphEdgeIsRich
import AFTD.Kb.Tcs.Op309Girth5FiveCliquePaletteObstruction
import AFTD.Kb.Tcs.MaxDegreeLeTwoExistsRichNeighborFiveColoring

/-!
# op309_girth5_spanning_p3_forest_noncolorable

Topic: graphs   Node: 32c8797cbac6

Provenance: helper lemma. OP-309; girth-five fixed-P3 obstruction, experiments 41671, 41673, 41674, 41678 and 41684.

The displayed graph has a spanning totally edge-dominating P3 forest for which no proper five-edge-coloring makes all selected edges rich.
-/

private def op309_girth5_spanning_p3_forest_noncolorable_edges_list : List (ℕ × ℕ) :=
  [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 11), (2, 6), (2, 8), (2, 10), (3, 7), (3, 9), (3, 10),
   (4, 8), (4, 9), (4, 11), (5, 10), (5, 11), (6, 9)]

private instance op309_girth5_spanning_p3_forest_noncolorable_adjDec :
    DecidableRel op309_girth5_twelve_graph.Adj :=
  fun u v =>
    inferInstanceAs (Decidable ((u.val, v.val) ∈ op309_girth5_spanning_p3_forest_noncolorable_edges_list ∨
      (v.val, u.val) ∈ op309_girth5_spanning_p3_forest_noncolorable_edges_list))

private def op309_girth5_spanning_p3_forest_noncolorable_R_list : List (Sym2 (Fin 12)) :=
  [s(0,5), s(0,7), s(1,6), s(1,11), s(2,10), s(3,10), s(4,8), s(4,9)]

private def op309_girth5_spanning_p3_forest_noncolorable_R : Finset op309_girth5_twelve_graph.edgeSet :=
  Finset.univ.filter (fun e => e.1 ∈ op309_girth5_spanning_p3_forest_noncolorable_R_list)

private def op309_girth5_spanning_p3_forest_noncolorable_ed (u v : Fin 12)
    (h : op309_girth5_twelve_graph.Adj u v := by decide) :
    op309_girth5_twelve_graph.edgeSet := ⟨s(u,v), h⟩

private def op309_girth5_spanning_p3_forest_noncolorable_e2 := op309_girth5_spanning_p3_forest_noncolorable_ed 0 8
private def op309_girth5_spanning_p3_forest_noncolorable_e3 := op309_girth5_spanning_p3_forest_noncolorable_ed 1 6
private def op309_girth5_spanning_p3_forest_noncolorable_e4 := op309_girth5_spanning_p3_forest_noncolorable_ed 1 7
private def op309_girth5_spanning_p3_forest_noncolorable_e5 := op309_girth5_spanning_p3_forest_noncolorable_ed 1 11
private def op309_girth5_spanning_p3_forest_noncolorable_e6 := op309_girth5_spanning_p3_forest_noncolorable_ed 2 6
private def op309_girth5_spanning_p3_forest_noncolorable_e7 := op309_girth5_spanning_p3_forest_noncolorable_ed 2 8
private def op309_girth5_spanning_p3_forest_noncolorable_e8 := op309_girth5_spanning_p3_forest_noncolorable_ed 2 10
private def op309_girth5_spanning_p3_forest_noncolorable_e10 := op309_girth5_spanning_p3_forest_noncolorable_ed 3 9
private def op309_girth5_spanning_p3_forest_noncolorable_e11 := op309_girth5_spanning_p3_forest_noncolorable_ed 3 10
private def op309_girth5_spanning_p3_forest_noncolorable_e12 := op309_girth5_spanning_p3_forest_noncolorable_ed 4 8
private def op309_girth5_spanning_p3_forest_noncolorable_e13 := op309_girth5_spanning_p3_forest_noncolorable_ed 4 9
private def op309_girth5_spanning_p3_forest_noncolorable_e14 := op309_girth5_spanning_p3_forest_noncolorable_ed 4 11
private def op309_girth5_spanning_p3_forest_noncolorable_e15 := op309_girth5_spanning_p3_forest_noncolorable_ed 5 10
private def op309_girth5_spanning_p3_forest_noncolorable_e16 := op309_girth5_spanning_p3_forest_noncolorable_ed 5 11
private def op309_girth5_spanning_p3_forest_noncolorable_e17 := op309_girth5_spanning_p3_forest_noncolorable_ed 6 9

private lemma op309_girth5_spanning_p3_forest_noncolorable_neq_step
    (c : op309_girth5_twelve_graph.lineGraph.Coloring (Fin 5))
    (hc : ∀ e ∈ op309_girth5_spanning_p3_forest_noncolorable_R, simple_graph_edge_is_rich op309_girth5_twelve_graph c e)
    (f g : op309_girth5_twelve_graph.edgeSet)
    (h : op309_girth5_twelve_graph.lineGraph.Adj f g ∨
         ∃ r ∈ op309_girth5_spanning_p3_forest_noncolorable_R,
           op309_girth5_twelve_graph.lineGraph.Adj r f ∧
           op309_girth5_twelve_graph.lineGraph.Adj r g ∧ f ≠ g := by decide) :
    c f ≠ c g := by
  rcases h with hadj | ⟨r, hr, hrf, hrg, hfg⟩
  · exact c.valid hadj
  · exact hc r hr f g hrf hrg hfg

theorem op309_girth5_spanning_p3_forest_noncolorable :
  ∃ R : Finset op309_girth5_twelve_graph.edgeSet,
    op309_uncolored_almost_star_forest op309_girth5_twelve_graph R ∧
    (∀ v : Fin 12, (R.filter fun e => v ∈ e.1).card ≤ 2) ∧
    (∀ e ∈ R, ¬ ∃ a b : Fin 12, e.1 = s(a,b) ∧
      (R.filter fun f => a ∈ f.1).card = 2 ∧
      (R.filter fun f => b ∈ f.1).card = 2) ∧
    (∀ v : Fin 12, ∃ e ∈ R, v ∈ e.1) ∧
    (∀ e : op309_girth5_twelve_graph.edgeSet,
      (∃ f, op309_girth5_twelve_graph.lineGraph.Adj e f) →
      ∃ f ∈ R, op309_girth5_twelve_graph.lineGraph.Adj e f) ∧
    (∀ c : op309_girth5_twelve_graph.lineGraph.Coloring (Fin 5),
      ¬ ∀ e ∈ R, simple_graph_edge_is_rich op309_girth5_twelve_graph c e) := by
  refine ⟨op309_girth5_spanning_p3_forest_noncolorable_R, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    fin_cases he <;> decide
  · intro a b d
    revert a b d
    decide
  · intro e0 h0 e1 h1 e2 h2 e3 h3
    fin_cases h0 <;> fin_cases h1 <;> fin_cases h2 <;> fin_cases h3 <;> decide
  · intro v
    fin_cases v <;> decide
  · intro e he
    fin_cases he <;> decide
  · intro v
    fin_cases v <;> decide
  · intro e _
    revert e
    decide
  · intro c hc
    have hclique : ([c op309_girth5_spanning_p3_forest_noncolorable_e6,
                     c op309_girth5_spanning_p3_forest_noncolorable_e3,
                     c op309_girth5_spanning_p3_forest_noncolorable_e17,
                     c op309_girth5_spanning_p3_forest_noncolorable_e4,
                     c op309_girth5_spanning_p3_forest_noncolorable_e5] : List (Fin 5)).Nodup := by
      simp [op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e6 op309_girth5_spanning_p3_forest_noncolorable_e3,
            op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e6 op309_girth5_spanning_p3_forest_noncolorable_e17,
            op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e6 op309_girth5_spanning_p3_forest_noncolorable_e4,
            op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e6 op309_girth5_spanning_p3_forest_noncolorable_e5,
            op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e3 op309_girth5_spanning_p3_forest_noncolorable_e17,
            op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e3 op309_girth5_spanning_p3_forest_noncolorable_e4,
            op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e3 op309_girth5_spanning_p3_forest_noncolorable_e5,
            op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e17 op309_girth5_spanning_p3_forest_noncolorable_e4,
            op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e17 op309_girth5_spanning_p3_forest_noncolorable_e5,
            op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e4 op309_girth5_spanning_p3_forest_noncolorable_e5]
    exact op309_girth5_five_clique_palette_obstruction
      (c op309_girth5_spanning_p3_forest_noncolorable_e6)
      (c op309_girth5_spanning_p3_forest_noncolorable_e3)
      (c op309_girth5_spanning_p3_forest_noncolorable_e17)
      (c op309_girth5_spanning_p3_forest_noncolorable_e4)
      (c op309_girth5_spanning_p3_forest_noncolorable_e5)
      (c op309_girth5_spanning_p3_forest_noncolorable_e2)
      (c op309_girth5_spanning_p3_forest_noncolorable_e7)
      (c op309_girth5_spanning_p3_forest_noncolorable_e8)
      (c op309_girth5_spanning_p3_forest_noncolorable_e10)
      (c op309_girth5_spanning_p3_forest_noncolorable_e11)
      (c op309_girth5_spanning_p3_forest_noncolorable_e12)
      (c op309_girth5_spanning_p3_forest_noncolorable_e13)
      (c op309_girth5_spanning_p3_forest_noncolorable_e14)
      (c op309_girth5_spanning_p3_forest_noncolorable_e15)
      (c op309_girth5_spanning_p3_forest_noncolorable_e16)
      hclique
      ⟨op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e14 op309_girth5_spanning_p3_forest_noncolorable_e3,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e14 op309_girth5_spanning_p3_forest_noncolorable_e17,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e14 op309_girth5_spanning_p3_forest_noncolorable_e4,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e14 op309_girth5_spanning_p3_forest_noncolorable_e5⟩
      ⟨op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e16 op309_girth5_spanning_p3_forest_noncolorable_e3,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e16 op309_girth5_spanning_p3_forest_noncolorable_e4,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e16 op309_girth5_spanning_p3_forest_noncolorable_e5,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e16 op309_girth5_spanning_p3_forest_noncolorable_e14⟩
      ⟨op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e2 op309_girth5_spanning_p3_forest_noncolorable_e4,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e2 op309_girth5_spanning_p3_forest_noncolorable_e14,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e2 op309_girth5_spanning_p3_forest_noncolorable_e16⟩
      ⟨op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e12 op309_girth5_spanning_p3_forest_noncolorable_e17,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e12 op309_girth5_spanning_p3_forest_noncolorable_e14,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e12 op309_girth5_spanning_p3_forest_noncolorable_e2⟩
      ⟨op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e13 op309_girth5_spanning_p3_forest_noncolorable_e17,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e13 op309_girth5_spanning_p3_forest_noncolorable_e14,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e13 op309_girth5_spanning_p3_forest_noncolorable_e2,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e13 op309_girth5_spanning_p3_forest_noncolorable_e12⟩
      ⟨op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e7 op309_girth5_spanning_p3_forest_noncolorable_e6,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e7 op309_girth5_spanning_p3_forest_noncolorable_e2,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e7 op309_girth5_spanning_p3_forest_noncolorable_e12,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e7 op309_girth5_spanning_p3_forest_noncolorable_e13⟩
      ⟨op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e10 op309_girth5_spanning_p3_forest_noncolorable_e17,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e10 op309_girth5_spanning_p3_forest_noncolorable_e14,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e10 op309_girth5_spanning_p3_forest_noncolorable_e12,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e10 op309_girth5_spanning_p3_forest_noncolorable_e13⟩
      ⟨op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e15 op309_girth5_spanning_p3_forest_noncolorable_e6,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e15 op309_girth5_spanning_p3_forest_noncolorable_e2,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e15 op309_girth5_spanning_p3_forest_noncolorable_e7⟩
      ⟨op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e8 op309_girth5_spanning_p3_forest_noncolorable_e6,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e8 op309_girth5_spanning_p3_forest_noncolorable_e7,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e8 op309_girth5_spanning_p3_forest_noncolorable_e10,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e8 op309_girth5_spanning_p3_forest_noncolorable_e15⟩
      ⟨op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e11 op309_girth5_spanning_p3_forest_noncolorable_e6,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e11 op309_girth5_spanning_p3_forest_noncolorable_e7,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e11 op309_girth5_spanning_p3_forest_noncolorable_e10,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e11 op309_girth5_spanning_p3_forest_noncolorable_e15,
       op309_girth5_spanning_p3_forest_noncolorable_neq_step c hc op309_girth5_spanning_p3_forest_noncolorable_e11 op309_girth5_spanning_p3_forest_noncolorable_e8⟩
