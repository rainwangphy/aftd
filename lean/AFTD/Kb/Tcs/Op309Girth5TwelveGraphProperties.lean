import AFTD.Prelude
import AFTD.Kb.Tcs.Op309Girth5TwelveGraph
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C

/-!
# op309_girth5_twelve_graph_properties

Topic: graphs   Node: b525694d6cdb

Provenance: helper lemma. OP-309; girth-five fixed-P3 obstruction, experiments 41671, 41673, 41674, 41678 and 41684.

The displayed graph is connected, cubic, and has no cycles of lengths three or four.
-/

private def op309_girth5_twelve_graph_properties_edges : List (ℕ × ℕ) :=
  [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 11), (2, 6), (2, 8), (2, 10), (3, 7), (3, 9), (3, 10),
   (4, 8), (4, 9), (4, 11), (5, 10), (5, 11), (6, 9)]

private instance op309_girth5_twelve_graph_properties_adjDec :
    DecidableRel op309_girth5_twelve_graph.Adj :=
  fun u v =>
    inferInstanceAs (Decidable ((u.val, v.val) ∈ op309_girth5_twelve_graph_properties_edges ∨
      (v.val, u.val) ∈ op309_girth5_twelve_graph_properties_edges))

private lemma op309_girth5_twelve_graph_properties_connected :
    op309_girth5_twelve_graph.Connected := by
  have e05 : op309_girth5_twelve_graph.Adj (0 : Fin 12) 5 := by decide
  have e07 : op309_girth5_twelve_graph.Adj (0 : Fin 12) 7 := by decide
  have e08 : op309_girth5_twelve_graph.Adj (0 : Fin 12) 8 := by decide
  have e17 : op309_girth5_twelve_graph.Adj (1 : Fin 12) 7 := by decide
  have e37 : op309_girth5_twelve_graph.Adj (3 : Fin 12) 7 := by decide
  have e28 : op309_girth5_twelve_graph.Adj (2 : Fin 12) 8 := by decide
  have e48 : op309_girth5_twelve_graph.Adj (4 : Fin 12) 8 := by decide
  have e16 : op309_girth5_twelve_graph.Adj (1 : Fin 12) 6 := by decide
  have e39 : op309_girth5_twelve_graph.Adj (3 : Fin 12) 9 := by decide
  have e510 : op309_girth5_twelve_graph.Adj (5 : Fin 12) 10 := by decide
  have e511 : op309_girth5_twelve_graph.Adj (5 : Fin 12) 11 := by decide
  have h : ∀ v : Fin 12, op309_girth5_twelve_graph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact e07.reachable.trans e17.reachable.symm
    · exact e08.reachable.trans e28.reachable.symm
    · exact e07.reachable.trans e37.reachable.symm
    · exact e08.reachable.trans e48.reachable.symm
    · exact e05.reachable
    · exact e07.reachable.trans (e17.reachable.symm.trans e16.reachable)
    · exact e07.reachable
    · exact e08.reachable
    · exact e07.reachable.trans (e37.reachable.symm.trans e39.reachable)
    · exact e05.reachable.trans e510.reachable
    · exact e05.reachable.trans e511.reachable
  exact SimpleGraph.Connected.mk (V := Fin 12) (fun u v => (h u).symm.trans (h v))

private lemma op309_girth5_twelve_graph_properties_degree :
    ∀ v : Fin 12, (op309_girth5_twelve_graph.neighborSet v).ncard = 3 := by
  have hdeg : ∀ v : Fin 12,
      (Finset.univ.filter (fun w : Fin 12 => op309_girth5_twelve_graph.Adj v w)).card = 3 := by
    intro v
    revert v
    decide
  intro v
  rw [show op309_girth5_twelve_graph.neighborSet v
      = ↑(Finset.univ.filter (fun w : Fin 12 => op309_girth5_twelve_graph.Adj v w)) from by
        ext w; simp [SimpleGraph.neighborSet], Set.ncard_coe_finset]
  exact hdeg v

private lemma op309_girth5_twelve_graph_properties_no_triangle :
    ∀ a b c : Fin 12, [a,b,c].Nodup →
      ¬ (op309_girth5_twelve_graph.Adj a b ∧ op309_girth5_twelve_graph.Adj b c ∧
        op309_girth5_twelve_graph.Adj c a) := by
  decide

private lemma op309_girth5_twelve_graph_properties_no_four_cycle :
    ∀ a b c d : Fin 12, [a,b,c,d].Nodup →
      ¬ (op309_girth5_twelve_graph.Adj a b ∧ op309_girth5_twelve_graph.Adj b c ∧
        op309_girth5_twelve_graph.Adj c d ∧ op309_girth5_twelve_graph.Adj d a) := by
  decide

theorem op309_girth5_twelve_graph_properties :
  op309_girth5_twelve_graph.Connected ∧
  (∀ v : Fin 12, (op309_girth5_twelve_graph.neighborSet v).ncard = 3) ∧
  (∀ a b c : Fin 12, [a,b,c].Nodup → ¬ (op309_girth5_twelve_graph.Adj a b ∧ op309_girth5_twelve_graph.Adj b c ∧ op309_girth5_twelve_graph.Adj c a)) ∧
  (∀ a b c d : Fin 12, [a,b,c,d].Nodup → ¬ (op309_girth5_twelve_graph.Adj a b ∧ op309_girth5_twelve_graph.Adj b c ∧ op309_girth5_twelve_graph.Adj c d ∧ op309_girth5_twelve_graph.Adj d a)) := ⟨op309_girth5_twelve_graph_properties_connected,
    op309_girth5_twelve_graph_properties_degree,
    op309_girth5_twelve_graph_properties_no_triangle,
    op309_girth5_twelve_graph_properties_no_four_cycle⟩
