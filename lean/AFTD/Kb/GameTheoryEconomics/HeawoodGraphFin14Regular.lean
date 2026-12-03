import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HeawoodGraphFin14

/-!
# heawood_graph_fin14_regular

Topic: combinatorial_games   Node: aab296be85b7

Provenance: helper lemma. Sanity lemma for heawood_graph_fin14.

The graph heawood_graph_fin14 on Fin 14 is regular of degree 3, for any decidability instance of its adjacency.
-/

lemma in1412_regraw : ∀ v : Fin 14, (Finset.univ.filter (fun j : Fin 14 => v = j + 1 ∨ j = v + 1 ∨ (j.val % 2 = 0 ∧ v = j + 5) ∨ (v.val % 2 = 0 ∧ j = v + 5))).card = 3 := by
  decide

theorem heawood_graph_fin14_regular [DecidableRel heawood_graph_fin14.Adj] : heawood_graph_fin14.IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← in1412_regraw v]
  congr 1
  ext j
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rfl
