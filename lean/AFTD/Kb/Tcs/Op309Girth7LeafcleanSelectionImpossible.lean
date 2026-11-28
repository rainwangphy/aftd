import AFTD.Prelude
import AFTD.Kb.Tcs.Op309Girth7SeededTwentyfourGraphValid
import AFTD.Kb.Tcs.Op309CubicTwentyfourNoLeafcleanP3Forest
import AFTD.Kb.Tcs.Op309Girth7SeededTwentyfourGraph

/-!
# op309_girth7_leafclean_selection_impossible

Topic: graphs   Node: c29f90a19a0b

Provenance: helper lemma. Explicit high-girth counterexample to the leaf-clean P3 selection route for OP-309, experiment 43909.

A connected cubic graph of girth at least seven has no totally edge-dominating P3 forest whose nonselected leaf edges all meet uncovered vertices.
-/

private instance : DecidableRel op309_girth7_seeded_twentyfour_graph.Adj :=
  fun _ _ => by unfold op309_girth7_seeded_twentyfour_graph; infer_instance

theorem op309_girth7_leafclean_selection_impossible :
    ∃ (G : SimpleGraph (Fin 24)) (inst : DecidableRel G.Adj),
      letI : DecidableRel G.Adj := inst
      G.Connected ∧ (∀ v, G.degree v = 3) ∧ (7 : ℕ∞) ≤ G.egirth ∧
      ∀ R : Finset G.edgeSet,
        (∀ e : G.edgeSet, ∃ f ∈ R, G.lineGraph.Adj e f) →
        (∀ v, (R.filter fun e => v ∈ e.1).card ≤ 2) →
        (∀ e ∈ R, ¬ ∃ a b : Fin 24, e.1 = s(a,b) ∧
          (R.filter fun f => a ∈ f.1).card = 2 ∧
          (R.filter fun f => b ∈ f.1).card = 2) →
        (∀ e ∈ R, ∃ f ∈ R, G.lineGraph.Adj e f) →
        ¬ (∀ e : G.edgeSet, e ∉ R →
          (∃ v, v ∈ e.1 ∧ (R.filter fun f => v ∈ f.1).card = 1) →
          ∃ u, u ∈ e.1 ∧ ∀ f ∈ R, u ∉ f.1) := by
  let G := op309_girth7_seeded_twentyfour_graph
  let inst : DecidableRel G.Adj := inferInstance
  refine ⟨G, inst, ?_⟩
  have h := op309_girth7_seeded_twentyfour_graph_valid
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  intro R hdom hbound hpaths hneighbors
  exact op309_cubic_twentyfour_no_leafclean_p3_forest G R h.2.1 hdom hbound hpaths hneighbors
