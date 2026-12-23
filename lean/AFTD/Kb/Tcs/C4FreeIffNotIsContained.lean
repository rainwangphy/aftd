import AFTD.Prelude

/-!
# c4_free_iff_not_isContained

Topic: graphs   Node: 61ebc16b285c

Provenance: helper lemma. arXiv:2612.32930

A simple graph G has no cycle of length 4 if and only if the 4-cycle graph is not contained as a subgraph in G.
-/

/-- Equivalence between having no 4-cycle and non-containment of the 4-cycle graph. -/
theorem c4_free_iff_not_isContained {V : Type*} (G : SimpleGraph V) :
    (∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≠ 4) ↔ ¬ SimpleGraph.IsContained (SimpleGraph.cycleGraph 4) G := by
  rw [SimpleGraph.cycleGraph_isContained_iff (by norm_num : 2 < 4)]
  push Not
  rfl
