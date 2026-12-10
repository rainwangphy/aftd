import AFTD.Prelude
import AFTD.Kb.Tcs.TreeMetricHullEqBiUnionCore
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.TreeTwoPointHullCard

/-!
# tree_star_hull_eq_metric_hull

Topic: graphs   Node: 2b9cd55b356e

Provenance: helper lemma. step towards fixed_core_first_pair_signed_anchor_split

In a finite tree, the set of vertices lying on a geodesic from the basepoint `a` to some `b` in `insert a s` equals the metric hull of `insert a s`.
-/

open Finset SimpleGraph in
/-- In a tree, filtering for points between the basepoint `a` and some member of `insert a s` gives the metric hull of `insert a s`. -/
theorem tree_star_hull_eq_metric_hull {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ht : G.IsTree) (a : V) (s : Finset V) :
    (univ.filter (fun z => ∃ b ∈ insert a s, G.dist a z + G.dist z b = G.dist a b))
      = tree_metric_hull G (insert a s) := by
  rw [tree_metric_hull_eq_biUnion_core G ht a (insert a s) (mem_insert_self a s)]
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_biUnion, core_interval_mem]
