import AFTD.Prelude
import AFTD.Kb.Tcs.TreeCoreIntervalBasepoint
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.TreeTwoPointHullCard

/-!
# tree_metric_hull_eq_biUnion_core

Topic: graphs   Node: d6a6c7d0f10f

Provenance: helper lemma. step towards fixed_core_first_pair_signed_anchor_split

In a finite tree, the metric hull of a finite set `s` containing the basepoint `a` equals the union of the metric intervals from `a` to each `b ∈ s`.
-/

open Finset SimpleGraph in
/-- In a tree the metric hull of a set containing `a` is the union over `b ∈ s` of the intervals between `a` and `b`. -/
theorem tree_metric_hull_eq_biUnion_core {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ht : G.IsTree) (a : V) (s : Finset V) (ha : a ∈ s) :
    tree_metric_hull G s = s.biUnion (fun b => coreMetricInterval G a b) := by
  ext z
  rw [tree_metric_hull_mem, mem_biUnion]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    rcases tree_core_interval_basepoint G ht a u v z h with h' | h'
    · exact ⟨u, hu, (core_interval_mem G a u z).mpr h'⟩
    · exact ⟨v, hv, (core_interval_mem G a v z).mpr h'⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨a, ha, b, hb, (core_interval_mem G a b z).mp h⟩
