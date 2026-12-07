import AFTD.Prelude
import AFTD.Kb.Tcs.CycleWithPendant

/-!
# cycle_with_pendant_adj_leaf_centre

Topic: graphs   Node: 489ce9ebc22c

Provenance: helper lemma. arXiv:2612.03131, Section 1

For any n ≥ 1, k, and leaf j in Fin k, j is adjacent to the centre vertex 0 in the pendant cycle graph cycle_with_pendant n k.
-/

/-- Each pendant leaf in Fin k is adjacent to the centre vertex 0 in cycle_with_pendant n k. -/
theorem cycle_with_pendant_adj_leaf_centre (n k : ℕ) [NeZero n] (j : Fin k) :
    (cycle_with_pendant n k).Adj (Sum.inl j) (Sum.inr 0) := rfl
