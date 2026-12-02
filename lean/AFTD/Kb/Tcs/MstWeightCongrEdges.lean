import AFTD.Prelude
import AFTD.Kb.Tcs.MstWeight

/-!
# mst_weight_congr_edges

Topic: algorithms   Node: 6dea6bb7a74f

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

Two weight functions that agree on every edge of a finite graph give the same minimum spanning tree weight.
-/

open scoped Classical
open Finset

theorem mst_weight_congr_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w v : Sym2 V → ℝ) (same : ∀ e ∈ G.edgeSet, w e = v e) : mst_weight G w = mst_weight G v := by
  classical
  have sums : ∀ T : SimpleGraph V, T ≤ G →
      (∑ e ∈ T.edgeFinset, w e) = ∑ e ∈ T.edgeFinset, v e := by
    intro T hT
    apply Finset.sum_congr rfl
    intro e he
    apply same e
    exact (SimpleGraph.edgeSet_mono hT) ((SimpleGraph.mem_edgeFinset).mp he)
  unfold mst_weight
  congr 1
  ext x
  constructor
  · rintro ⟨T,hT,ht,hw⟩
    exact ⟨T,hT,ht,(sums T hT).symm.trans hw⟩
  · rintro ⟨T,hT,ht,hv⟩
    exact ⟨T,hT,ht,(sums T hT).trans hv⟩
