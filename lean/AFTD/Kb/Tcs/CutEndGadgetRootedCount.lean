import AFTD.Prelude
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CycleGraphRootedConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutEndGadgetConnectedCount

/-!
# cut_end_gadget_rooted_count

Topic: graphs   Node: 5bb7f5b2679c

Provenance: helper lemma. Endpoint gadget counts for the one-bead decomposition toward arXiv:2612.00029, Conjecture 1.

The endpoint gadget of order n≥2 has 1+n(n−1)/2 connected induced sets through its designated root.
-/

theorem cut_end_gadget_rooted_count (n : ℕ) (hn : 2 ≤ n) :
  connected_vertex_subset_count_through (cut_end_gadget n hn) ⟨0,by omega⟩ = 1+n*(n-1)/2 := by exact CycleCut1491.gadget_root n hn
