import AFTD.Prelude
import AFTD.Kb.Tcs.DccGadget

/-!
# dccPlus

Topic: approximation   Node: 540d7d3f5fd6

Provenance: helper lemma. step towards dynamic_consensus_clustering_recourse_lower_bound

The plus active set: u, v together with all b vertices gp 0,...,gp (b-1). It has b + 2 elements.
-/

/-- The "plus" active set {u, v} ∪ {gp j}. -/
def dccPlus (b : ℕ) : Finset (DccGadget b) := insert .u (insert .v (Finset.univ.image (DccGadget.gp)))
