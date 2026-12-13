import AFTD.Prelude
import AFTD.Kb.Tcs.DccGadget

/-!
# dccMinus

Topic: approximation   Node: f4c36d6e0b43

Provenance: helper lemma. step towards dynamic_consensus_clustering_recourse_lower_bound

The minus active set: u, v together with all b vertices gm 0,...,gm (b-1). It has b + 2 elements.
-/

/-- The "minus" active set {u, v} ∪ {gm j}. -/
def dccMinus (b : ℕ) : Finset (DccGadget b) := insert .u (insert .v (Finset.univ.image (DccGadget.gm)))
