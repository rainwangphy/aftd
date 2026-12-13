import AFTD.Prelude
import AFTD.Kb.Tcs.DccSeq
import AFTD.Kb.Tcs.DccGadget

/-!
# dccSeqF

Topic: approximation   Node: d191c5d14dc6

Provenance: helper lemma. step towards dynamic_consensus_clustering_recourse_lower_bound

The gadget update sequence bundled as a map Fin (b + 2 + 2*b*q + 1) → Finset (DccGadget b), derived from the explicit sequence dccSeq.
-/

/-- The gadget update sequence bundled as a map Fin (b+2+2bq+1) → Finset (DccGadget b). -/
noncomputable def dccSeqF (b q : ℕ) : Fin (b + 2 + 2 * b * q + 1) → Finset (DccGadget b) := fun t => dccSeq b q (t : ℕ)
