import AFTD.Prelude

/-!
# DccGadget

Topic: approximation   Node: 40686c0aeaf3

Provenance: helper lemma. step towards dynamic_consensus_clustering_recourse_lower_bound

The vertex type of the dynamic consensus-clustering gadget: two distinguished vertices u and v, plus two families of b "phase" vertices gp 0..gp (b-1) and gm 0..gm (b-1).
-/

/-- Gadget vertex type for the dynamic consensus clustering recourse lower bound. -/
inductive DccGadget (b : ℕ) : Type | u : DccGadget b
| v : DccGadget b
| gp : Fin b → DccGadget b
| gm : Fin b → DccGadget b
deriving DecidableEq
