import AFTD.Prelude
import AFTD.Kb.Tcs.DccPart
import AFTD.Kb.Tcs.DccGadget

/-!
# dccPhi

Topic: approximation   Node: 0038e9026cf9

Provenance: helper lemma. step towards dynamic_consensus_clustering_recourse_lower_bound

The per-pair disagreement count: for vertices x, y the number phi(x,y) of the four input partitions i for which the statement "C puts x and y in the same cluster" differs from "P i puts x and y in the same cluster".
-/

/-- Number of the four input partitions on which the pair (x,y) is treated the same by C and by P i. -/
def dccPhi (b : ℕ) {L : Type} [DecidableEq L] (C : DccGadget b → L) (x y : DccGadget b) : ℝ := ∑ i : Fin 4, if (C x = C y) = (dccPart b i x = dccPart b i y) then (0:ℝ) else 1
