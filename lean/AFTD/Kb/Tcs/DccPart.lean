import AFTD.Prelude
import AFTD.Kb.Tcs.DccGadget

/-!
# dccPart

Topic: approximation   Node: 63c191e69fde

Provenance: helper lemma. step towards dynamic_consensus_clustering_recourse_lower_bound

The four input partitions P 0,...,P 3 of the gadget, given by the per-partition labels u ↦ (1,1,1,1), v ↦ (1,1,0,0), gp j ↦ (1,1,0,1), gm j ↦ (1,0,1,1).
-/

/-- The four input partitions of the gadget, as a function of the partition index and the vertex. -/
def dccPart (b : ℕ) (i : Fin 4) (x : DccGadget b) : Fin 2 := match x, i with
  | .u, _ => 1
  | .v, i => if i = 2 ∨ i = 3 then 0 else 1
  | .gp _, i => if i = 2 then 0 else 1
  | .gm _, i => if i = 1 then 0 else 1
